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

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Tactic.Ring

/-!
# Zariski Cancellation in Positive Characteristic (Neena Gupta, 2014)

Disproof of the Zariski Cancellation Problem in dimension 3 over $\mathbb{Z}/p\mathbb{Z}$
for every prime $p$: `MvPolynomial ι (ZMod p)` (with `Fintype.card ι = 3`) is not cancellative.

*References:*
- N. Gupta, *On the Cancellation Problem for the Affine Space $\mathbb{A}^3$ in characteristic $p$*,
  Invent. Math. 195 (2014), 279–288.
- T. Asanuma, *Polynomial fibre rings of algebras over Noetherian rings*,
  Invent. Math. 87 (1987), 101–128.
-/

@[expose] public section

namespace Arxiv2208_14736

open Polynomial

/--
A finitely generated `k`-algebra `A` is cancellative if for all finitely generated `k` algebras `B`
such that `B[X] ≅ₖ A[X]` we have `B ≅ₖ A`.
-/
def IsCancellative (k A : Type*) [Field k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] : Prop := ∀ {B : Type*}
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B], Nonempty (A[X] ≃ₐ[k] B[X]) →
    Nonempty (A ≃ₐ[k] B)

/-! ### Section 1: Characteristic-$p$ power identities -/

section CharPHelpers

variable {R : Type*} [CommRing R]

private theorem neg_pow_prime (p : ℕ) [hp : Fact p.Prime] [CharP R p] (a : R) :
    (-a) ^ p = -(a ^ p) := by
  have h := sub_pow_char (0 : R) a (p := p)
  rw [zero_sub, zero_pow hp.out.ne_zero, zero_sub] at h
  exact h

private theorem neg_pow_prime_sq (p : ℕ) [hp : Fact p.Prime] [CharP R p] (a : R) :
    (-a) ^ (p ^ 2) = -(a ^ (p ^ 2)) := by
  rw [pow_two, pow_mul, neg_pow_prime p, neg_pow_prime p, ← pow_mul]

private theorem neg_pow_prime_succ (p : ℕ) [hp : Fact p.Prime] [CharP R p] (a : R) :
    (-a) ^ (p + 1) = a ^ (p + 1) := by
  rw [pow_succ, neg_pow_prime p]
  ring

private theorem sub_pow_prime_sq (p : ℕ) [hp : Fact p.Prime] [CharP R p] (a b : R) :
    (a - b) ^ (p ^ 2) = a ^ (p ^ 2) - b ^ (p ^ 2) :=
  sub_pow_char_pow a b (p := p) (n := 2)

private theorem add_pow_prime_sq (p : ℕ) [hp : Fact p.Prime] [CharP R p] (a b : R) :
    (a + b) ^ (p ^ 2) = a ^ (p ^ 2) + b ^ (p ^ 2) :=
  add_pow_char_pow a b (p := p) (n := 2)

end CharPHelpers

/-! ### Section 2: Laurent polynomial domain and the Asanuma subalgebra -/

section AsanumaAlgebra

private theorem laurent_noZeroDivisors {R : Type*} [CommRing R] [IsDomain R] :
    NoZeroDivisors (LaurentPolynomial R) := by
  constructor
  intro f g hfg
  obtain ⟨n, f', hf'⟩ := LaurentPolynomial.exists_T_pow f
  obtain ⟨m, g', hg'⟩ := LaurentPolynomial.exists_T_pow g
  have hmul : Polynomial.toLaurent (f' * g') = 0 := by
    rw [map_mul, hf', hg']
    calc (f * LaurentPolynomial.T n) * (g * LaurentPolynomial.T m)
        = (f * g) * (LaurentPolynomial.T n * LaurentPolynomial.T m) := by ring
      _ = 0 := by rw [hfg, zero_mul]
  have hfg' : f' * g' = 0 := Polynomial.toLaurent_injective (by simpa using hmul)
  rcases mul_eq_zero.mp hfg' with hf0 | hg0
  · left
    have h1 : f * LaurentPolynomial.T (n : ℤ) = 0 := by rw [← hf', hf0, map_zero]
    calc f = f * LaurentPolynomial.T (n : ℤ) * LaurentPolynomial.T (-(n : ℤ)) := by
          rw [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
            mul_one]
      _ = 0 := by rw [h1, zero_mul]
  · right
    have h1 : g * LaurentPolynomial.T (m : ℤ) = 0 := by rw [← hg', hg0, map_zero]
    calc g = g * LaurentPolynomial.T (m : ℤ) * LaurentPolynomial.T (-(m : ℤ)) := by
          rw [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
            mul_one]
      _ = 0 := by rw [h1, zero_mul]

private theorem laurent_isDomain {R : Type*} [CommRing R] [IsDomain R] :
    IsDomain (LaurentPolynomial R) := by
  have : NoZeroDivisors (LaurentPolynomial R) := laurent_noZeroDivisors
  exact NoZeroDivisors.to_isDomain _

/-- The ambient Laurent polynomial ring `K[Z, T][X, X⁻¹]`. -/
private abbrev Poly2 (K : Type*) [CommRing K] := MvPolynomial (Fin 2) K
private abbrev AmbL (K : Type*) [CommRing K] := LaurentPolynomial (Poly2 K)

private noncomputable instance instCommRingPolySubalg {K A : Type*}
    [CommRing K] [CommRing A] [Algebra K A] (S : Subalgebra K A) :
    CommRing (Polynomial ↥S) :=
  @Polynomial.commRing ↥S (Subalgebra.toCommRing S)

private theorem algebraMap_ambL (K : Type*) [CommRing K] (c : K) :
    algebraMap K (AmbL K) c = LaurentPolynomial.C (MvPolynomial.C c) :=
  rfl

private noncomputable def lx (K : Type*) [CommRing K] : AmbL K := LaurentPolynomial.T 1
private noncomputable def ly (K : Type*) [CommRing K] (G : Poly2 K) : AmbL K :=
  LaurentPolynomial.C G * LaurentPolynomial.T (-2)
private noncomputable def lz (K : Type*) [CommRing K] : AmbL K :=
  LaurentPolynomial.C (MvPolynomial.X 0)
private noncomputable def lt (K : Type*) [CommRing K] : AmbL K :=
  LaurentPolynomial.C (MvPolynomial.X 1)

/-- The Asanuma subalgebra `K[x, y, z, t] ⊂ K[Z, T][X, X⁻¹]` with `x² y = G(z, t)`. -/
private noncomputable def AsanumaSubalg (K : Type*) [CommRing K] (G : Poly2 K) :
    Subalgebra K (AmbL K) :=
  Algebra.adjoin K ({lx K, ly K G, lz K, lt K} : Set (AmbL K))

private theorem asanuma_rel (K : Type*) [CommRing K] (G : Poly2 K) :
    (lx K) ^ 2 * ly K G = LaurentPolynomial.C G := by
  simp only [lx, ly, LaurentPolynomial.T_pow]
  calc LaurentPolynomial.T (2 * 1) * (LaurentPolynomial.C G * LaurentPolynomial.T (-2))
      = LaurentPolynomial.C G * (LaurentPolynomial.T 2 * LaurentPolynomial.T (-2)) := by
          rw [mul_one]; ring
    _ = LaurentPolynomial.C G := by
        rw [← LaurentPolynomial.T_add, show (2 : ℤ) + -2 = 0 by omega,
          LaurentPolynomial.T_zero, mul_one]

private theorem asanuma_finiteType (K : Type*) [CommRing K] (G : Poly2 K) :
    Algebra.FiniteType K (AsanumaSubalg K G) :=
  Algebra.FiniteType.adjoin_of_finite (Set.toFinite _)

private theorem asanuma_isDomain (K : Type*) [CommRing K] [IsDomain K] (G : Poly2 K) :
    IsDomain (AsanumaSubalg K G) := by
  have : IsDomain (AmbL K) := laurent_isDomain
  exact Subalgebra.isDomain (AsanumaSubalg K G)

private theorem mem_asanuma_C (K : Type*) [CommRing K] (G : Poly2 K) (q : Poly2 K) :
    LaurentPolynomial.C q ∈ AsanumaSubalg K G := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [← algebraMap_ambL]
    exact (AsanumaSubalg K G).algebraMap_mem c
  | add p q hp hq =>
    rw [map_add]
    exact (AsanumaSubalg K G).add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine (AsanumaSubalg K G).mul_mem hp ?_
    fin_cases i
    · exact Algebra.subset_adjoin (by simp [lz])
    · exact Algebra.subset_adjoin (by simp [lt])

/-- Ceiling of `(-n)/2` for negative integers `n`, and `0` for `n ≥ 0`. -/
private def negHalfCeil (n : ℤ) : ℕ :=
  if n < 0 then ((-n).toNat + 1) / 2 else 0

private theorem negHalfCeil_add_le (n₁ n₂ : ℤ) :
    negHalfCeil (n₁ + n₂) ≤ negHalfCeil n₁ + negHalfCeil n₂ := by
  unfold negHalfCeil
  split_ifs <;> omega

private theorem coeff_C_mul_ambL {K : Type*} [CommRing K] (a : Poly2 K) (f : AmbL K) (m : ℤ) :
    (LaurentPolynomial.C a * f).coeff m = a * f.coeff m := by
  change (AddMonoidAlgebra.single 0 a * f).coeff m = a * f.coeff m
  exact AddMonoidAlgebra.coeff_single_zero_mul f a m

private theorem coeff_mul_ambL {K : Type*} [CommRing K] (f g : AmbL K) (n : ℤ) :
    (f * g).coeff n = ∑ m₁ ∈ f.coeff.support, ∑ m₂ ∈ g.coeff.support,
      if m₁ + m₂ = n then f.coeff m₁ * g.coeff m₂ else 0 := by
  classical
  simpa [Finsupp.sum] using AddMonoidAlgebra.coeff_mul f g n

/-- Exact coefficient characterization of elements of `AsanumaSubalg K G`. -/
private theorem mem_asanuma_iff (K : Type*) [CommRing K] (G : Poly2 K) (b : AmbL K) :
    b ∈ AsanumaSubalg K G ↔ ∀ n : ℤ, G ^ negHalfCeil n ∣ b.coeff n := by
  constructor
  · intro hb
    let S : Subalgebra K (AmbL K) :=
      { carrier := { f | ∀ n : ℤ, G ^ negHalfCeil n ∣ f.coeff n }
        mul_mem' := fun {f g} hf hg n ↦ by
          rw [coeff_mul_ambL]
          refine Finset.dvd_sum fun m₁ _ ↦ Finset.dvd_sum fun m₂ _ ↦ ?_
          split_ifs with hadd
          · have hle : negHalfCeil n ≤ negHalfCeil m₁ + negHalfCeil m₂ := by
              rw [← hadd]; exact negHalfCeil_add_le m₁ m₂
            have hdvd1 : G ^ negHalfCeil n ∣ G ^ (negHalfCeil m₁ + negHalfCeil m₂) :=
              pow_dvd_pow G hle
            rw [pow_add] at hdvd1
            exact dvd_trans hdvd1 (mul_dvd_mul (hf m₁) (hg m₂))
          · exact dvd_zero _
        one_mem' := fun n ↦ by
          change G ^ negHalfCeil n ∣ (LaurentPolynomial.C 1 : AmbL K).coeff n
          rw [LaurentPolynomial.C_apply]
          split_ifs with h0
          · subst h0; simp [negHalfCeil]
          · exact dvd_zero _
        add_mem' := fun {f g} hf hg n ↦ by
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          exact dvd_add (hf n) (hg n)
        zero_mem' := fun n ↦ by simp
        algebraMap_mem' := fun c n ↦ by
          rw [algebraMap_ambL, LaurentPolynomial.C_apply]
          split_ifs with h0
          · subst h0; simp [negHalfCeil]
          · exact dvd_zero _ }
    have hle : AsanumaSubalg K G ≤ S := by
      rw [AsanumaSubalg, Algebra.adjoin_le_iff]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · intro n
        simp only [lx, LaurentPolynomial.T_apply]
        split_ifs with h1
        · subst h1; simp [negHalfCeil]
        · exact dvd_zero _
      · intro n
        rw [ly, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply]
        split_ifs with h2
        · subst h2; simp [negHalfCeil]
        · exact dvd_zero _
      · intro n
        simp only [lz, LaurentPolynomial.C_apply]
        split_ifs with h0
        · subst h0; simp [negHalfCeil]
        · exact dvd_zero _
      · intro n
        simp only [lt, LaurentPolynomial.C_apply]
        split_ifs with h0
        · subst h0; simp [negHalfCeil]
        · exact dvd_zero _
    exact hle hb
  · intro hb
    have hsum : b = b.coeff.support.sum
        (fun n ↦ LaurentPolynomial.C (b.coeff n) * LaurentPolynomial.T n) := by
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single b]
      simp only [Finsupp.sum, LaurentPolynomial.single_eq_C_mul_T]
    rw [hsum]
    refine (AsanumaSubalg K G).sum_mem fun n _ ↦ ?_
    by_cases hn : n < 0
    · obtain ⟨q, hq⟩ := hb n
      rw [hq, map_mul]
      set k := negHalfCeil n
      have hkx : n = -2 * (k : ℤ) ∨ n = 1 + -2 * (k : ℤ) := by
        simp only [k, negHalfCeil, hn, ↓reduceIte]
        omega
      have hx_mem : lx K ∈ AsanumaSubalg K G := Algebra.subset_adjoin (by simp)
      have hy_mem : ly K G ∈ AsanumaSubalg K G := Algebra.subset_adjoin (by simp)
      have hq_mem : LaurentPolynomial.C q ∈ AsanumaSubalg K G := mem_asanuma_C K G q
      rcases hkx with h1 | h1
      · have heq : LaurentPolynomial.C (G ^ k) * LaurentPolynomial.C q * LaurentPolynomial.T n =
            LaurentPolynomial.C q * (ly K G) ^ k := by
          rw [ly, mul_pow, LaurentPolynomial.T_pow, map_pow, h1]
          have : (k : ℤ) * (-2) = -2 * (k : ℤ) := by ring
          rw [this]; ring
        rw [heq]
        exact (AsanumaSubalg K G).mul_mem hq_mem ((AsanumaSubalg K G).pow_mem hy_mem k)
      · have heq : LaurentPolynomial.C (G ^ k) * LaurentPolynomial.C q * LaurentPolynomial.T n =
            LaurentPolynomial.C q * lx K * (ly K G) ^ k := by
          rw [lx, ly, mul_pow, LaurentPolynomial.T_pow, map_pow, h1, LaurentPolynomial.T_add]
          have : (k : ℤ) * (-2) = -2 * (k : ℤ) := by ring
          rw [this]; ring
        rw [heq]
        exact (AsanumaSubalg K G).mul_mem
          ((AsanumaSubalg K G).mul_mem hq_mem hx_mem)
          ((AsanumaSubalg K G).pow_mem hy_mem k)
    · have hn0 : 0 ≤ n := not_lt.mp hn
      have hn_eq : n = (n.toNat : ℤ) := (Int.toNat_of_nonneg hn0).symm
      have heq : LaurentPolynomial.C (b.coeff n) * LaurentPolynomial.T n =
          LaurentPolynomial.C (b.coeff n) * (lx K) ^ n.toNat := by
        rw [lx, LaurentPolynomial.T_pow, mul_one, ← hn_eq]
      rw [heq]
      exact (AsanumaSubalg K G).mul_mem (mem_asanuma_C K G _)
        ((AsanumaSubalg K G).pow_mem (Algebra.subset_adjoin (by simp)) _)

private theorem ly_not_mem_adjoin_xzt (K : Type*) [CommRing K] {G : Poly2 K} (hG : G ≠ 0) :
    ly K G ∉ Algebra.adjoin K ({lx K, lz K, lt K} : Set (AmbL K)) := by
  let S : Subalgebra K (AmbL K) :=
    { carrier := { f | ∀ n : ℤ, n < 0 → f.coeff n = 0 }
      mul_mem' := fun {f g} hf hg n hn ↦ by
        rw [coeff_mul_ambL]
        refine Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂ _ ↦ ?_
        split_ifs with hadd
        · by_cases h1 : m₁ < 0
          · rw [hf m₁ h1, zero_mul]
          · have h2 : m₂ < 0 := by omega
            rw [hg m₂ h2, mul_zero]
        · rfl
      one_mem' := fun n hn ↦ by
        rw [show (1 : AmbL K) = LaurentPolynomial.C 1 from (map_one _).symm,
          LaurentPolynomial.C_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hn)
      add_mem' := fun {f g} hf hg n hn ↦ by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf n hn, hg n hn, add_zero]
      zero_mem' := fun n _ ↦ by simp
      algebraMap_mem' := fun c n hn ↦ by
        simp [algebraMap_ambL, LaurentPolynomial.C_apply, ne_of_lt hn] }
  have hle : Algebra.adjoin K ({lx K, lz K, lt K} : Set (AmbL K)) ≤ S := by
    rw [Algebra.adjoin_le_iff]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · intro n hn; simp [lx, show (1 : ℤ) ≠ n by omega]
    · intro n hn; simp [lz, show n ≠ 0 by omega]
    · intro n hn; simp [lt, show n ≠ 0 by omega]
  intro hmem
  have h0 := hle hmem (-2) (by omega)
  rw [ly, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at h0
  exact hG h0

/-- The defining polynomial `F(Z, T) = Z^(p²) + T + T^(p(p+1))` in `K[Z, T]`. -/
private noncomputable def asanumaF (K : Type*) [CommRing K] (p : ℕ) : Poly2 K :=
  (MvPolynomial.X 0) ^ (p ^ 2) + MvPolynomial.X 1 + (MvPolynomial.X 1) ^ (p * (p + 1))

/-- The leading graded polynomial `G₀(Z, T) = Z^(p²) + T^(p(p+1))` in `K[Z, T]`. -/
private noncomputable def asanumaG0 (K : Type*) [CommRing K] (p : ℕ) : Poly2 K :=
  (MvPolynomial.X 0) ^ (p ^ 2) + (MvPolynomial.X 1) ^ (p * (p + 1))

private theorem finset_sum_map_pred {α A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (P : A → Prop) (hP0 : P 0) (hPadd : ∀ x y, P x → P y → P (x + y))
    (φ : A → B) (h0 : φ 0 = 0) (hadd : ∀ x y, P x → P y → φ (x + y) = φ x + φ y)
    (T : Finset α) (g : α → A) (hg : ∀ x ∈ T, P (g x)) :
    φ (∑ x ∈ T, g x) = ∑ x ∈ T, φ (g x) := by
  induction T using Finset.cons_induction with
  | empty => simp [h0]
  | cons x s hxs ih =>
    have hPsum : ∀ (U : Finset α), (∀ y ∈ U, P (g y)) → P (∑ y ∈ U, g y) := by
      intro U hU
      induction U using Finset.cons_induction with
      | empty => simpa using hP0
      | cons z t _ iht =>
        rw [Finset.sum_cons]
        exact hPadd _ _ (hU z (Finset.mem_cons_self z t))
          (iht fun y hy ↦ hU y (Finset.mem_cons_of_mem hy))
    rw [Finset.sum_cons, Finset.sum_cons, hadd]
    · rw [ih fun y hy ↦ hg y (Finset.mem_cons_of_mem hy)]
    · exact hg x (Finset.mem_cons_self x s)
    · exact hPsum s fun y hy ↦ hg y (Finset.mem_cons_of_mem hy)

/-- Any `K`-algebra hom `K[X, Y, Z, T] → R` killing `X² Y - G(Z, T)` factors through
`AsanumaSubalg K G`. -/
private theorem asanuma_lift_exists {K : Type*} [CommRing K] [IsDomain K]
    {G : Poly2 K} (hG : G ≠ 0) {R : Type*} [CommRing R] [Algebra K R]
    (rx ry rz rt : R) (hrel : rx ^ 2 * ry = MvPolynomial.aeval ![rz, rt] G) :
    ∃ f : AsanumaSubalg K G →ₐ[K] R,
      f ⟨lx K, Algebra.subset_adjoin (by simp)⟩ = rx ∧
      f ⟨ly K G, Algebra.subset_adjoin (by simp)⟩ = ry ∧
      f ⟨lz K, Algebra.subset_adjoin (by simp)⟩ = rz ∧
      f ⟨lt K, Algebra.subset_adjoin (by simp)⟩ = rt := by
  classical
  let ev2 : Poly2 K →ₐ[K] R := MvPolynomial.aeval ![rz, rt]
  let termVal : ℤ → Poly2 K → R := fun n c ↦
    if _hn : n < 0 then
      if h : G ^ negHalfCeil n ∣ c then
        let q := Classical.choose h
        if n = -2 * (negHalfCeil n : ℤ) then
          ev2 q * ry ^ negHalfCeil n
        else
          ev2 q * rx * ry ^ negHalfCeil n
      else 0
    else
      ev2 c * rx ^ n.toNat
  have hterm_eq : ∀ (n : ℤ) (q : Poly2 K),
      termVal n (G ^ negHalfCeil n * q) =
        if n < 0 then
          if n = -2 * (negHalfCeil n : ℤ) then ev2 q * ry ^ negHalfCeil n
          else ev2 q * rx * ry ^ negHalfCeil n
        else ev2 q * rx ^ n.toNat := by
    intro n q
    dsimp only [termVal]
    by_cases hn : n < 0
    · have hd : G ^ negHalfCeil n ∣ G ^ negHalfCeil n * q := ⟨q, rfl⟩
      have hq : Classical.choose hd = q :=
        mul_left_cancel₀ (pow_ne_zero _ hG) (Classical.choose_spec hd).symm
      simp only [hn, hd, ↓reduceDIte, ↓reduceIte, hq]
    · simp only [hn, ↓reduceDIte, ↓reduceIte, negHalfCeil, pow_zero, one_mul]
  have hterm_zero : ∀ n, termVal n 0 = 0 := fun n ↦ by
    have h0 : (0 : Poly2 K) = G ^ negHalfCeil n * 0 := by ring
    rw [h0, hterm_eq]
    split_ifs <;> simp
  have hterm_add : ∀ (n : ℤ) (c₁ c₂ : Poly2 K),
      G ^ negHalfCeil n ∣ c₁ → G ^ negHalfCeil n ∣ c₂ →
      termVal n (c₁ + c₂) = termVal n c₁ + termVal n c₂ := by
    intro n c₁ c₂ hc₁ hc₂
    obtain ⟨q₁, rfl⟩ := hc₁
    obtain ⟨q₂, rfl⟩ := hc₂
    rw [← mul_add, hterm_eq, hterm_eq, hterm_eq]
    split_ifs <;> simp only [map_add] <;> ring
  have hterm_mul : ∀ (n₁ n₂ : ℤ) (c₁ c₂ : Poly2 K),
      G ^ negHalfCeil n₁ ∣ c₁ → G ^ negHalfCeil n₂ ∣ c₂ →
      termVal (n₁ + n₂) (c₁ * c₂) = termVal n₁ c₁ * termVal n₂ c₂ := by
    intro n₁ n₂ c₁ c₂ hc₁ hc₂
    obtain ⟨q₁, rfl⟩ := hc₁
    obtain ⟨q₂, rfl⟩ := hc₂
    set k₁ := negHalfCeil n₁
    set k₂ := negHalfCeil n₂
    set k := negHalfCeil (n₁ + n₂)
    have hle : k ≤ k₁ + k₂ := negHalfCeil_add_le n₁ n₂
    set d := k₁ + k₂ - k
    have hd_eq : k + d = k₁ + k₂ := Nat.add_sub_of_le hle
    have hmul_eq : G ^ k₁ * q₁ * (G ^ k₂ * q₂) = G ^ k * (G ^ d * q₁ * q₂) := by
      have : G ^ k₁ * G ^ k₂ = G ^ k * G ^ d := by rw [← pow_add, ← pow_add, hd_eq]
      calc G ^ k₁ * q₁ * (G ^ k₂ * q₂) = (G ^ k₁ * G ^ k₂) * (q₁ * q₂) := by ring
        _ = (G ^ k * G ^ d) * (q₁ * q₂) := by rw [this]
        _ = G ^ k * (G ^ d * q₁ * q₂) := by ring
    rw [hmul_eq, hterm_eq, hterm_eq, hterm_eq]
    have hevG : ev2 G = rx ^ 2 * ry := hrel.symm
    have hpow_id : ∀ (a₁ b₁ a₂ b₂ a b : ℕ),
        a₁ + a₂ = a + 2 * d → b₁ + b₂ = b + d →
        ev2 (G ^ d * q₁ * q₂) * rx ^ a * ry ^ b =
          (ev2 q₁ * rx ^ a₁ * ry ^ b₁) * (ev2 q₂ * rx ^ a₂ * ry ^ b₂) := by
      intro a₁ b₁ a₂ b₂ a b ha hb
      rw [map_mul, map_mul, map_pow, hevG, mul_pow, ← pow_mul]
      calc rx ^ (2 * d) * ry ^ d * ev2 q₁ * ev2 q₂ * rx ^ a * ry ^ b
          = ev2 q₁ * ev2 q₂ * (rx ^ a * rx ^ (2 * d)) * (ry ^ b * ry ^ d) := by ring
        _ = ev2 q₁ * ev2 q₂ * rx ^ (a + 2 * d) * ry ^ (b + d) := by rw [← pow_add, ← pow_add]
        _ = ev2 q₁ * ev2 q₂ * rx ^ (a₁ + a₂) * ry ^ (b₁ + b₂) := by rw [ha, hb]
        _ = (ev2 q₁ * rx ^ a₁ * ry ^ b₁) * (ev2 q₂ * rx ^ a₂ * ry ^ b₂) := by
            rw [pow_add, pow_add]; ring
    have hpar : ∀ m : ℤ, m < 0 → m = -2 * (negHalfCeil m : ℤ) ∨ m = 1 - 2 * (negHalfCeil m : ℤ) :=
      fun m hm ↦ by simp only [negHalfCeil, hm, ↓reduceIte]; omega
    -- Uniform exponents `ea m = (2 * negHalfCeil m + m).toNat`, `eb m = negHalfCeil m`
    have hform : ∀ (m : ℤ) (q : Poly2 K),
        (if m < 0 then
          if m = -2 * (negHalfCeil m : ℤ) then ev2 q * ry ^ negHalfCeil m
          else ev2 q * rx * ry ^ negHalfCeil m
        else ev2 q * rx ^ m.toNat) =
        ev2 q * rx ^ (2 * (negHalfCeil m : ℤ) + m).toNat * ry ^ negHalfCeil m := by
      intro m q
      split_ifs with hm hme
      · have h0 : (2 * (negHalfCeil m : ℤ) + m).toNat = 0 := by omega
        rw [h0, pow_zero, mul_one]
      · have h1 : (2 * (negHalfCeil m : ℤ) + m).toNat = 1 := by
          rcases hpar m hm with h | h
          · exact absurd h hme
          · omega
        rw [h1, pow_one]
      · have hk0 : negHalfCeil m = 0 := by simp [negHalfCeil, hm]
        rw [hk0, pow_zero, mul_one]
        congr 2; omega
    rw [hform (n₁ + n₂), hform n₁, hform n₂]
    refine hpow_id _ _ _ _ _ _ ?_ ?_
    · have h1 : 0 ≤ 2 * (k₁ : ℤ) + n₁ := by simp only [k₁, negHalfCeil]; split_ifs <;> omega
      have h2 : 0 ≤ 2 * (k₂ : ℤ) + n₂ := by simp only [k₂, negHalfCeil]; split_ifs <;> omega
      have h3 : 0 ≤ 2 * (k : ℤ) + (n₁ + n₂) := by simp only [k, negHalfCeil]; split_ifs <;> omega
      omega
    · omega
  let evalF : AsanumaSubalg K G → R := fun b ↦
    b.1.coeff.support.sum (fun n ↦ termVal n (b.1.coeff n))
  have heval_sum : ∀ (b : AsanumaSubalg K G) (S : Finset ℤ), b.1.coeff.support ⊆ S →
      evalF b = S.sum (fun n ↦ termVal n (b.1.coeff n)) := by
    intro b S hS
    refine Finset.sum_subset hS fun n _ hn ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hn, hterm_zero]
  let f : AsanumaSubalg K G →ₐ[K] R :=
    { toFun := evalF
      map_one' := by
        have h1 : (1 : AsanumaSubalg K G).1 = LaurentPolynomial.C 1 := (map_one _).symm
        rw [heval_sum 1 {0} (by
          intro n hn
          rw [h1] at hn
          by_contra h0
          rw [Finset.mem_singleton] at h0
          have hc0 : (LaurentPolynomial.C (1 : Poly2 K)).coeff n = 0 := by
            rw [LaurentPolynomial.C_apply]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h h0
          exact Finsupp.mem_support_iff.mp hn hc0)]
        simp only [Finset.sum_singleton, h1, LaurentPolynomial.C_apply, ↓reduceIte]
        have := hterm_eq 0 1
        simp only [negHalfCeil, lt_irrefl, ↓reduceIte, pow_zero, Int.toNat_zero,
          map_one, mul_one] at this
        exact this
      map_mul' := fun a b ↦ by
        have ha := (mem_asanuma_iff K G a.1).mp a.2
        have hb := (mem_asanuma_iff K G b.1).mp b.2
        let S := a.1.coeff.support ×ˢ b.1.coeff.support
        have hsub : (a.1 * b.1).coeff.support ⊆ S.image (fun p ↦ p.1 + p.2) := by
          intro n hn
          have hne : (a.1 * b.1).coeff n ≠ 0 := Finsupp.mem_support_iff.mp hn
          rw [coeff_mul_ambL] at hne
          obtain ⟨m₁, hm₁, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          obtain ⟨m₂, hm₂, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
          split_ifs at hne2 with hadd
          · exact Finset.mem_image.mpr ⟨(m₁, m₂), Finset.mem_product.mpr ⟨hm₁, hm₂⟩, hadd⟩
          · exact absurd rfl hne2
        rw [heval_sum (a * b) _ hsub]
        simp only [Subalgebra.coe_mul]
        have hterm_sum : ∀ n ∈ S.image (fun p ↦ p.1 + p.2),
            termVal n ((a.1 * b.1).coeff n) =
              ∑ m₁ ∈ a.1.coeff.support, ∑ m₂ ∈ b.1.coeff.support,
                if m₁ + m₂ = n then termVal m₁ (a.1.coeff m₁) * termVal m₂ (b.1.coeff m₂) else 0 := by
          intro n _
          rw [coeff_mul_ambL]
          have hdvd_cell : ∀ m₁ m₂ : ℤ,
              G ^ negHalfCeil n ∣ (if m₁ + m₂ = n then a.1.coeff m₁ * b.1.coeff m₂ else 0) := by
            intro m₁ m₂
            split_ifs with hadd
            · have hle : negHalfCeil n ≤ negHalfCeil m₁ + negHalfCeil m₂ :=
                hadd ▸ negHalfCeil_add_le m₁ m₂
              exact dvd_trans (pow_dvd_pow G hle)
                (by rw [pow_add]; exact mul_dvd_mul (ha m₁) (hb m₂))
            · exact dvd_zero _
          have h1 := finset_sum_map_pred (fun c : Poly2 K ↦ G ^ negHalfCeil n ∣ c)
            (dvd_zero _) (fun _ _ ↦ dvd_add) (termVal n) (hterm_zero n) (hterm_add n)
            a.1.coeff.support
            (fun m₁ ↦ ∑ m₂ ∈ b.1.coeff.support,
              if m₁ + m₂ = n then a.1.coeff m₁ * b.1.coeff m₂ else 0)
            (fun m₁ _ ↦ Finset.dvd_sum fun m₂ _ ↦ hdvd_cell m₁ m₂)
          rw [h1]
          refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
          have h2 := finset_sum_map_pred (fun c : Poly2 K ↦ G ^ negHalfCeil n ∣ c)
            (dvd_zero _) (fun _ _ ↦ dvd_add) (termVal n) (hterm_zero n) (hterm_add n)
            b.1.coeff.support
            (fun m₂ ↦ if m₁ + m₂ = n then a.1.coeff m₁ * b.1.coeff m₂ else 0)
            (fun m₂ _ ↦ hdvd_cell m₁ m₂)
          rw [h2]
          refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
          split_ifs with hadd
          · rw [← hadd]; exact hterm_mul m₁ m₂ _ _ (ha m₁) (hb m₂)
          · exact hterm_zero n
        rw [Finset.sum_congr rfl hterm_sum]
        have hswap :
            ∑ n ∈ S.image (fun p ↦ p.1 + p.2),
              ∑ m₁ ∈ a.1.coeff.support, ∑ m₂ ∈ b.1.coeff.support,
                (if m₁ + m₂ = n then termVal m₁ (a.1.coeff m₁) * termVal m₂ (b.1.coeff m₂) else 0) =
            ∑ m₁ ∈ a.1.coeff.support, ∑ m₂ ∈ b.1.coeff.support,
              ∑ n ∈ S.image (fun p ↦ p.1 + p.2),
                (if m₁ + m₂ = n then termVal m₁ (a.1.coeff m₁) * termVal m₂ (b.1.coeff m₂) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_comm
        rw [hswap]
        dsimp only [evalF]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₁ hm₁ ↦ Finset.sum_congr rfl fun m₂ hm₂ ↦ ?_
        have hmem : m₁ + m₂ ∈ S.image (fun p ↦ p.1 + p.2) :=
          Finset.mem_image.mpr ⟨(m₁, m₂), Finset.mem_product.mpr ⟨hm₁, hm₂⟩, rfl⟩
        rw [Finset.sum_eq_single (m₁ + m₂)]
        · simp
        · intro n _ hne; simp [Ne.symm hne]
        · intro h; exact absurd hmem h
      map_zero' := by
        change (0 : AmbL K).coeff.support.sum _ = 0
        simp
      map_add' := fun a b ↦ by
        have ha := (mem_asanuma_iff K G a.1).mp a.2
        have hb := (mem_asanuma_iff K G b.1).mp b.2
        let S := a.1.coeff.support ∪ b.1.coeff.support
        have hsub : (a.1 + b.1).coeff.support ⊆ S := by
          intro n hn
          have hne : (a.1 + b.1).coeff n ≠ 0 := Finsupp.mem_support_iff.mp hn
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hne
          rw [Finset.mem_union]
          by_contra hnot
          push Not at hnot
          have h1 : a.1.coeff n = 0 := Finsupp.notMem_support_iff.mp hnot.1
          have h2 : b.1.coeff n = 0 := Finsupp.notMem_support_iff.mp hnot.2
          rw [h1, h2, add_zero] at hne
          exact hne rfl
        rw [heval_sum (a + b) S hsub,
            heval_sum a S Finset.subset_union_left,
            heval_sum b S Finset.subset_union_right, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        change termVal n ((a.1 + b.1).coeff n) = _
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact hterm_add n _ _ (ha n) (hb n)
      commutes' := fun c ↦ by
        have hc : (algebraMap K (AsanumaSubalg K G) c).1 =
            LaurentPolynomial.C (MvPolynomial.C c) := rfl
        rw [heval_sum (algebraMap K _ c) {0} (by
          intro n hn
          rw [hc] at hn
          by_contra h0
          rw [Finset.mem_singleton] at h0
          exact Finsupp.mem_support_iff.mp hn (by simp [h0]))]
        simp only [Finset.sum_singleton, hc, LaurentPolynomial.C_apply, ↓reduceIte]
        have := hterm_eq 0 (MvPolynomial.C c)
        simp only [negHalfCeil, lt_irrefl, ↓reduceIte, pow_zero, one_mul, Int.toNat_zero,
          mul_one, ev2, MvPolynomial.aeval_C] at this
        exact this }
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · change evalF ⟨lx K, Algebra.subset_adjoin (by simp)⟩ = rx
    rw [heval_sum ⟨lx K, Algebra.subset_adjoin (by simp)⟩ {1} (by
      intro n hn
      by_contra h1
      rw [Finset.mem_singleton] at h1
      exact Finsupp.mem_support_iff.mp hn (by simp [lx, Ne.symm h1]))]
    simp only [Finset.sum_singleton, lx, LaurentPolynomial.T_apply, ↓reduceIte]
    have := hterm_eq 1 1
    simp only [negHalfCeil, show ¬ ((1 : ℤ) < 0) by omega, ↓reduceIte, pow_zero, one_mul,
      Int.toNat_one, pow_one, map_one] at this
    exact this
  · change evalF ⟨ly K G, Algebra.subset_adjoin (by simp)⟩ = ry
    rw [heval_sum ⟨ly K G, Algebra.subset_adjoin (by simp)⟩ {-2} (by
      intro n hn
      by_contra h2
      rw [Finset.mem_singleton] at h2
      have h0 : (ly K G).coeff n = 0 := by
        rw [ly, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne h2]
      exact Finsupp.mem_support_iff.mp hn h0)]
    simp only [Finset.sum_singleton]
    have hcy : (ly K G).coeff (-2) = G := by
      rw [ly, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same]
    rw [hcy]
    have := hterm_eq (-2) 1
    simp only [negHalfCeil, show (-2 : ℤ) < 0 by omega, ↓reduceIte,
      show ((-(-2 : ℤ)).toNat + 1) / 2 = 1 by decide, pow_one, mul_one, map_one, one_mul] at this
    exact this
  · change evalF ⟨lz K, Algebra.subset_adjoin (by simp)⟩ = rz
    rw [heval_sum ⟨lz K, Algebra.subset_adjoin (by simp)⟩ {0} (by
      intro n hn
      by_contra h0
      rw [Finset.mem_singleton] at h0
      exact Finsupp.mem_support_iff.mp hn (by simp [lz, h0]))]
    simp only [Finset.sum_singleton, lz, LaurentPolynomial.C_apply, ↓reduceIte]
    have := hterm_eq 0 (MvPolynomial.X 0)
    simp only [negHalfCeil, lt_irrefl, ↓reduceIte, pow_zero, one_mul, Int.toNat_zero,
      mul_one, ev2, MvPolynomial.aeval_X, Matrix.cons_val_zero] at this
    exact this
  · change evalF ⟨lt K, Algebra.subset_adjoin (by simp)⟩ = rt
    rw [heval_sum ⟨lt K, Algebra.subset_adjoin (by simp)⟩ {0} (by
      intro n hn
      by_contra h0
      rw [Finset.mem_singleton] at h0
      exact Finsupp.mem_support_iff.mp hn (by simp [lt, h0]))]
    simp only [Finset.sum_singleton, lt, LaurentPolynomial.C_apply, ↓reduceIte]
    have := hterm_eq 0 (MvPolynomial.X 1)
    simp only [negHalfCeil, lt_irrefl, ↓reduceIte, pow_zero, one_mul, Int.toNat_zero,
      mul_one, ev2, MvPolynomial.aeval_X, Matrix.cons_val_one] at this
    exact this

private theorem asanuma_hom_ext {K : Type*} [CommRing K] {G : Poly2 K}
    {R : Type*} [Semiring R] [Algebra K R] {f g : AsanumaSubalg K G →ₐ[K] R}
    (hx : f ⟨lx K, Algebra.subset_adjoin (by simp)⟩ = g ⟨lx K, Algebra.subset_adjoin (by simp)⟩)
    (hy : f ⟨ly K G, Algebra.subset_adjoin (by simp)⟩ = g ⟨ly K G, Algebra.subset_adjoin (by simp)⟩)
    (hz : f ⟨lz K, Algebra.subset_adjoin (by simp)⟩ = g ⟨lz K, Algebra.subset_adjoin (by simp)⟩)
    (ht : f ⟨lt K, Algebra.subset_adjoin (by simp)⟩ = g ⟨lt K, Algebra.subset_adjoin (by simp)⟩) :
    f = g := by
  ext ⟨b, hb⟩
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hb
  · intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
    · exact ht
  · intro c
    change f (algebraMap K _ c) = g (algebraMap K _ c)
    rw [AlgHom.commutes, AlgHom.commutes]
  · intro u v hu hv hfu hfv
    change f (⟨u, hu⟩ + ⟨v, hv⟩) = g (⟨u, hu⟩ + ⟨v, hv⟩)
    rw [map_add, map_add, hfu, hfv]
  · intro u v hu hv hfu hfv
    change f (⟨u, hu⟩ * ⟨v, hv⟩) = g (⟨u, hu⟩ * ⟨v, hv⟩)
    rw [map_mul, map_mul, hfu, hfv]

/-! ### Section 3: Part A — Asanuma's explicit polynomial isomorphism `B₀[W] ≃ₐ[k₀] k₀[X, U, Z₁, T₁]` -/

private theorem asanumaF_ne_zero (K : Type*) [Field K] (p : ℕ) [hp : Fact p.Prime] :
    asanumaF K p ≠ 0 := by
  intro h
  have h2 := congrArg (MvPolynomial.eval ![(1 : K), 0]) h
  simp only [asanumaF, map_add, map_pow, map_zero, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  have hps : p * (p + 1) ≠ 0 := mul_ne_zero hp.out.ne_zero (Nat.succ_ne_zero p)
  rw [one_pow, zero_pow hps, add_zero, add_zero] at h2
  exact one_ne_zero h2

private theorem asanumaG0_ne_zero (K : Type*) [Field K] (p : ℕ) [hp : Fact p.Prime] :
    asanumaG0 K p ≠ 0 := by
  intro h
  have h2 := congrArg (MvPolynomial.eval ![(1 : K), 0]) h
  simp only [asanumaG0, map_add, map_pow, map_zero, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  have hps : p * (p + 1) ≠ 0 := mul_ne_zero hp.out.ne_zero (Nat.succ_ne_zero p)
  rw [one_pow, zero_pow hps, add_zero] at h2
  exact one_ne_zero h2

/-- Existence of polynomial quotient when `P(a + c*b) - P(a)` is divided by `c`. -/
private theorem poly_eval_add_mul_sub {R : Type*} [CommRing R] (P : Polynomial R) (a c b : R) :
    ∃ q : R, P.eval (a + c * b) - P.eval a = c * q := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨qp, hqp⟩ := hp
    obtain ⟨qq, hqq⟩ := hq
    refine ⟨qp + qq, ?_⟩
    simp only [Polynomial.eval_add]
    calc p.eval (a + c * b) + q.eval (a + c * b) - (p.eval a + q.eval a)
        = (p.eval (a + c * b) - p.eval a) + (q.eval (a + c * b) - q.eval a) := by ring
      _ = c * qp + c * qq := by rw [hqp, hqq]
      _ = c * (qp + qq) := by ring
  | monomial n r =>
    simp only [Polynomial.eval_monomial]
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (a + c * b) a n
    refine ⟨r * b * q, ?_⟩
    have h1 : (a + c * b) - a = c * b := by ring
    rw [h1] at hq
    calc r * (a + c * b) ^ n - r * a ^ n = r * ((a + c * b) ^ n - a ^ n) := by ring
      _ = r * (c * b * q) := by rw [hq]
      _ = c * (r * b * q) := by ring

/-- Two-variable polynomial quotient when `P(a₁ + c*b₁, a₂ + c*b₂) - P(a₁, a₂)` is divided by `c`. -/
private theorem mvpoly2_eval_shift {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (P : Poly2 K) (a₁ a₂ c b₁ b₂ : R) :
    ∃ q : R, MvPolynomial.aeval ![a₁ + c * b₁, a₂ + c * b₂] P -
        MvPolynomial.aeval ![a₁, a₂] P = c * q := by
  induction P using MvPolynomial.induction_on with
  | C k =>
    refine ⟨0, ?_⟩
    simp
  | add P Q hP hQ =>
    obtain ⟨qP, hqP⟩ := hP
    obtain ⟨qQ, hqQ⟩ := hQ
    refine ⟨qP + qQ, ?_⟩
    simp only [map_add]
    calc (MvPolynomial.aeval ![a₁ + c * b₁, a₂ + c * b₂] P +
            MvPolynomial.aeval ![a₁ + c * b₁, a₂ + c * b₂] Q) -
          (MvPolynomial.aeval ![a₁, a₂] P + MvPolynomial.aeval ![a₁, a₂] Q)
        = (MvPolynomial.aeval ![a₁ + c * b₁, a₂ + c * b₂] P - MvPolynomial.aeval ![a₁, a₂] P) +
          (MvPolynomial.aeval ![a₁ + c * b₁, a₂ + c * b₂] Q - MvPolynomial.aeval ![a₁, a₂] Q) := by ring
      _ = c * qP + c * qQ := by rw [hqP, hqQ]
      _ = c * (qP + qQ) := by ring
  | mul_X P i hP =>
    obtain ⟨qP, hqP⟩ := hP
    have hi : ∃ qi, MvPolynomial.aeval ![a₁ + c * b₁, a₂ + c * b₂] (MvPolynomial.X i : Poly2 K) -
        MvPolynomial.aeval ![a₁, a₂] (MvPolynomial.X i : Poly2 K) = c * qi := by
      fin_cases i
      · exact ⟨b₁, by simp⟩
      · exact ⟨b₂, by simp⟩
    obtain ⟨qi, hqi⟩ := hi
    set u₁ := MvPolynomial.aeval ![a₁ + c * b₁, a₂ + c * b₂] P
    set u₀ := MvPolynomial.aeval ![a₁, a₂] P
    set v₁ := MvPolynomial.aeval ![a₁ + c * b₁, a₂ + c * b₂] (MvPolynomial.X i : Poly2 K)
    set v₀ := MvPolynomial.aeval ![a₁, a₂] (MvPolynomial.X i : Poly2 K)
    refine ⟨qP * v₁ + u₀ * qi, ?_⟩
    simp only [map_mul]
    change u₁ * v₁ - u₀ * v₀ = c * (qP * v₁ + u₀ * qi)
    calc u₁ * v₁ - u₀ * v₀ = (u₁ - u₀) * v₁ + u₀ * (v₁ - v₀) := by ring
      _ = (c * qP) * v₁ + u₀ * (c * qi) := by rw [hqP, hqi]
      _ = c * (qP * v₁ + u₀ * qi) := by ring

/-- Asanuma's explicit isomorphism `(AsanumaSubalg K (asanumaF K p))[W] ≃ₐ[K] MvPolynomial (Fin 4) K`
for any field `K` of characteristic `p`. -/
private theorem asanuma_stably_poly (K : Type*) [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    Nonempty ((AsanumaSubalg K (asanumaF K p))[X] ≃ₐ[K] MvPolynomial (Fin 4) K) := by
  let F := asanumaF K p
  let B := AsanumaSubalg K F
  have hF0 : F ≠ 0 := asanumaF_ne_zero K p
  have : IsDomain B := asanuma_isDomain K F
  -- Univariate curve parametrization `g1(U) = U - U^(p(p+1))`, `g2(U) = -U^(p^2)`
  let g1 : Polynomial K := Polynomial.X - Polynomial.X ^ (p * (p + 1))
  let g2 : Polynomial K := -(Polynomial.X ^ (p ^ 2))
  -- Inverse coordinate `U0(Z, T) = Z + (Z^p + T^(p+1))^(p+1)`
  let W0 : Poly2 K := (MvPolynomial.X 0) ^ p + (MvPolynomial.X 1) ^ (p + 1)
  let U0 : Poly2 K := MvPolynomial.X 0 + W0 ^ (p + 1)
  let P4 := MvPolynomial (Fin 4) K
  -- Key identity 1: `F(g1(u), g2(u)) = 0` in `P4`
  have hFg : ∀ (u : P4),
      MvPolynomial.aeval ![Polynomial.aeval u g1, Polynomial.aeval u g2] F = 0 := by
    intro u
    have : CharP P4 p := charP_of_injective_algebraMap (algebraMap K P4).injective p
    simp only [F, asanumaF, g1, g2, map_add, map_sub, map_neg, map_pow, MvPolynomial.aeval_X,
      Polynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sub_pow_prime_sq p, mul_comm p (p + 1), pow_mul (-(u ^ p ^ 2)), neg_pow_prime_succ p,
      ← pow_mul, ← pow_mul, ← pow_mul]
    have hexp : (p + 1) * p * p ^ 2 = p ^ 2 * ((p + 1) * p) := by ring
    rw [hexp]
    ring
  -- Key identity 2: `U0(g1(u), g2(u)) = u` in `P4`
  have hU0g : ∀ (u : P4),
      MvPolynomial.aeval ![Polynomial.aeval u g1, Polynomial.aeval u g2] U0 = u := by
    intro u
    have : CharP P4 p := charP_of_injective_algebraMap (algebraMap K P4).injective p
    simp only [U0, W0, g1, g2, map_add, map_sub, map_neg, map_pow, MvPolynomial.aeval_X,
      Polynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sub_pow_char (p := p), neg_pow_prime_succ p, ← pow_mul, ← pow_mul]
    have hexp : p * (p + 1) * p = p ^ 2 * (p + 1) := by ring
    rw [hexp]
    have hcancel : u ^ p - u ^ (p ^ 2 * (p + 1)) + u ^ (p ^ 2 * (p + 1)) = u ^ p := by ring
    rw [hcancel, ← pow_mul]
    ring
  -- Key identity 3: `Z - g1(U0(Z, T))` and `T - g2(U0(Z, T))` are divisible by `F` in `Poly2 K`
  have hdiv_U0p : F ∣ U0 ^ p - W0 := by
    have hW0p : W0 ^ p = F - MvPolynomial.X 1 := by
      simp only [W0, F, asanumaF]
      rw [add_pow_char (p := p), ← pow_mul, ← pow_mul, show p * p = p ^ 2 by ring,
        mul_comm (p + 1) p]
      ring
    have hU0p : U0 ^ p - W0 = (F - MvPolynomial.X 1) ^ (p + 1) - (-MvPolynomial.X 1) ^ (p + 1) := by
      simp only [U0]
      rw [add_pow_char (p := p), ← pow_mul, mul_comm (p + 1) p, pow_mul, hW0p,
        neg_pow_prime_succ p]
      simp only [W0]
      ring
    rw [hU0p]
    have hd := sub_dvd_pow_sub_pow (F - MvPolynomial.X 1) (-MvPolynomial.X 1) (p + 1)
    rwa [show (F - MvPolynomial.X 1) - (-MvPolynomial.X 1) = F by ring] at hd
  have hdiv_Z : ∃ h1 : Poly2 K,
      MvPolynomial.X 0 - Polynomial.aeval U0 g1 = F * h1 := by
    have heq : MvPolynomial.X 0 - Polynomial.aeval U0 g1 = (U0 ^ p) ^ (p + 1) - W0 ^ (p + 1) := by
      simp only [g1, map_sub, map_pow, Polynomial.aeval_X, ← pow_mul]
      simp only [U0]
      ring
    rw [heq]
    exact dvd_trans hdiv_U0p (sub_dvd_pow_sub_pow (U0 ^ p) W0 (p + 1))
  have hdiv_T : ∃ h2 : Poly2 K,
      MvPolynomial.X 1 - Polynomial.aeval U0 g2 = F * h2 := by
    have hW0p : MvPolynomial.X 1 + W0 ^ p = F := by
      simp only [W0, F, asanumaF]
      rw [add_pow_char (p := p), ← pow_mul, ← pow_mul, show p * p = p ^ 2 by ring,
        mul_comm (p + 1) p]
      ring
    have heq : MvPolynomial.X 1 - Polynomial.aeval U0 g2 = F + (U0 ^ p - W0) ^ p := by
      simp only [g2, map_neg, map_pow, Polynomial.aeval_X]
      rw [sub_pow_char (p := p), ← pow_mul, show p * p = p ^ 2 by ring, ← hW0p]
      ring
    rw [heq]
    exact dvd_add dvd_rfl (dvd_trans hdiv_U0p (dvd_pow_self _ hp.out.ne_zero))
  obtain ⟨h1, hh1⟩ := hdiv_Z
  obtain ⟨h2, hh2⟩ := hdiv_T
  -- Generators of `B` and `B[W]`
  let bx : B := ⟨lx K, Algebra.subset_adjoin (by simp)⟩
  let by_ : B := ⟨ly K F, Algebra.subset_adjoin (by simp)⟩
  let bz : B := ⟨lz K, Algebra.subset_adjoin (by simp)⟩
  let bt : B := ⟨lt K, Algebra.subset_adjoin (by simp)⟩
  have hBrel : bx ^ 2 * by_ = MvPolynomial.aeval ![bz, bt] F := by
    apply Subtype.ext
    change (lx K) ^ 2 * ly K F = (MvPolynomial.aeval ![bz, bt] F).1
    rw [asanuma_rel K F]
    have h_ev : ∀ P : Poly2 K, (MvPolynomial.aeval ![bz, bt] P).1 = LaurentPolynomial.C P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c => simp [algebraMap_ambL]
      | add P Q hP hQ => simp [hP, hQ]
      | mul_X P i hP =>
        simp only [map_mul, Subalgebra.coe_mul, hP]
        fin_cases i
        · simp [bz, lz]
        · simp [bt, lt]
    exact (h_ev F).symm
  -- Build `Φ : MvPolynomial (Fin 4) K →ₐ[K] B[X]` (variables: 0=X, 1=U, 2=Z₁, 3=T₁)
  let bX : B[X] := Polynomial.C bx
  let bY : B[X] := Polynomial.C by_
  let bZ : B[X] := Polynomial.C bz
  let bT : B[X] := Polynomial.C bt
  let bW : B[X] := Polynomial.X
  let bU0 : B[X] := MvPolynomial.aeval ![bZ, bT] U0
  let bU : B[X] := bU0 + bX ^ 2 * bW
  obtain ⟨dg1, hdg1⟩ := poly_eval_add_mul_sub (g1.map (algebraMap K B[X])) bU0 (bX ^ 2) bW
  obtain ⟨dg2, hdg2⟩ := poly_eval_add_mul_sub (g2.map (algebraMap K B[X])) bU0 (bX ^ 2) bW
  have hdg1' : Polynomial.aeval bU g1 - Polynomial.aeval bU0 g1 = bX ^ 2 * dg1 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hdg1
  have hdg2' : Polynomial.aeval bU g2 - Polynomial.aeval bU0 g2 = bX ^ 2 * dg2 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hdg2
  let bZ1 : B[X] := bY * MvPolynomial.aeval ![bZ, bT] h1 - dg1
  let bT1 : B[X] := bY * MvPolynomial.aeval ![bZ, bT] h2 - dg2
  let Φ : MvPolynomial (Fin 4) K →ₐ[K] B[X] := MvPolynomial.aeval ![bX, bU, bZ1, bT1]
  have hF_eval_B : MvPolynomial.aeval ![bZ, bT] F = bX ^ 2 * bY := by
    have : MvPolynomial.aeval ![bZ, bT] F =
        Polynomial.C (MvPolynomial.aeval ![bz, bt] F) := by
      have h_eq : (MvPolynomial.aeval ![bZ, bT] : Poly2 K →ₐ[K] B[X]) =
          (Polynomial.CAlgHom (R := K) (A := B)).comp (MvPolynomial.aeval ![bz, bt]) := by
        apply MvPolynomial.algHom_ext
        intro i; fin_cases i <;> simp [bZ, bT]
      exact AlgHom.congr_fun h_eq F
    rw [this, ← hBrel, map_mul, map_pow]
  have hΦ_Z : Polynomial.aeval bU g1 + bX ^ 2 * bZ1 = bZ := by
    have hh1_eval := congrArg (MvPolynomial.aeval ![bZ, bT]) hh1
    simp only [map_sub, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero] at hh1_eval
    have hg1_comp : MvPolynomial.aeval ![bZ, bT] (Polynomial.aeval U0 g1) =
        Polynomial.aeval bU0 g1 := by
      simpa [bU0] using (Polynomial.aeval_algHom_apply
        (MvPolynomial.aeval ![bZ, bT]) U0 g1).symm
    rw [hg1_comp, hF_eval_B] at hh1_eval
    calc Polynomial.aeval bU g1 + bX ^ 2 * bZ1
        = Polynomial.aeval bU0 g1 + (Polynomial.aeval bU g1 - Polynomial.aeval bU0 g1) +
            bX ^ 2 * (bY * MvPolynomial.aeval ![bZ, bT] h1 - dg1) := by ring
      _ = Polynomial.aeval bU0 g1 + bX ^ 2 * dg1 +
            bX ^ 2 * (bY * MvPolynomial.aeval ![bZ, bT] h1 - dg1) := by rw [hdg1']
      _ = Polynomial.aeval bU0 g1 + bX ^ 2 * bY * MvPolynomial.aeval ![bZ, bT] h1 := by ring
      _ = bZ := by rw [← hh1_eval]; ring
  have hΦ_T : Polynomial.aeval bU g2 + bX ^ 2 * bT1 = bT := by
    have hh2_eval := congrArg (MvPolynomial.aeval ![bZ, bT]) hh2
    simp only [map_sub, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_one,
      Matrix.cons_val_zero] at hh2_eval
    have hg2_comp : MvPolynomial.aeval ![bZ, bT] (Polynomial.aeval U0 g2) =
        Polynomial.aeval bU0 g2 := by
      simpa [bU0] using (Polynomial.aeval_algHom_apply
        (MvPolynomial.aeval ![bZ, bT]) U0 g2).symm
    rw [hg2_comp, hF_eval_B] at hh2_eval
    calc Polynomial.aeval bU g2 + bX ^ 2 * bT1
        = Polynomial.aeval bU0 g2 + (Polynomial.aeval bU g2 - Polynomial.aeval bU0 g2) +
            bX ^ 2 * (bY * MvPolynomial.aeval ![bZ, bT] h2 - dg2) := by ring
      _ = Polynomial.aeval bU0 g2 + bX ^ 2 * dg2 +
            bX ^ 2 * (bY * MvPolynomial.aeval ![bZ, bT] h2 - dg2) := by rw [hdg2']
      _ = Polynomial.aeval bU0 g2 + bX ^ 2 * bY * MvPolynomial.aeval ![bZ, bT] h2 := by ring
      _ = bT := by rw [← hh2_eval]; ring
  -- Build `Ψ : B[X] →ₐ[K] MvPolynomial (Fin 4) K`
  let pX : P4 := MvPolynomial.X 0
  let pU : P4 := MvPolynomial.X 1
  let pZ1 : P4 := MvPolynomial.X 2
  let pT1 : P4 := MvPolynomial.X 3
  let pZ : P4 := Polynomial.aeval pU g1 + pX ^ 2 * pZ1
  let pT : P4 := Polynomial.aeval pU g2 + pX ^ 2 * pT1
  obtain ⟨qF, hqF⟩ := mvpoly2_eval_shift F (Polynomial.aeval pU g1) (Polynomial.aeval pU g2)
    (pX ^ 2) pZ1 pT1
  have hqF' : pX ^ 2 * qF = MvPolynomial.aeval ![pZ, pT] F := by
    rw [hFg pU, sub_zero] at hqF
    exact hqF.symm
  obtain ⟨qU, hqU⟩ := mvpoly2_eval_shift U0 (Polynomial.aeval pU g1) (Polynomial.aeval pU g2)
    (pX ^ 2) pZ1 pT1
  have hqU' : MvPolynomial.aeval ![pZ, pT] U0 - pU = pX ^ 2 * qU := by
    rwa [hU0g pU] at hqU
  obtain ⟨Ψ0, hΨ0x, hΨ0y, hΨ0z, hΨ0t⟩ := asanuma_lift_exists hF0 pX qF pZ pT hqF'
  let Ψ : B[X] →ₐ[K] P4 := Polynomial.eval₂AlgHom Ψ0 (-qU) (fun _ ↦ Commute.all _ _)
  -- Verify `Ψ ∘ Φ = id` on generators `0, 1, 2, 3`
  have hΨΦ : Ψ.comp Φ = AlgHom.id K P4 := by
    have hΨ_C : ∀ b : B, Ψ (Polynomial.C b) = Ψ0 b := fun b ↦ by
      simp [Ψ]
    have hΨ_X : Ψ bW = -qU := by simp [Ψ, bW]
    have hΨ_bX : Ψ bX = pX := by rw [hΨ_C]; exact hΨ0x
    have hΨ_bY : Ψ bY = qF := by rw [hΨ_C]; exact hΨ0y
    have hΨ_bZ : Ψ bZ = pZ := by rw [hΨ_C]; exact hΨ0z
    have hΨ_bT : Ψ bT = pT := by rw [hΨ_C]; exact hΨ0t
    have hΨ_bU : Ψ bU = pU := by
      have hU0_map : Ψ bU0 = MvPolynomial.aeval ![pZ, pT] U0 := by
        have heq : Ψ.comp (MvPolynomial.aeval ![bZ, bT]) = MvPolynomial.aeval ![pZ, pT] := by
          apply MvPolynomial.algHom_ext
          intro i; fin_cases i
          · simpa using hΨ_bZ
          · simpa using hΨ_bT
        exact AlgHom.congr_fun heq U0
      simp only [bU, map_add, map_mul, map_pow, hU0_map, hΨ_bX, hΨ_X]
      calc MvPolynomial.aeval ![pZ, pT] U0 + pX ^ 2 * -qU
          = pU + (MvPolynomial.aeval ![pZ, pT] U0 - pU - pX ^ 2 * qU) := by ring
        _ = pU := by rw [hqU', sub_self, add_zero]
    have hpX2_ne : pX ^ 2 ≠ 0 := pow_ne_zero 2 (MvPolynomial.X_ne_zero 0)
    have hΨ_bZ1 : Ψ bZ1 = pZ1 := by
      apply mul_left_cancel₀ hpX2_ne
      have h := congrArg Ψ hΦ_Z
      simp only [map_add, map_mul, map_pow, hΨ_bX, hΨ_bZ] at h
      have hg1_map : Ψ (Polynomial.aeval bU g1) = Polynomial.aeval pU g1 := by
        simpa [hΨ_bU] using (Polynomial.aeval_algHom_apply Ψ bU g1).symm
      rw [hg1_map] at h
      calc pX ^ 2 * Ψ bZ1 = (Polynomial.aeval pU g1 + pX ^ 2 * Ψ bZ1) - Polynomial.aeval pU g1 := by ring
        _ = pZ - Polynomial.aeval pU g1 := by rw [h]
        _ = pX ^ 2 * pZ1 := by simp only [pZ]; ring
    have hΨ_bT1 : Ψ bT1 = pT1 := by
      apply mul_left_cancel₀ hpX2_ne
      have h := congrArg Ψ hΦ_T
      simp only [map_add, map_mul, map_pow, hΨ_bX, hΨ_bT] at h
      have hg2_map : Ψ (Polynomial.aeval bU g2) = Polynomial.aeval pU g2 := by
        simpa [hΨ_bU] using (Polynomial.aeval_algHom_apply Ψ bU g2).symm
      rw [hg2_map] at h
      calc pX ^ 2 * Ψ bT1 = (Polynomial.aeval pU g2 + pX ^ 2 * Ψ bT1) - Polynomial.aeval pU g2 := by ring
        _ = pT - Polynomial.aeval pU g2 := by rw [h]
        _ = pX ^ 2 * pT1 := by simp only [pT]; ring
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp only [AlgHom.comp_apply, Φ, MvPolynomial.aeval_X]; exact hΨ_bX
    · simp only [AlgHom.comp_apply, Φ, MvPolynomial.aeval_X]; exact hΨ_bU
    · simp only [AlgHom.comp_apply, Φ, MvPolynomial.aeval_X]; exact hΨ_bZ1
    · simp only [AlgHom.comp_apply, Φ, MvPolynomial.aeval_X]; exact hΨ_bT1
  -- Verify `Φ ∘ Ψ = id` on `C b` (`b ∈ {bx, by_, bz, bt}`) and `X` (`bW`)
  have hΦΨ : Φ.comp Ψ = AlgHom.id K B[X] := by
    have hΦ_pX : Φ pX = bX := by simp [Φ, pX]
    have hΦ_pU : Φ pU = bU := by simp [Φ, pU]
    have hΦ_pZ1 : Φ pZ1 = bZ1 := by simp [Φ, pZ1]
    have hΦ_pT1 : Φ pT1 = bT1 := by simp [Φ, pT1]
    have hΦ_pZ : Φ pZ = bZ := by
      have hg1_map : Φ (Polynomial.aeval pU g1) = Polynomial.aeval bU g1 := by
        simpa [hΦ_pU] using (Polynomial.aeval_algHom_apply Φ pU g1).symm
      simp only [pZ, map_add, map_mul, map_pow, hg1_map, hΦ_pX, hΦ_pZ1, hΦ_Z]
    have hΦ_pT : Φ pT = bT := by
      have hg2_map : Φ (Polynomial.aeval pU g2) = Polynomial.aeval bU g2 := by
        simpa [hΦ_pU] using (Polynomial.aeval_algHom_apply Φ pU g2).symm
      simp only [pT, map_add, map_mul, map_pow, hg2_map, hΦ_pX, hΦ_pT1, hΦ_T]
    have hbX2_ne : bX ^ 2 ≠ 0 := by
      apply pow_ne_zero 2
      intro h0
      have := Polynomial.C_eq_zero.mp h0
      have h1 : (lx K).coeff 1 = 0 := by
        rw [show lx K = bx.1 from rfl, congrArg Subtype.val this]; rfl
      simp [lx] at h1
    have hΦ_qF : Φ qF = bY := by
      apply mul_left_cancel₀ hbX2_ne
      have h := congrArg Φ hqF'
      simp only [map_mul, map_pow, hΦ_pX] at h
      have hF_map : Φ (MvPolynomial.aeval ![pZ, pT] F) = MvPolynomial.aeval ![bZ, bT] F := by
        have heq : Φ.comp (MvPolynomial.aeval ![pZ, pT]) = MvPolynomial.aeval ![bZ, bT] := by
          apply MvPolynomial.algHom_ext
          intro i; fin_cases i
          · simpa using hΦ_pZ
          · simpa using hΦ_pT
        exact AlgHom.congr_fun heq F
      rw [hF_map] at h
      rw [h, hF_eval_B]
    have hΦ_negqU : Φ (-qU) = bW := by
      apply mul_left_cancel₀ hbX2_ne
      have h := congrArg Φ hqU'
      simp only [map_sub, map_mul, map_pow, hΦ_pX, hΦ_pU] at h
      have hU0_map : Φ (MvPolynomial.aeval ![pZ, pT] U0) = bU0 := by
        have heq : Φ.comp (MvPolynomial.aeval ![pZ, pT]) = MvPolynomial.aeval ![bZ, bT] := by
          apply MvPolynomial.algHom_ext
          intro i; fin_cases i
          · simpa using hΦ_pZ
          · simpa using hΦ_pT
        exact AlgHom.congr_fun heq U0
      rw [hU0_map] at h
      rw [map_neg]
      calc bX ^ 2 * -(Φ qU) = -(bX ^ 2 * Φ qU) := by ring
        _ = -(bU0 - bU) := by rw [← h]
        _ = bX ^ 2 * bW := by simp only [bU]; ring
    have hC_eq : (Φ.comp Ψ).comp (Polynomial.CAlgHom (R := K) (A := B)) =
        Polynomial.CAlgHom (R := K) (A := B) := by
      apply asanuma_hom_ext
      · change Φ (Ψ bX) = bX
        exact (congrArg Φ (by simpa [Ψ, bX] using hΨ0x)).trans hΦ_pX
      · change Φ (Ψ bY) = bY
        exact (congrArg Φ (by simpa [Ψ, bY] using hΨ0y)).trans hΦ_qF
      · change Φ (Ψ bZ) = bZ
        exact (congrArg Φ (by simpa [Ψ, bZ] using hΨ0z)).trans hΦ_pZ
      · change Φ (Ψ bT) = bT
        exact (congrArg Φ (by simpa [Ψ, bT] using hΨ0t)).trans hΦ_pT
    apply Polynomial.algHom_ext'
    · exact hC_eq
    · change Φ (Ψ bW) = bW
      rw [show Ψ bW = -qU by simp [Ψ, bW], hΦ_negqU]
  exact ⟨AlgEquiv.ofAlgHom Ψ Φ hΨΦ hΦΨ⟩

end AsanumaAlgebra

/-! ### Section 4: Exponential maps, Miyanishi's Theorem, Derksen invariant, and base change -/

section ExponentialMaps

/-- An exponential map (locally finite iterative higher derivation / $\mathbb{G}_a$-action) on a
`k`-algebra `R` is a `k`-algebra homomorphism `φ : R →ₐ[k] R[X]` satisfying the counit law
`(φ r).coeff 0 = r` and the coassociativity law
`(φ ((φ r).coeff j)).coeff m = ((j + m).choose j : R) * (φ r).coeff (j + m)`. -/
private structure IsExpMap (k R : Type*) [CommSemiring k] [Semiring R] [Algebra k R]
    (φ : R →ₐ[k] R[X]) : Prop where
  coeff_zero : ∀ r : R, (φ r).coeff 0 = r
  coeff_comp : ∀ (r : R) (j m : ℕ),
    (φ ((φ r).coeff j)).coeff m = ((j + m).choose j : R) * (φ r).coeff (j + m)

/-- The ring of invariants `R^φ = { r ∈ R | φ r = C r }` of an exponential map `φ`. -/
private noncomputable def expInvariants {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
    (φ : R →ₐ[k] R[X]) : Subalgebra k R where
  carrier := { r : R | φ r = Polynomial.C r }
  mul_mem' := fun {a b} ha hb ↦ by
    change φ (a * b) = Polynomial.C (a * b)
    rw [map_mul, ha, hb, map_mul]
  one_mem' := by
    change φ 1 = Polynomial.C 1
    rw [map_one, map_one]
  add_mem' := fun {a b} ha hb ↦ by
    change φ (a + b) = Polynomial.C (a + b)
    rw [map_add, ha, hb, map_add]
  zero_mem' := by
    change φ 0 = Polynomial.C 0
    rw [map_zero, map_zero]
  algebraMap_mem' := fun c ↦ by
    change φ (algebraMap k R c) = Polynomial.C (algebraMap k R c)
    rw [AlgHom.commutes]
    rfl

/-- An exponential map is nontrivial if some element is not invariant. -/
private def IsNontrivialExpMap {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
    (φ : R →ₐ[k] R[X]) : Prop :=
  ∃ r : R, φ r ≠ Polynomial.C r

private theorem expMap_eq_C_iff_natDegree_eq_zero {k R : Type*} [CommSemiring k] [Semiring R]
    [Algebra k R] {φ : R →ₐ[k] R[X]} (hφ : IsExpMap k R φ) (r : R) :
    φ r = Polynomial.C r ↔ (φ r).natDegree = 0 := by
  constructor
  · intro h; rw [h, Polynomial.natDegree_C]
  · intro h
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, hφ.coeff_zero r]

private theorem expMap_ne_zero {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
    {φ : R →ₐ[k] R[X]} (hφ : IsExpMap k R φ) {r : R} (hr : r ≠ 0) : φ r ≠ 0 := by
  intro h
  have h0 := congrArg (fun P : R[X] ↦ P.coeff 0) h
  rw [hφ.coeff_zero r, Polynomial.coeff_zero] at h0
  exact hr h0

private theorem expInvariants_factorially_closed {k R : Type*} [CommSemiring k] [Semiring R]
    [IsDomain R] [Algebra k R] {φ : R →ₐ[k] R[X]} (hφ : IsExpMap k R φ)
    {a b : R} (hab : a * b ∈ expInvariants φ) (ha : a ≠ 0) (hb : b ≠ 0) :
    a ∈ expInvariants φ ∧ b ∈ expInvariants φ := by
  have h0 : (φ (a * b)).natDegree = 0 :=
    (expMap_eq_C_iff_natDegree_eq_zero hφ (a * b)).mp hab
  rw [map_mul, Polynomial.natDegree_mul (expMap_ne_zero hφ ha) (expMap_ne_zero hφ hb)] at h0
  exact ⟨(expMap_eq_C_iff_natDegree_eq_zero hφ a).mpr (Nat.eq_zero_of_add_eq_zero_right h0),
         (expMap_eq_C_iff_natDegree_eq_zero hφ b).mpr (Nat.eq_zero_of_add_eq_zero_left h0)⟩

/-- Conjugate an exponential map along an algebra equivalence `e : R ≃ₐ[k] S`. -/
private noncomputable def conjExpMap {k R S : Type*} [CommSemiring k] [Semiring R] [Semiring S]
    [Algebra k R] [Algebra k S] (e : R ≃ₐ[k] S) (φ : R →ₐ[k] R[X]) : S →ₐ[k] S[X] :=
  (Polynomial.mapAlgHom e.toAlgHom).comp (φ.comp e.symm.toAlgHom)

private theorem conjExpMap_coeff {k R S : Type*} [CommSemiring k] [Semiring R] [Semiring S]
    [Algebra k R] [Algebra k S] (e : R ≃ₐ[k] S) (φ : R →ₐ[k] R[X]) (s : S) (j : ℕ) :
    (conjExpMap e φ s).coeff j = e ((φ (e.symm s)).coeff j) := by
  simp [conjExpMap]

private theorem conjExpMap_isExpMap {k R S : Type*} [CommSemiring k] [Semiring R] [Semiring S]
    [Algebra k R] [Algebra k S] (e : R ≃ₐ[k] S) {φ : R →ₐ[k] R[X]} (hφ : IsExpMap k R φ) :
    IsExpMap k S (conjExpMap e φ) where
  coeff_zero := fun s ↦ by
    rw [conjExpMap_coeff, hφ.coeff_zero, e.apply_symm_apply]
  coeff_comp := fun s j m ↦ by
    rw [conjExpMap_coeff, conjExpMap_coeff, conjExpMap_coeff, e.symm_apply_apply,
      hφ.coeff_comp, map_mul, map_natCast]

private theorem conjExpMap_nontrivial {k R S : Type*} [CommSemiring k] [Semiring R] [Semiring S]
    [Algebra k R] [Algebra k S] (e : R ≃ₐ[k] S) {φ : R →ₐ[k] R[X]}
    (hn : IsNontrivialExpMap φ) : IsNontrivialExpMap (conjExpMap e φ) := by
  obtain ⟨r, hr⟩ := hn
  refine ⟨e r, fun h ↦ hr ?_⟩
  apply Polynomial.ext
  intro j
  have hj := congrArg (fun P : S[X] ↦ P.coeff j) h
  rw [conjExpMap_coeff, e.symm_apply_apply] at hj
  cases j with
  | zero =>
    rw [Polynomial.coeff_C_zero] at hj
    rw [Polynomial.coeff_C_zero]
    exact e.injective hj
  | succ j =>
    rw [Polynomial.coeff_C_succ] at hj
    rw [Polynomial.coeff_C_succ]
    exact e.injective (by simpa using hj)

private theorem mem_expInvariants_conj {k R S : Type*} [CommSemiring k] [Semiring R] [Semiring S]
    [Algebra k R] [Algebra k S] (e : R ≃ₐ[k] S) (φ : R →ₐ[k] R[X]) (r : R)
    (hr : r ∈ expInvariants φ) : e r ∈ expInvariants (conjExpMap e φ) := by
  change conjExpMap e φ (e r) = Polynomial.C (e r)
  have h1 : φ r = Polynomial.C r := hr
  simp [conjExpMap, h1]

/-- Coordinate shift `X i ↦ X i + U`, `X j ↦ X j` (`j ≠ i`) on `MvPolynomial (Fin 3) k`. -/
private noncomputable def coordShift (k : Type*) [Field k] (i : Fin 3) :
    MvPolynomial (Fin 3) k →ₐ[k] (MvPolynomial (Fin 3) k)[X] :=
  MvPolynomial.aeval fun j ↦
    if j = i then Polynomial.C (MvPolynomial.X j) + Polynomial.X
    else Polynomial.C (MvPolynomial.X j)

private theorem coordShift_isExpMap (k : Type*) [Field k] (i : Fin 3) :
    IsExpMap k (MvPolynomial (Fin 3) k) (coordShift k i) := by
  let A := MvPolynomial (Fin 3) k
  let φ := coordShift k i
  have hc0 : ∀ r : A, (φ r).coeff 0 = r := by
    let ev0 : A[X] →+* A := Polynomial.evalRingHom 0
    have heq : ev0.comp φ.toRingHom = RingHom.id A := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, φ, coordShift, MvPolynomial.aeval_C, ev0]
        change Polynomial.eval 0 (Polynomial.C (MvPolynomial.C c)) = MvPolynomial.C c
        simp
      · intro j
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, φ, coordShift, MvPolynomial.aeval_X, ev0]
        split_ifs
        · change Polynomial.eval 0 (Polynomial.C (MvPolynomial.X j) + Polynomial.X) =
            MvPolynomial.X j
          simp
        · change Polynomial.eval 0 (Polynomial.C (MvPolynomial.X j)) = MvPolynomial.X j
          simp
    intro r
    have h := RingHom.congr_fun heq r
    change Polynomial.eval 0 (φ r) = r at h
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact h
  -- Coassociativity via `MvPolynomial.induction_on`
  have hcomp_poly : ∀ r : A, (φ r).map (φ : A →+* A[X]) =
      Polynomial.eval₂ (Polynomial.C.comp Polynomial.C)
        (Polynomial.C Polynomial.X + Polynomial.X) (φ r) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      have hφc : φ (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
        simp [φ, coordShift]
      rw [hφc, Polynomial.map_C, Polynomial.eval₂_C]
      simp [hφc]
    | add p q hp hq =>
      rw [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
    | mul_X p j hp =>
      have heval2_mul : ∀ P Q : A[X],
          Polynomial.eval₂ (Polynomial.C.comp Polynomial.C)
            (Polynomial.C Polynomial.X + Polynomial.X) (P * Q) =
          Polynomial.eval₂ (Polynomial.C.comp Polynomial.C)
            (Polynomial.C Polynomial.X + Polynomial.X) P *
          Polynomial.eval₂ (Polynomial.C.comp Polynomial.C)
            (Polynomial.C Polynomial.X + Polynomial.X) Q := by
        intro P Q
        induction P using Polynomial.induction_on' with
        | add u v hu hv =>
          rw [add_mul, Polynomial.eval₂_add, Polynomial.eval₂_add, hu, hv, add_mul]
        | monomial n c =>
          induction Q using Polynomial.induction_on' with
          | add u v hu hv =>
            rw [mul_add, Polynomial.eval₂_add, Polynomial.eval₂_add, hu, hv, mul_add]
          | monomial m d =>
            rw [Polynomial.monomial_mul_monomial, Polynomial.eval₂_monomial,
              Polynomial.eval₂_monomial, Polynomial.eval₂_monomial, map_mul, pow_add]
            ring
      rw [map_mul, Polynomial.map_mul, heval2_mul, hp]
      congr 1
      simp only [φ, coordShift, MvPolynomial.aeval_X]
      split_ifs with hji
      · subst hji
        rw [Polynomial.map_add, Polynomial.map_C, Polynomial.map_X,
          Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X]
        simp only [RingHom.comp_apply, RingHom.coe_coe]
        change Polynomial.C (coordShift k j (MvPolynomial.X j)) + Polynomial.X =
          Polynomial.C (Polynomial.C (MvPolynomial.X j)) + (Polynomial.C Polynomial.X + Polynomial.X)
        simp only [coordShift, MvPolynomial.aeval_X, ↓reduceIte, map_add]
        ring
      · rw [Polynomial.map_C, Polynomial.eval₂_C]
        simp only [RingHom.comp_apply, RingHom.coe_coe]
        change Polynomial.C (coordShift k i (MvPolynomial.X j)) =
          Polynomial.C (Polynomial.C (MvPolynomial.X j))
        simp only [coordShift, MvPolynomial.aeval_X, hji, ↓reduceIte]
  have hcoeff_eval2 : ∀ (P : A[X]) (j m : ℕ),
      ((Polynomial.eval₂ (Polynomial.C.comp Polynomial.C)
        (Polynomial.C Polynomial.X + Polynomial.X) P).coeff j).coeff m =
        ((j + m).choose j : A) * P.coeff (j + m) := by
    intro P j m
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval₂_add, Polynomial.coeff_add, hp, hq, mul_add]
    | monomial n a =>
      rw [Polynomial.eval₂_monomial]
      simp only [RingHom.comp_apply]
      have hbin : (Polynomial.C (Polynomial.X : A[X]) + (Polynomial.X : A[X][X])) ^ n =
          ∑ r ∈ Finset.range (n + 1),
            Polynomial.C ((n.choose r : A[X]) * Polynomial.X ^ (n - r)) * Polynomial.X ^ r := by
        rw [add_comm (Polynomial.C (Polynomial.X : A[X])),
          (Commute.all (Polynomial.X : A[X][X]) (Polynomial.C Polynomial.X)).add_pow]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.C_mul]
        ring
      rw [hbin, Finset.mul_sum]
      simp only [Polynomial.finsetSum_coeff]
      have hterm : ∀ r ∈ Finset.range (n + 1),
          ((Polynomial.C (Polynomial.C a) *
              (Polynomial.C ((n.choose r : A[X]) * Polynomial.X ^ (n - r)) *
                Polynomial.X ^ r)).coeff j).coeff m =
            if r = j ∧ n - r = m then (n.choose r : A) * a else 0 := by
        intro r _
        rw [← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
        by_cases hrj : r = j
        · subst hrj
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          rw [mul_comm (Polynomial.C a), mul_assoc, mul_comm (Polynomial.X ^ (n - r)),
            ← mul_assoc, ← Polynomial.C_eq_natCast, ← map_mul, Polynomial.coeff_C_mul_X_pow]
          by_cases hnm : n - r = m
          · subst hnm; simp [mul_comm]
          · simp [hnm, Ne.symm hnm]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hrj), Polynomial.coeff_zero]
          simp [hrj]
      rw [Finset.sum_congr rfl hterm]
      by_cases hn : n = j + m
      · subst hn
        have hjmem : j ∈ Finset.range (j + m + 1) := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single j]
        · simp only [true_and, Nat.add_sub_cancel_left, ↓reduceIte, Polynomial.coeff_monomial]
        · intro r _ hrj; simp [hrj]
        · intro h; exact absurd hjmem h
      · rw [Finset.sum_eq_zero]
        · rw [Polynomial.coeff_monomial]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, mul_zero]
        · intro r hr
          have hrle : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          split_ifs with h
          · exact absurd (by omega : n = j + m) hn
          · rfl
  refine ⟨hc0, fun r j m ↦ ?_⟩
  change (φ ((φ r).coeff j)).coeff m = ((j + m).choose j : A) * (φ r).coeff (j + m)
  have h := congrArg (fun Q : A[X][X] ↦ (Q.coeff j).coeff m) (hcomp_poly r)
  rw [Polynomial.coeff_map] at h
  change (φ ((φ r).coeff j)).coeff m = _ at h
  rw [h, hcoeff_eval2 (φ r) j m]

private theorem coordShift_nontrivial (k : Type*) [Field k] (i : Fin 3) :
    IsNontrivialExpMap (coordShift k i) := by
  refine ⟨MvPolynomial.X i, fun h ↦ ?_⟩
  have h1 := congrArg (fun P : (MvPolynomial (Fin 3) k)[X] ↦ P.coeff 1) h
  simp only [coordShift, MvPolynomial.aeval_X, ↓reduceIte, Polynomial.coeff_add,
    Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_X_one] at h1
  exact one_ne_zero h1

private theorem coordShift_fixes_ne (k : Type*) [Field k] {i j : Fin 3} (hji : j ≠ i) :
    MvPolynomial.X j ∈ expInvariants (coordShift k i) := by
  change coordShift k i (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X j)
  simp [coordShift, hji]

/-- Derksen-invariant obstruction: if every nontrivial exponential map on `R` has invariants
contained in a proper subalgebra `S < ⊤`, then `R` is not isomorphic to `k[X₀, X₁, X₂]`. -/
private theorem not_algEquiv_mvPoly3_of_invariants_lt {k R : Type*} [Field k] [Semiring R]
    [Algebra k R] {S : Subalgebra k R} (hS : S ≠ ⊤)
    (hinv : ∀ φ : R →ₐ[k] R[X], IsExpMap k R φ → IsNontrivialExpMap φ → expInvariants φ ≤ S) :
    ¬ Nonempty (MvPolynomial (Fin 3) k ≃ₐ[k] R) := by
  rintro ⟨e⟩
  have htop : S = ⊤ := by
    rw [eq_top_iff]
    intro r _
    have hpre : e.symm r ∈ S.comap e.toAlgHom := by
      have hle : (⊤ : Subalgebra k (MvPolynomial (Fin 3) k)) ≤ S.comap e.toAlgHom := by
        rw [← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
        rintro _ ⟨j, rfl⟩
        -- Pick `i : Fin 3` distinct from `j`
        obtain ⟨i, hji⟩ : ∃ i : Fin 3, j ≠ i := by
          fin_cases j
          · exact ⟨1, by decide⟩
          · exact ⟨0, by decide⟩
          · exact ⟨0, by decide⟩
        have hψ_exp := conjExpMap_isExpMap e (coordShift_isExpMap k i)
        have hψ_nt := conjExpMap_nontrivial e (coordShift_nontrivial k i)
        have hmem := mem_expInvariants_conj e (coordShift k i) (MvPolynomial.X j)
          (coordShift_fixes_ne k hji)
        exact hinv _ hψ_exp hψ_nt hmem
      exact hle trivial
    simpa using hpre
  exact hS htop

/-- Every positive natural number factors as `p ^ r * m` with `¬ (p ∣ m)`. -/
private theorem exists_pow_prime_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 0 < n → ∃ r m : ℕ, n = p ^ r * m ∧ ¬ (p ∣ m) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hd : p ∣ n
    · obtain ⟨k, rfl⟩ := hd
      have hk0 : 0 < k := Nat.pos_of_mul_pos_left hn
      have hlt : k < p * k := by nlinarith [hp.one_lt]
      obtain ⟨r, m, hkm, hnd⟩ := ih k hlt hk0
      refine ⟨r + 1, m, ?_, hnd⟩
      rw [hkm, pow_succ]; ring
    · exact ⟨0, n, by simp, hd⟩

/-- Elementary Lucas lemma: in char `p`, `(p ^ r * m).choose (p ^ r) = m` (hence `≠ 0` if `¬ p ∣ m`). -/
private theorem choose_pow_prime_mul_eq {D : Type*} [CommRing D] {p : ℕ}
    [hp : Fact p.Prime] [CharP D p] (r m : ℕ) :
    (((p ^ r * m).choose (p ^ r) : ℕ) : D) = (m : D) := by
  have h1 : (1 + (Polynomial.X : D[X])) ^ (p ^ r * m) = (1 + Polynomial.X ^ (p ^ r)) ^ m := by
    rw [pow_mul, add_pow_char_pow (p := p) (n := r), one_pow]
  have h2 := congrArg (fun P : D[X] ↦ P.coeff (p ^ r)) h1
  have hlhs : ((1 + (Polynomial.X : D[X])) ^ (p ^ r * m)).coeff (p ^ r) =
      (((p ^ r * m).choose (p ^ r) : ℕ) : D) := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, Polynomial.finsetSum_coeff]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
        pow_zero, Nat.cast_one, mul_one, Polynomial.coeff_one]
      have hne : p ^ r ≠ 0 := pow_ne_zero r hp.out.ne_zero
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      have h0 : (0 : ℕ).choose (p ^ r) = 0 := Nat.choose_eq_zero_of_lt (pow_pos hp.out.pos r)
      rw [h0, Nat.cast_zero]
    · have hmem' : p ^ r ∈ Finset.range (p ^ r * m + 1) := by
        rw [Finset.mem_range]
        have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hpos : 0 < p ^ r := pow_pos hp.out.pos r
        nlinarith
      rw [Finset.sum_eq_single (p ^ r)]
      · rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
        simp
      · intro k _ hk
        rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk
      · intro h; exact absurd hmem' h
  have hrhs : ((1 + (Polynomial.X : D[X]) ^ (p ^ r)) ^ m).coeff (p ^ r) = (m : D) := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one, Polynomial.finsetSum_coeff]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_zero_right,
        Nat.cast_one, mul_one, Polynomial.coeff_one, Nat.cast_zero]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (pow_ne_zero r hp.out.ne_zero)
    · have h1mem : 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 1]
      · rw [pow_one, Nat.choose_one_right, mul_comm, ← Polynomial.C_eq_natCast,
          Polynomial.coeff_C_mul_X_pow]
        simp
      · intro k _ hk1
        rw [← pow_mul, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
        have hne : p ^ r ≠ p ^ r * k := by
          intro heq
          have hpos : 0 < p ^ r := pow_pos hp.out.pos r
          have : 1 = k := Nat.eq_of_mul_eq_mul_left hpos (by simpa using heq)
          exact hk1 this.symm
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      · intro h; exact absurd h1mem h
  rw [← hlhs, h2, hrhs]

/-- **Miyanishi's Theorem** (char `p`): if `D` is a domain over a field `K` of characteristic `p`
with a nontrivial exponential map `φ : D →ₐ[K] D[X]` whose ring of invariants is `K`, then
`D ≃ₐ[K] K[X]`. -/
private theorem miyanishi_field_invariants {K D : Type*} [Field K] [CommRing D] [IsDomain D]
    [Algebra K D] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    {φ : D →ₐ[K] D[X]} (hφ : IsExpMap K D φ) (hnt : IsNontrivialExpMap φ)
    (hinv : ∀ d : D, φ d = Polynomial.C d → d ∈ Set.range (algebraMap K D)) :
    Nonempty (Polynomial K ≃ₐ[K] D) := by
  classical
  have : CharP D p := charP_of_injective_algebraMap (algebraMap K D).injective p
  have hlc_mem : ∀ b : D, (φ b).coeff (φ b).natDegree ∈ Set.range (algebraMap K D) := by
    intro b
    apply hinv
    apply Polynomial.ext
    intro m
    cases m with
    | zero => rw [hφ.coeff_zero, Polynomial.coeff_C_zero]
    | succ m =>
      rw [hφ.coeff_comp, Polynomial.coeff_C_succ]
      have hgt : (φ b).natDegree < (φ b).natDegree + (m + 1) := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
  -- Step 2: if `n = (φ b).natDegree = p^r * m` (`¬ p ∣ m`), then `b' = (φ b).coeff (n - p^r)` has degree `p^r`
  have hdeg_pr : ∀ (b : D) (r m : ℕ), (φ b).natDegree = p ^ r * m → ¬ (p ∣ m) →
      (φ ((φ b).coeff ((φ b).natDegree - p ^ r))).natDegree = p ^ r := by
    intro b r m hn hnd
    have hm0 : m ≠ 0 := fun h ↦ hnd (h ▸ dvd_zero p)
    have hpr_le : p ^ r ≤ (φ b).natDegree := by
      rw [hn]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm0)
    set n := (φ b).natDegree
    set j := n - p ^ r
    have hadd : j + p ^ r = n := Nat.sub_add_cancel hpr_le
    have hcoeff_pr : (φ ((φ b).coeff j)).coeff (p ^ r) ≠ 0 := by
      rw [hφ.coeff_comp, hadd]
      have hch : (n.choose j : D) = (m : D) := by
        have hsym : n.choose j = n.choose (p ^ r) := by
          rw [← Nat.choose_symm hpr_le]
        rw [hsym, hn]
        exact choose_pow_prime_mul_eq r m
      rw [hch]
      have hm_ne : (m : D) ≠ 0 := fun h ↦ hnd ((CharP.cast_eq_zero_iff D p m).mp h)
      have hlc_ne : (φ b).coeff n ≠ 0 := by
        have hne : φ b ≠ 0 := by
          intro h0
          have hn0 : n = 0 := by simp [n, h0]
          rw [hn0] at hn
          have hpos : 0 < p ^ r * m := Nat.mul_pos (pow_pos hp.out.pos r) (Nat.pos_of_ne_zero hm0)
          omega
        exact Polynomial.leadingCoeff_ne_zero.mpr hne
      exact mul_ne_zero hm_ne hlc_ne
    have hle : (φ ((φ b).coeff j)).natDegree ≤ p ^ r := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun t ht ↦ ?_
      rw [hφ.coeff_comp]
      have hgt : n < j + t := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
    have hge : p ^ r ≤ (φ ((φ b).coeff j)).natDegree :=
      Polynomial.le_natDegree_of_ne_zero hcoeff_pr
    exact le_antisymm hle hge
  -- Step 3: pick `a : D` minimizing positive `d = (φ a).natDegree`
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ b : D, (φ b).natDegree = n := by
    obtain ⟨b, hb⟩ := hnt
    have hpos : 0 < (φ b).natDegree :=
      Nat.pos_of_ne_zero fun h0 ↦ hb ((expMap_eq_C_iff_natDegree_eq_zero hφ b).mpr h0)
    exact ⟨(φ b).natDegree, hpos, b, rfl⟩
  set d := Nat.find hex
  have hd_spec : 0 < d ∧ ∃ b : D, (φ b).natDegree = d := Nat.find_spec hex
  have hd_pos : 0 < d := hd_spec.1
  obtain ⟨a, ha_deg⟩ := hd_spec.2
  have hd_min : ∀ b : D, 0 < (φ b).natDegree → d ≤ (φ b).natDegree := by
    intro b hb
    exact Nat.find_min' hex ⟨hb, b, rfl⟩
  -- `d = p ^ r₀`
  obtain ⟨r₀, m₀, hd_eq, hnd₀⟩ := exists_pow_prime_mul_not_dvd hp.out d hd_pos
  have hd_pr : d = p ^ r₀ := by
    have hdeg' := hdeg_pr a r₀ m₀ (ha_deg.trans hd_eq) hnd₀
    have hle1 : d ≤ p ^ r₀ := by
      rw [← hdeg']
      exact hd_min _ (by rw [hdeg']; exact pow_pos hp.out.pos r₀)
    have hm₀_pos : 0 < m₀ := Nat.pos_of_ne_zero fun h ↦ hnd₀ (h ▸ dvd_zero p)
    have hle2 : p ^ r₀ ≤ d := by rw [hd_eq]; exact Nat.le_mul_of_pos_right _ hm₀_pos
    exact le_antisymm hle1 hle2
  -- For every `b : D`, `d ∣ (φ b).natDegree`
  have hd_dvd : ∀ b : D, d ∣ (φ b).natDegree := by
    intro b
    by_cases h0 : (φ b).natDegree = 0
    · rw [h0]; exact dvd_zero d
    · obtain ⟨r, m, hn_eq, hnd⟩ := exists_pow_prime_mul_not_dvd hp.out _ (Nat.pos_of_ne_zero h0)
      have hdeg' := hdeg_pr b r m hn_eq hnd
      have hle : p ^ r₀ ≤ p ^ r := by
        rw [← hd_pr, ← hdeg']
        exact hd_min _ (by rw [hdeg']; exact pow_pos hp.out.pos r)
      have hr : r₀ ≤ r := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle
      rw [hd_pr, hn_eq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow p hr) m
  -- Leading coeff of `φ a` is a nonzero scalar `ca ∈ K`
  obtain ⟨ca, hca⟩ := hlc_mem a
  have hca_ne : ca ≠ 0 := by
    intro h0
    have ha_ne : φ a ≠ 0 := by
      intro h; rw [h, Polynomial.natDegree_zero] at ha_deg; omega
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr ha_ne
    rw [Polynomial.leadingCoeff, ← hca, h0, map_zero] at hlc
    exact hlc rfl
  -- Check `aeval a : K[X] →ₐ[K] D` is bijective!
  have hdeg_aeval : ∀ P : Polynomial K, P ≠ 0 →
      (φ (Polynomial.aeval a P)).natDegree = P.natDegree * d := by
    intro P hP
    induction hN : P.natDegree using Nat.strongRecOn generalizing P with
    | ind N ih =>
      by_cases hN0 : N = 0
      · have hPeq : P = Polynomial.C (P.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero (hN.trans hN0)
        rw [hPeq, Polynomial.aeval_C, AlgHom.commutes]
        have hcalg : algebraMap K D[X] (P.coeff 0) = Polynomial.C (algebraMap K D (P.coeff 0)) := rfl
        rw [hcalg, Polynomial.natDegree_C, hN0, zero_mul]
      · set c := P.leadingCoeff
        have hc_ne : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
        set Q := P - Polynomial.C c * Polynomial.X ^ N
        have hP_split : P = Q + Polynomial.C c * Polynomial.X ^ N := by simp [Q]
        have htop_deg : (φ (algebraMap K D c * a ^ N)).natDegree = N * d := by
          rw [map_mul, map_pow, AlgHom.commutes]
          change (Polynomial.C (algebraMap K D c) * (φ a) ^ N).natDegree = N * d
          have hcD_ne : algebraMap K D c ≠ 0 :=
            fun h ↦ hc_ne ((algebraMap K D).injective (by simpa using h))
          have hC_ne : (Polynomial.C (algebraMap K D c) : D[X]) ≠ 0 :=
            Polynomial.C_ne_zero.mpr hcD_ne
          have ha_ne : φ a ≠ 0 := by
            intro h; rw [h, Polynomial.natDegree_zero] at ha_deg; omega
          rw [Polynomial.natDegree_mul hC_ne (pow_ne_zero N ha_ne), Polynomial.natDegree_C,
            zero_add, Polynomial.natDegree_pow, ha_deg]
        have hQ_lt : (φ (Polynomial.aeval a Q)).natDegree < N * d := by
          by_cases hQ0 : Q = 0
          · rw [hQ0, map_zero, map_zero, Polynomial.natDegree_zero]
            exact Nat.mul_pos (Nat.pos_of_ne_zero hN0) hd_pos
          · have hQN : Q.natDegree < N := by
              refine (Polynomial.natDegree_lt_iff_degree_lt hQ0).mpr ?_
              rw [Polynomial.degree_lt_iff_coeff_zero]
              intro m hm
              simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
              rcases eq_or_lt_of_le hm with rfl | hlt
              · simp [c, Polynomial.leadingCoeff, hN]
              · have hne : m ≠ N := ne_of_gt hlt
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, sub_zero]
                exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [ih Q.natDegree hQN Q hQ0 rfl]
            exact Nat.mul_lt_mul_of_pos_right hQN hd_pos
        rw [hP_split, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, map_add]
        have hdeg_lt : (φ (Polynomial.aeval a Q)).natDegree <
            (φ (algebraMap K D c * a ^ N)).natDegree := by rw [htop_deg]; exact hQ_lt
        rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hdeg_lt, htop_deg]
  have hinj : Function.Injective (Polynomial.aeval a : Polynomial K →ₐ[K] D) := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    by_contra hne
    by_cases h0 : P.natDegree = 0
    · have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      rw [hC, Polynomial.aeval_C] at hP
      have hc0 : P.coeff 0 = 0 := (algebraMap K D).injective (by simpa using hP)
      exact hne (by rw [hC, hc0, map_zero])
    · have hpos : 0 < (φ (Polynomial.aeval a P)).natDegree := by
        rw [hdeg_aeval P hne]
        exact Nat.mul_pos (Nat.pos_of_ne_zero h0) hd_pos
      rw [hP, map_zero, Polynomial.natDegree_zero] at hpos
      omega
  have hsurj : Function.Surjective (Polynomial.aeval a : Polynomial K →ₐ[K] D) := by
    intro b
    induction hn : (φ b).natDegree using Nat.strongRecOn generalizing b with
    | ind n ih =>
      by_cases hn0 : n = 0
      · obtain ⟨c, hc⟩ := hinv b ((expMap_eq_C_iff_natDegree_eq_zero hφ b).mpr (hn.trans hn0))
        exact ⟨Polynomial.C c, by simpa using hc⟩
      · obtain ⟨k, hk⟩ := hd_dvd b
        rw [hn] at hk
        obtain ⟨cb, hcb⟩ := hlc_mem b
        rw [hn] at hcb
        set q := cb / ca ^ k
        set b' := b - algebraMap K D q * a ^ k
        have hlt : (φ b').natDegree < n := by
          have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
          have hdeg_le : (φ b').natDegree ≤ n := by
            refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
            simp only [b', map_sub, map_mul, map_pow, Polynomial.coeff_sub]
            have h1 : (φ b).coeff m = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have h2 : (φ (algebraMap K D q) * (φ a) ^ k).coeff m = 0 := by
              refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
              have hle1 : (φ (algebraMap K D q) * (φ a) ^ k).natDegree ≤
                  (φ (algebraMap K D q)).natDegree + ((φ a) ^ k).natDegree :=
                Polynomial.natDegree_mul_le
              have hle2 : (φ (algebraMap K D q)).natDegree = 0 := by
                have : φ (algebraMap K D q) = Polynomial.C (algebraMap K D q) := by
                  rw [AlgHom.commutes]; rfl
                rw [this, Polynomial.natDegree_C]
              have hle3 : ((φ a) ^ k).natDegree ≤ k * d := by
                calc ((φ a) ^ k).natDegree ≤ k * (φ a).natDegree := Polynomial.natDegree_pow_le
                  _ = k * d := by rw [ha_deg]
              have : k * d = n := by rw [mul_comm]; exact hk.symm
              omega
            rw [h1, h2, sub_self]
          have hcoeff_n : (φ b').coeff n = 0 := by
            simp only [b', map_sub, map_mul, map_pow, Polynomial.coeff_sub]
            have hφq : φ (algebraMap K D q) = Polynomial.C (algebraMap K D q) := by
              rw [AlgHom.commutes]; rfl
            rw [hφq, Polynomial.coeff_C_mul]
            have hpow_coeff : ((φ a) ^ k).coeff n = (algebraMap K D ca) ^ k := by
              have hdeg_pow : ((φ a) ^ k).natDegree = n := by
                rw [Polynomial.natDegree_pow, ha_deg, mul_comm, ← hk]
              rw [← hdeg_pow, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow,
                Polynomial.leadingCoeff, ← hca]
            rw [hpow_coeff, ← hcb, ← map_pow, ← map_mul,
              div_mul_cancel₀ cb (pow_ne_zero k hca_ne), sub_self]
          rcases lt_or_eq_of_le hdeg_le with h | heq
          · exact h
          · exfalso
            have hne : φ b' ≠ 0 := by
              intro h0; rw [h0, Polynomial.natDegree_zero] at heq; omega
            have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne
            rw [Polynomial.leadingCoeff, heq] at hlc
            exact hlc hcoeff_n
        obtain ⟨P', hP'⟩ := ih (φ b').natDegree hlt b' rfl
        refine ⟨P' + Polynomial.C q * Polynomial.X ^ k, ?_⟩
        simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hP', b']
        ring
  exact ⟨AlgEquiv.ofBijective (Polynomial.aeval a) ⟨hinj, hsurj⟩⟩

/-- Localization of an exponential map `φ` on a domain `R` at `S = R^φ \ {0}` inside
`FractionRing R`, giving a subfield `K = Frac(R^φ)` and `D = S⁻¹ R ≃ₐ[K] K[X]`. -/
private theorem expMap_localize_miyanishi {k R : Type*} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    {φ : R →ₐ[k] R[X]} (hφ : IsExpMap k R φ) (hnt : IsNontrivialExpMap φ) :
    let F := FractionRing R
    let ι : R →+* F := algebraMap R F
    ∃ (K : Subfield F) (D : Subalgebra K F),
      (∀ x : F, x ∈ K ↔ ∃ a b : R, a ∈ expInvariants φ ∧ b ∈ expInvariants φ ∧ b ≠ 0 ∧
        x = ι a / ι b) ∧
      (∀ x : F, x ∈ D ↔ ∃ r s : R, s ∈ expInvariants φ ∧ s ≠ 0 ∧ x = ι r / ι s) ∧
      Nonempty (Polynomial K ≃ₐ[K] D) := by
  classical
  let F := FractionRing R
  let ι : R →+* F := algebraMap R F
  have hι_inj : Function.Injective ι := IsFractionRing.injective R F
  have hι_ne : ∀ {r : R}, r ≠ 0 → ι r ≠ 0 := fun hr h ↦ hr (hι_inj (by simpa using h))
  let K : Subfield F :=
    { carrier := { x : F | ∃ a b : R, a ∈ expInvariants φ ∧ b ∈ expInvariants φ ∧ b ≠ 0 ∧
        x = ι a / ι b }
      mul_mem' := fun {x y} ⟨a₁, b₁, ha₁, hb₁, hb₁0, hx⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, hy⟩ ↦
        ⟨a₁ * a₂, b₁ * b₂, (expInvariants φ).mul_mem ha₁ ha₂, (expInvariants φ).mul_mem hb₁ hb₂,
          mul_ne_zero hb₁0 hb₂0, by rw [hx, hy, map_mul, map_mul]; ring⟩
      one_mem' := ⟨1, 1, (expInvariants φ).one_mem, (expInvariants φ).one_mem, one_ne_zero,
        by simp⟩
      add_mem' := fun {x y} ⟨a₁, b₁, ha₁, hb₁, hb₁0, hx⟩ ⟨a₂, b₂, ha₂, hb₂, hb₂0, hy⟩ ↦
        ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂,
          (expInvariants φ).add_mem ((expInvariants φ).mul_mem ha₁ hb₂)
            ((expInvariants φ).mul_mem ha₂ hb₁),
          (expInvariants φ).mul_mem hb₁ hb₂, mul_ne_zero hb₁0 hb₂0, by
            rw [hx, hy, map_add, map_mul, map_mul, map_mul,
              div_add_div _ _ (hι_ne hb₁0) (hι_ne hb₂0)]
            ring⟩
      zero_mem' := ⟨0, 1, (expInvariants φ).zero_mem, (expInvariants φ).one_mem, one_ne_zero,
        by simp⟩
      neg_mem' := fun {x} ⟨a, b, ha, hb, hb0, hx⟩ ↦
        ⟨-a, b, (expInvariants φ).neg_mem ha, hb, hb0, by rw [hx, map_neg, neg_div]⟩
      inv_mem' := fun {x} ⟨a, b, ha, hb, hb0, hx⟩ ↦ by
        by_cases ha0 : a = 0
        · refine ⟨0, 1, (expInvariants φ).zero_mem, (expInvariants φ).one_mem, one_ne_zero, ?_⟩
          simp [hx, ha0]
        · exact ⟨b, a, hb, ha, ha0, by rw [hx, inv_div]⟩ }
  let D : Subalgebra K F :=
    { carrier := { x : F | ∃ r s : R, s ∈ expInvariants φ ∧ s ≠ 0 ∧ x = ι r / ι s }
      mul_mem' := fun {x y} ⟨r₁, s₁, hs₁, hs₁0, hx⟩ ⟨r₂, s₂, hs₂, hs₂0, hy⟩ ↦
        ⟨r₁ * r₂, s₁ * s₂, (expInvariants φ).mul_mem hs₁ hs₂, mul_ne_zero hs₁0 hs₂0,
          by rw [hx, hy, map_mul, map_mul]; ring⟩
      one_mem' := ⟨1, 1, (expInvariants φ).one_mem, one_ne_zero, by simp⟩
      add_mem' := fun {x y} ⟨r₁, s₁, hs₁, hs₁0, hx⟩ ⟨r₂, s₂, hs₂, hs₂0, hy⟩ ↦
        ⟨r₁ * s₂ + r₂ * s₁, s₁ * s₂, (expInvariants φ).mul_mem hs₁ hs₂, mul_ne_zero hs₁0 hs₂0,
          by rw [hx, hy, map_add, map_mul, map_mul, map_mul,
            div_add_div _ _ (hι_ne hs₁0) (hι_ne hs₂0)]; ring⟩
      zero_mem' := ⟨0, 1, (expInvariants φ).one_mem, one_ne_zero, by simp⟩
      algebraMap_mem' := fun ⟨x, a, b, _, hb, hb0, hx⟩ ↦ ⟨a, b, hb, hb0, hx⟩ }
  have hK_char : CharP K p := by
    have hk : Function.Injective (fun c : k ↦ (⟨ι (algebraMap k R c),
        ⟨algebraMap k R c, 1, (expInvariants φ).algebraMap_mem c, (expInvariants φ).one_mem,
          one_ne_zero, by simp⟩⟩ : K)) := by
      intro c₁ c₂ h
      have h1 : ι (algebraMap k R c₁) = ι (algebraMap k R c₂) := congrArg Subtype.val h
      exact (algebraMap k R).injective (hι_inj h1)
    let f : k →+* K :=
      { toFun := fun c ↦ ⟨ι (algebraMap k R c),
          ⟨algebraMap k R c, 1, (expInvariants φ).algebraMap_mem c, (expInvariants φ).one_mem,
            one_ne_zero, by simp⟩⟩
        map_one' := by apply Subtype.ext; simp
        map_mul' := fun a b ↦ by apply Subtype.ext; simp
        map_zero' := by apply Subtype.ext; simp
        map_add' := fun a b ↦ by apply Subtype.ext; simp }
    exact charP_of_injective_ringHom (f := f) hk p
  -- Map `R →+* D`
  let ιD : R →+* D :=
    { toFun := fun r ↦ ⟨ι r, ⟨r, 1, (expInvariants φ).one_mem, one_ne_zero, by simp⟩⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun a b ↦ by apply Subtype.ext; simp
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun a b ↦ by apply Subtype.ext; simp }
  -- Inverse in `D` of `s ∈ expInvariants φ \ {0}`
  let invD (s : R) (hs : s ∈ expInvariants φ) (hs0 : s ≠ 0) : D :=
    ⟨(ι s)⁻¹, ⟨1, s, hs, hs0, by simp [one_div]⟩⟩
  have hinvD_mul : ∀ (s : R) (hs : s ∈ expInvariants φ) (hs0 : s ≠ 0),
      invD s hs hs0 * ιD s = 1 := fun s hs hs0 ↦ by
    apply Subtype.ext
    change (ι s)⁻¹ * ι s = 1
    exact inv_mul_cancel₀ (hι_ne hs0)
  -- Well-defined extension `φD : D →ₐ[K] D[X]`
  have hφ_well : ∀ (r₁ s₁ r₂ s₂ : R) (hs₁ : s₁ ∈ expInvariants φ) (hs₁0 : s₁ ≠ 0)
      (hs₂ : s₂ ∈ expInvariants φ) (hs₂0 : s₂ ≠ 0),
      ι r₁ / ι s₁ = ι r₂ / ι s₂ →
      Polynomial.C (invD s₁ hs₁ hs₁0) * (φ r₁).map ιD =
        Polynomial.C (invD s₂ hs₂ hs₂0) * (φ r₂).map ιD := by
    intro r₁ s₁ r₂ s₂ hs₁ hs₁0 hs₂ hs₂0 heq
    have hmul : r₁ * s₂ = r₂ * s₁ := by
      apply hι_inj
      rw [map_mul, map_mul]
      exact (div_eq_div_iff (hι_ne hs₁0) (hι_ne hs₂0)).mp heq
    have hφmul : (φ r₁).map ιD * Polynomial.C (ιD s₂) =
        (φ r₂).map ιD * Polynomial.C (ιD s₁) := by
      have h1 := congrArg (fun x ↦ (φ x).map ιD) hmul
      have hs₁' : φ s₁ = Polynomial.C s₁ := hs₁
      have hs₂' : φ s₂ = Polynomial.C s₂ := hs₂
      simpa [map_mul, hs₁', hs₂'] using h1
    calc Polynomial.C (invD s₁ hs₁ hs₁0) * (φ r₁).map ιD
        = Polynomial.C (invD s₁ hs₁ hs₁0) * Polynomial.C (invD s₂ hs₂ hs₂0) *
            ((φ r₁).map ιD * Polynomial.C (ιD s₂)) := by
          rw [mul_assoc, ← mul_assoc (Polynomial.C (invD s₂ hs₂ hs₂0)),
            mul_comm (Polynomial.C (invD s₂ hs₂ hs₂0)), mul_assoc ((φ r₁).map ιD),
            ← map_mul, hinvD_mul s₂ hs₂ hs₂0, map_one, mul_one]
      _ = Polynomial.C (invD s₁ hs₁ hs₁0) * Polynomial.C (invD s₂ hs₂ hs₂0) *
            ((φ r₂).map ιD * Polynomial.C (ιD s₁)) := by rw [hφmul]
      _ = Polynomial.C (invD s₂ hs₂ hs₂0) * (φ r₂).map ιD := by
          rw [mul_comm (Polynomial.C (invD s₁ hs₁ hs₁0)), mul_assoc,
            ← mul_assoc (Polynomial.C (invD s₁ hs₁ hs₁0)),
            mul_comm (Polynomial.C (invD s₁ hs₁ hs₁0)), mul_assoc ((φ r₂).map ιD),
            ← map_mul, hinvD_mul s₁ hs₁ hs₁0, map_one, mul_one]
  let φD_fun : D → D[X] := fun d ↦
    let r := Classical.choose d.2
    let h1 := Classical.choose_spec d.2
    let s := Classical.choose h1
    let h2 := Classical.choose_spec h1
    Polynomial.C (invD s h2.1 h2.2.1) * (φ r).map ιD
  have hφD_eq : ∀ (r s : R) (hs : s ∈ expInvariants φ) (hs0 : s ≠ 0) (d : D),
      d.1 = ι r / ι s → φD_fun d = Polynomial.C (invD s hs hs0) * (φ r).map ιD := by
    intro r s hs hs0 d hd
    dsimp only [φD_fun]
    set r' := Classical.choose d.2
    set h1 := Classical.choose_spec d.2
    set s' := Classical.choose h1
    set h2 := Classical.choose_spec h1
    exact hφ_well r' s' r s h2.1 h2.2.1 hs hs0 (h2.2.2.symm.trans hd)
  let φD : D →ₐ[K] D[X] :=
    { toFun := φD_fun
      map_one' := by
        rw [hφD_eq 1 1 (expInvariants φ).one_mem one_ne_zero 1 (by simp)]
        have hinv1 : invD 1 (expInvariants φ).one_mem one_ne_zero = 1 := by
          apply Subtype.ext; simp [invD]
        rw [hinv1, map_one, map_one, Polynomial.map_one, mul_one]
      map_mul' := fun d₁ d₂ ↦ by
        obtain ⟨r₁, s₁, hs₁, hs₁0, hd₁⟩ := d₁.2
        obtain ⟨r₂, s₂, hs₂, hs₂0, hd₂⟩ := d₂.2
        rw [hφD_eq r₁ s₁ hs₁ hs₁0 d₁ hd₁, hφD_eq r₂ s₂ hs₂ hs₂0 d₂ hd₂,
          hφD_eq (r₁ * r₂) (s₁ * s₂) ((expInvariants φ).mul_mem hs₁ hs₂)
            (mul_ne_zero hs₁0 hs₂0) (d₁ * d₂)
            (by change d₁.1 * d₂.1 = _; rw [hd₁, hd₂, map_mul, map_mul]; ring)]
        have hinv_mul : invD (s₁ * s₂) ((expInvariants φ).mul_mem hs₁ hs₂)
            (mul_ne_zero hs₁0 hs₂0) = invD s₁ hs₁ hs₁0 * invD s₂ hs₂ hs₂0 := by
          apply Subtype.ext
          change (ι (s₁ * s₂))⁻¹ = (ι s₁)⁻¹ * (ι s₂)⁻¹
          rw [map_mul, mul_inv]
        rw [hinv_mul, map_mul, map_mul, Polynomial.map_mul]
        ring
      map_zero' := by
        rw [hφD_eq 0 1 (expInvariants φ).one_mem one_ne_zero 0 (by simp)]
        simp
      map_add' := fun d₁ d₂ ↦ by
        obtain ⟨r₁, s₁, hs₁, hs₁0, hd₁⟩ := d₁.2
        obtain ⟨r₂, s₂, hs₂, hs₂0, hd₂⟩ := d₂.2
        rw [hφD_eq r₁ s₁ hs₁ hs₁0 d₁ hd₁, hφD_eq r₂ s₂ hs₂ hs₂0 d₂ hd₂,
          hφD_eq (r₁ * s₂ + r₂ * s₁) (s₁ * s₂) ((expInvariants φ).mul_mem hs₁ hs₂)
            (mul_ne_zero hs₁0 hs₂0) (d₁ + d₂)
            (by change d₁.1 + d₂.1 = _; rw [hd₁, hd₂, map_add, map_mul, map_mul, map_mul,
              div_add_div _ _ (hι_ne hs₁0) (hι_ne hs₂0)]; ring)]
        have hs₁' : φ s₁ = Polynomial.C s₁ := hs₁
        have hs₂' : φ s₂ = Polynomial.C s₂ := hs₂
        have hinv_mul : invD (s₁ * s₂) ((expInvariants φ).mul_mem hs₁ hs₂)
            (mul_ne_zero hs₁0 hs₂0) = invD s₁ hs₁ hs₁0 * invD s₂ hs₂ hs₂0 := by
          apply Subtype.ext; change (ι (s₁ * s₂))⁻¹ = (ι s₁)⁻¹ * (ι s₂)⁻¹; rw [map_mul, mul_inv]
        rw [hinv_mul, map_mul, map_add, map_mul, map_mul, hs₁', hs₂', Polynomial.map_add,
          Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C]
        calc Polynomial.C (invD s₁ hs₁ hs₁0) * Polynomial.C (invD s₂ hs₂ hs₂0) *
              ((φ r₁).map ιD * Polynomial.C (ιD s₂) + (φ r₂).map ιD * Polynomial.C (ιD s₁))
            = Polynomial.C (invD s₁ hs₁ hs₁0) * (φ r₁).map ιD *
                (Polynomial.C (invD s₂ hs₂ hs₂0 * ιD s₂)) +
              Polynomial.C (invD s₂ hs₂ hs₂0) * (φ r₂).map ιD *
                (Polynomial.C (invD s₁ hs₁ hs₁0 * ιD s₁)) := by
              rw [map_mul, map_mul]; ring
          _ = Polynomial.C (invD s₁ hs₁ hs₁0) * (φ r₁).map ιD +
              Polynomial.C (invD s₂ hs₂ hs₂0) * (φ r₂).map ιD := by
              rw [hinvD_mul s₂ hs₂ hs₂0, hinvD_mul s₁ hs₁ hs₁0, map_one, mul_one, mul_one]
      commutes' := fun ⟨x, a, b, ha, hb, hb0, hx⟩ ↦ by
        have hxD : x ∈ D := ⟨a, b, hb, hb0, hx⟩
        change φD_fun ⟨x, hxD⟩ = Polynomial.C ⟨x, hxD⟩
        rw [hφD_eq a b hb hb0 ⟨x, hxD⟩ hx]
        have ha' : φ a = Polynomial.C a := ha
        rw [ha', Polynomial.map_C, ← map_mul]
        congr 1
        apply Subtype.ext
        change (ι b)⁻¹ * ι a = x
        rw [hx, div_eq_inv_mul] }
  have hφD_coeff : ∀ (r s : R) (hs : s ∈ expInvariants φ) (hs0 : s ≠ 0) (d : D) (j : ℕ),
      d.1 = ι r / ι s → ((φD d).coeff j).1 = ι ((φ r).coeff j) / ι s := by
    intro r s hs hs0 d j hd
    change ((φD_fun d).coeff j).1 = _
    rw [hφD_eq r s hs hs0 d hd, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    change (ι s)⁻¹ * ι ((φ r).coeff j) = ι ((φ r).coeff j) / ι s
    rw [div_eq_inv_mul]
  have hφD_exp : IsExpMap K D φD := by
    refine ⟨fun d ↦ ?_, fun d j m ↦ ?_⟩
    · obtain ⟨r, s, hs, hs0, hd⟩ := d.2
      apply Subtype.ext
      rw [hφD_coeff r s hs hs0 d 0 hd, hφ.coeff_zero, hd]
    · obtain ⟨r, s, hs, hs0, hd⟩ := d.2
      have hdj : ((φD d).coeff j).1 = ι ((φ r).coeff j) / ι s := hφD_coeff r s hs hs0 d j hd
      apply Subtype.ext
      rw [hφD_coeff ((φ r).coeff j) s hs hs0 ((φD d).coeff j) m hdj,
        hφ.coeff_comp, map_mul, map_natCast, Subalgebra.coe_mul,
        hφD_coeff r s hs hs0 d (j + m) hd]
      have hnat : (((j + m).choose j : D) : F) = (((j + m).choose j : ℕ) : F) := by simp
      rw [hnat, mul_div_assoc]
  have hφD_nt : IsNontrivialExpMap φD := by
    obtain ⟨r, hr⟩ := hnt
    refine ⟨ιD r, fun h ↦ hr ?_⟩
    apply Polynomial.ext
    intro j
    have hj := congrArg (fun P : D[X] ↦ (P.coeff j).1) h
    rw [hφD_coeff r 1 (expInvariants φ).one_mem one_ne_zero (ιD r) j (by simp [ιD]),
      map_one, div_one] at hj
    cases j with
    | zero =>
      rw [hφ.coeff_zero, Polynomial.coeff_C_zero]
    | succ j =>
      rw [Polynomial.coeff_C_succ] at hj ⊢
      exact hι_inj (by simpa using hj)
  have hφD_inv : ∀ d : D, φD d = Polynomial.C d → d ∈ Set.range (algebraMap K D) := by
    intro d hd
    obtain ⟨r, s, hs, hs0, hdr⟩ := d.2
    have hr_inv : r ∈ expInvariants φ := by
      change φ r = Polynomial.C r
      apply Polynomial.ext
      intro j
      cases j with
      | zero => rw [hφ.coeff_zero, Polynomial.coeff_C_zero]
      | succ j =>
        have hj := congrArg (fun P : D[X] ↦ (P.coeff (j + 1)).1) hd
        rw [hφD_coeff r s hs hs0 d (j + 1) hdr, Polynomial.coeff_C_succ] at hj
        have h0 : ι ((φ r).coeff (j + 1)) = 0 := by
          have : ι ((φ r).coeff (j + 1)) / ι s = 0 := by simpa using hj
          exact (div_eq_zero_iff.mp this).resolve_right (hι_ne hs0)
        rw [Polynomial.coeff_C_succ]
        exact hι_inj (by simpa using h0)
    refine ⟨⟨d.1, ⟨r, s, hr_inv, hs, hs0, hdr⟩⟩, ?_⟩
    apply Subtype.ext; rfl
  have hD_dom : IsDomain D := Subalgebra.isDomain D
  exact ⟨K, D, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl,
    miyanishi_field_invariants hφD_exp hφD_nt hφD_inv⟩

/-- Unified polynomial dimension-counting lemma: if the `M³` monomials `u₁^i u₂^j u₃^l`
(`0 ≤ i, j, l < M`) lie in a `k`-subspace spanned by `O(M²)` vectors, then `u₁, u₂, u₃` are
algebraically dependent over `k`. -/
private theorem not_algIndep_three_of_subspace_bound {k E : Type*} [Field k] [CommRing E]
    [Algebra k E] (u₁ u₂ u₃ : E) (C₁ C₂ : ℕ)
    (hspan : ∀ M : ℕ, ∃ (n : ℕ) (v : Fin n → E), n ≤ C₁ * M ^ 2 + C₂ ∧
      ∀ i j l : Fin M, u₁ ^ i.1 * u₂ ^ j.1 * u₃ ^ l.1 ∈ Submodule.span k (Set.range v)) :
    ∃ P : MvPolynomial (Fin 3) k, P ≠ 0 ∧ MvPolynomial.aeval ![u₁, u₂, u₃] P = 0 := by
  classical
  set M := C₁ + C₂ + 2
  have hM2 : 2 ≤ M := by omega
  obtain ⟨n, v, hn, hv⟩ := hspan M
  have hlt : n < M ^ 3 := by
    have hMsq : 4 ≤ M ^ 2 := by nlinarith
    have h1 : C₁ * M ^ 2 + C₂ < (C₁ + C₂ + 2) * M ^ 2 := by nlinarith
    calc n ≤ C₁ * M ^ 2 + C₂ := hn
      _ < M * M ^ 2 := h1
      _ = M ^ 3 := by ring
  let W := Submodule.span k (Set.range v)
  have : Module.Finite k W := Module.Finite.span_of_finite k (Set.finite_range v)
  have hfinrank : Module.finrank k W ≤ n := by
    have h1 := finrank_span_le_card (R := k) (Set.range v)
    have h2 : (Set.range v).toFinset.card ≤ Fintype.card (Fin n) := by
      rw [Set.toFinset_card]
      exact Fintype.card_range_le v
    simpa using h1.trans h2
  let idx := Fin M × Fin M × Fin M
  let w : idx → W := fun t ↦ ⟨u₁ ^ t.1.1 * u₂ ^ t.2.1.1 * u₃ ^ t.2.2.1, hv t.1 t.2.1 t.2.2⟩
  have hnot_li : ¬ LinearIndependent k w := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    have hidx : Fintype.card idx = M ^ 3 := by
      simp [idx, Fintype.card_prod, pow_three]
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨c, hsum, t₀, ht₀⟩ := hnot_li
  let expOf : idx → (Fin 3 →₀ ℕ) := fun t ↦
    Finsupp.equivFunOnFinite.symm ![t.1.1, t.2.1.1, t.2.2.1]
  have hexp_inj : Function.Injective expOf := by
    intro t₁ t₂ h
    have hfun : ![t₁.1.1, t₁.2.1.1, t₁.2.2.1] = ![t₂.1.1, t₂.2.1.1, t₂.2.2.1] :=
      Finsupp.equivFunOnFinite.symm.injective h
    have h0 := congrFun hfun 0
    have h1 := congrFun hfun 1
    have h2 := congrFun hfun 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
    exact Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Fin.ext h2))
  let P : MvPolynomial (Fin 3) k := ∑ t : idx, MvPolynomial.monomial (expOf t) (c t)
  refine ⟨P, ?_, ?_⟩
  · intro hP0
    have hcoeff := congrArg (fun Q : MvPolynomial (Fin 3) k ↦ Q.coeff (expOf t₀)) hP0
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    rw [Finset.sum_eq_single t₀] at hcoeff
    · simp only [↓reduceIte] at hcoeff
      exact ht₀ hcoeff
    · intro t _ htt₀
      exact ite_eq_right_iff.mpr fun h ↦ absurd (hexp_inj h) htt₀
    · intro h; exact absurd (Finset.mem_univ t₀) h
  · simp only [P, map_sum, MvPolynomial.aeval_monomial]
    have hterm : ∀ t : idx,
        algebraMap k E (c t) * (expOf t).prod (fun i e ↦ ![u₁, u₂, u₃] i ^ e) =
          c t • (w t).1 := by
      intro t
      rw [Algebra.smul_def]
      congr 1
      have hprod : (expOf t).prod (fun i e ↦ ![u₁, u₂, u₃] i ^ e) =
          ∏ i : Fin 3, ![u₁, u₂, u₃] i ^ (expOf t i) :=
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)
      rw [hprod, Fin.prod_univ_three]
      simp [expOf, w, mul_assoc]
    simp_rw [hterm]
    have hval := congrArg Subtype.val hsum
    simpa using hval

end ExponentialMaps

/-! ### Section 5: Homogenization 1 (`deg₁` on `AsanumaSubalg`) and Homogenization 2 (`deg₂` from `B` to `C`) -/

section Homogenizations

/-! #### Part 5a: `deg₁`-homogenization (by Laurent `T`-degree) on `AsanumaSubalg K G` -/

/-- The degree-`n` Laurent homogeneous component of `b ∈ AsanumaSubalg K G`. -/
private noncomputable def homogPart1 {K : Type*} [CommRing K] {G : Poly2 K}
    (n : ℤ) (b : AsanumaSubalg K G) : AsanumaSubalg K G :=
  ⟨LaurentPolynomial.C (b.1.coeff n) * LaurentPolynomial.T n, by
    rw [mem_asanuma_iff]
    intro m
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact (mem_asanuma_iff K G b.1).mp b.2 n
    · exact dvd_zero _⟩

private theorem homogPart1_coeff {K : Type*} [CommRing K] {G : Poly2 K}
    (n m : ℤ) (b : AsanumaSubalg K G) :
    (homogPart1 n b).1.coeff m = if n = m then b.1.coeff n else 0 := by
  change (LaurentPolynomial.C (b.1.coeff n) * LaurentPolynomial.T n).coeff m = _
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private theorem homogPart1_zero {K : Type*} [CommRing K] {G : Poly2 K} (n : ℤ) :
    homogPart1 n (0 : AsanumaSubalg K G) = 0 := by
  apply Subtype.ext; apply LaurentPolynomial.ext; intro m
  simp [homogPart1_coeff]

private theorem homogPart1_add {K : Type*} [CommRing K] {G : Poly2 K}
    (n : ℤ) (a b : AsanumaSubalg K G) :
    homogPart1 n (a + b) = homogPart1 n a + homogPart1 n b := by
  apply Subtype.ext; apply LaurentPolynomial.ext; intro m
  simp only [Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, homogPart1_coeff]
  split_ifs <;> simp

private theorem homogPart1_of_notMem {K : Type*} [CommRing K] {G : Poly2 K}
    (n : ℤ) (b : AsanumaSubalg K G) (hn : n ∉ b.1.coeff.support) :
    homogPart1 n b = 0 := by
  apply Subtype.ext; apply LaurentPolynomial.ext; intro m
  rw [homogPart1_coeff]
  have h0 : b.1.coeff n = 0 := Finsupp.notMem_support_iff.mp hn
  simp [h0]

private theorem sum_homogPart1 {K : Type*} [CommRing K] {G : Poly2 K}
    (b : AsanumaSubalg K G) :
    ∑ n ∈ b.1.coeff.support, homogPart1 n b = b := by
  apply Subtype.ext
  change (AsanumaSubalg K G).val (∑ n ∈ b.1.coeff.support, homogPart1 n b) = b.1
  rw [map_sum]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single b.1]
  simp only [Finsupp.sum, LaurentPolynomial.single_eq_C_mul_T, Subalgebra.coe_val, homogPart1]

private theorem homogPart1_homog_mul {K : Type*} [CommRing K] {G : Poly2 K}
    {d₁ d₂ : ℤ} {a b : AsanumaSubalg K G}
    (ha : ∀ m, m ≠ d₁ → a.1.coeff m = 0) (hb : ∀ m, m ≠ d₂ → b.1.coeff m = 0) :
    ∀ m, m ≠ d₁ + d₂ → (a * b).1.coeff m = 0 := by
  intro m hm
  change (a.1 * b.1).coeff m = 0
  rw [coeff_mul_ambL]
  refine Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂ _ ↦ ?_
  split_ifs with hadd
  · by_cases h1 : m₁ = d₁
    · have h2 : m₂ ≠ d₂ := by omega
      rw [hb m₂ h2, mul_zero]
    · rw [ha m₁ h1, zero_mul]
  · rfl

/-- Predicate: every nonzero Laurent coefficient of `b` has `T`-exponent `≥ L` (in `ℚ`). -/
private def HasLowBound1 {K : Type*} [CommRing K] {G : Poly2 K}
    (b : AsanumaSubalg K G) (L : ℚ) : Prop :=
  ∀ n : ℤ, b.1.coeff n ≠ 0 → L ≤ (n : ℚ)

private theorem hasLowBound1_zero {K : Type*} [CommRing K] {G : Poly2 K} (L : ℚ) :
    HasLowBound1 (0 : AsanumaSubalg K G) L := by
  intro n hn; exact absurd (by simp) hn

private theorem hasLowBound1_add {K : Type*} [CommRing K] {G : Poly2 K}
    {a b : AsanumaSubalg K G} {L : ℚ} (ha : HasLowBound1 a L) (hb : HasLowBound1 b L) :
    HasLowBound1 (a + b) L := by
  intro n hn
  change (a.1 + b.1).coeff n ≠ 0 at hn
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hn
  by_cases ha0 : a.1.coeff n = 0
  · rw [ha0, zero_add] at hn; exact hb n hn
  · exact ha n ha0

private theorem hasLowBound1_mul {K : Type*} [CommRing K] {G : Poly2 K}
    {a b : AsanumaSubalg K G} {L₁ L₂ : ℚ} (ha : HasLowBound1 a L₁) (hb : HasLowBound1 b L₂) :
    HasLowBound1 (a * b) (L₁ + L₂) := by
  intro n hn
  change (a.1 * b.1).coeff n ≠ 0 at hn
  rw [coeff_mul_ambL] at hn
  obtain ⟨m₁, hm₁, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨m₂, hm₂, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
  split_ifs at hne2 with hadd
  · have h1 := ha m₁ (Finsupp.mem_support_iff.mp hm₁)
    have h2 := hb m₂ (Finsupp.mem_support_iff.mp hm₂)
    rw [← hadd, Int.cast_add]
    linarith
  · exact absurd rfl hne2

private theorem hasLowBound1_sum {K α : Type*} [CommRing K] {G : Poly2 K}
    (s : Finset α) (f : α → AsanumaSubalg K G) (L : ℚ)
    (hf : ∀ i ∈ s, HasLowBound1 (f i) L) : HasLowBound1 (∑ i ∈ s, f i) L := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasLowBound1_zero L
  | @insert x t hx ih =>
    rw [Finset.sum_insert hx]
    exact hasLowBound1_add (hf x (Finset.mem_insert_self x t))
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

/-- **Homogenization 1** on `AsanumaSubalg k G`: from any nontrivial exponential map `φ`,
construct a nontrivial `deg₁`-homogeneous exponential map `ψ` whose invariants contain the
lowest-`T`-degree part of every nonzero `a ∈ expInvariants φ`, and such that every `a ∈ expInvariants ψ`
has all its `homogPart1 d a` in `expInvariants ψ`. -/
private theorem homog1_expMap {k : Type*} [Field k] {G : Poly2 k} (_hG : G ≠ 0)
    {φ : AsanumaSubalg k G →ₐ[k] (AsanumaSubalg k G)[X]}
    (hφ : IsExpMap k (AsanumaSubalg k G) φ) (hnt : IsNontrivialExpMap φ) :
    ∃ ψ : AsanumaSubalg k G →ₐ[k] (AsanumaSubalg k G)[X],
      IsExpMap k (AsanumaSubalg k G) ψ ∧
      IsNontrivialExpMap ψ ∧
      (∀ a : AsanumaSubalg k G, a ∈ expInvariants φ → ∀ (ha : a ≠ 0),
        homogPart1 (a.1.coeff.support.min' (by
          rw [Finsupp.support_nonempty_iff]
          exact fun h0 ↦ ha (Subtype.ext (LaurentPolynomial.ext fun m ↦ by
            simpa using congrFun (congrArg DFunLike.coe h0) m)))) a ∈ expInvariants ψ) ∧
      (∀ a : AsanumaSubalg k G, a ∈ expInvariants ψ → ∀ d : ℤ,
        homogPart1 d a ∈ expInvariants ψ) := by
  classical
  let R := AsanumaSubalg k G
  let rx : R := ⟨lx k, Algebra.subset_adjoin (by simp)⟩
  let ry : R := ⟨ly k G, Algebra.subset_adjoin (by simp)⟩
  let rz : R := ⟨lz k, Algebra.subset_adjoin (by simp)⟩
  let rt : R := ⟨lt k, Algebra.subset_adjoin (by simp)⟩
  -- Collect slopes `(n - d) / j` over the 4 generators `(g, d)` and `j ≥ 1`, `n ∈ ((φ g).coeff j).1.coeff.support`
  let genList : List (R × ℤ) := [(rx, 1), (ry, -2), (rz, 0), (rt, 0)]
  let slopesOf (g : R) (d : ℤ) : Finset ℚ :=
    ((φ g).support.filter (fun j ↦ 0 < j)).biUnion fun j ↦
      (((φ g).coeff j).1.coeff.support).image fun (n : ℤ) ↦ ((n : ℚ) - (d : ℚ)) / (j : ℚ)
  let S_slopes : Finset ℚ :=
    slopesOf rx 1 ∪ slopesOf ry (-2) ∪ slopesOf rz 0 ∪ slopesOf rt 0
  have hS_ne : S_slopes.Nonempty := by
    -- At least one generator has `φ g ≠ C g`
    have hgen_nt : φ rx ≠ Polynomial.C rx ∨ φ ry ≠ Polynomial.C ry ∨
        φ rz ≠ Polynomial.C rz ∨ φ rt ≠ Polynomial.C rt := by
      by_contra hall
      push Not at hall
      rcases hall with ⟨hx, hy, hz, ht⟩
      have heq : φ = Polynomial.CAlgHom (R := k) (A := R) :=
        asanuma_hom_ext hx hy hz ht
      obtain ⟨r, hr⟩ := hnt
      exact hr (AlgHom.congr_fun heq r)
    have hne_of : ∀ (g : R) (d : ℤ), φ g ≠ Polynomial.C g → (slopesOf g d).Nonempty := by
      intro g d hg
      have hexj : ∃ j : ℕ, 0 < j ∧ (φ g).coeff j ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hg
        apply Polynomial.ext
        intro j
        cases j with
        | zero => rw [hφ.coeff_zero, Polynomial.coeff_C_zero]
        | succ j =>
          rw [Polynomial.coeff_C_succ]
          exact hall (j + 1) (Nat.succ_pos j)
      obtain ⟨j, hjpos, hgj⟩ := hexj
      have hsup_ne : (((φ g).coeff j).1.coeff.support).Nonempty := by
        rw [Finsupp.support_nonempty_iff]
        intro h0
        apply hgj
        apply Subtype.ext; apply LaurentPolynomial.ext; intro m
        simpa using congrFun (congrArg DFunLike.coe h0) m
      obtain ⟨n, hn⟩ := hsup_ne
      refine ⟨((n : ℚ) - (d : ℚ)) / (j : ℚ), ?_⟩
      simp only [slopesOf, Finset.mem_biUnion, Finset.mem_filter, Polynomial.mem_support_iff,
        Finset.mem_image]
      exact ⟨j, ⟨hgj, hjpos⟩, n, hn, rfl⟩
    rcases hgen_nt with h | h | h | h
    · exact ((hne_of rx 1 h).mono (by intro x hx; simp [S_slopes, hx]))
    · exact ((hne_of ry (-2) h).mono (by intro x hx; simp [S_slopes, hx]))
    · exact ((hne_of rz 0 h).mono (by intro x hx; simp [S_slopes, hx]))
    · exact ((hne_of rt 0 h).mono (by intro x hx; simp [S_slopes, hx]))
  let μ : ℚ := S_slopes.min' hS_ne
  have hμ_mem : μ ∈ S_slopes := Finset.min'_mem S_slopes hS_ne
  -- Helper: bound for a generator `(g, d)` whose slopes are in `S_slopes` and `HasLowBound1 g d`
  have hgen_bound : ∀ (g : R) (d : ℤ), slopesOf g d ⊆ S_slopes → HasLowBound1 g (d : ℚ) →
      ∀ j : ℕ, HasLowBound1 ((φ g).coeff j) ((d : ℚ) + μ * (j : ℚ)) := by
    intro g d hsub hg0 j n hn
    cases j with
    | zero =>
      rw [hφ.coeff_zero] at hn
      simpa using hg0 n hn
    | succ j =>
      have hjpos : (0 : ℚ) < ((j + 1 : ℕ) : ℚ) := by positivity
      have hgj : (φ g).coeff (j + 1) ≠ 0 := by
        intro h0; rw [h0] at hn; exact hn (by simp)
      have hmem : ((n : ℚ) - (d : ℚ)) / ((j + 1 : ℕ) : ℚ) ∈ slopesOf g d := by
        simp only [slopesOf, Finset.mem_biUnion, Finset.mem_filter, Polynomial.mem_support_iff,
          Finset.mem_image]
        exact ⟨j + 1, ⟨hgj, Nat.succ_pos j⟩, n, Finsupp.mem_support_iff.mpr hn, rfl⟩
      have hle : μ ≤ ((n : ℚ) - (d : ℚ)) / ((j + 1 : ℕ) : ℚ) :=
        Finset.min'_le S_slopes _ (hsub hmem)
      have hmul := (le_div_iff₀ hjpos).mp hle
      linarith
  have hbx_bnd : ∀ j : ℕ, HasLowBound1 ((φ rx).coeff j) ((1 : ℤ) + μ * (j : ℚ)) :=
    hgen_bound rx 1 (by intro x hx; simp [S_slopes, hx]) (fun n hn ↦ by
      simp only [rx, lx, LaurentPolynomial.T_apply] at hn
      split_ifs at hn with h
      · subst h; norm_num
      · exact absurd rfl hn)
  have hby_bnd : ∀ j : ℕ, HasLowBound1 ((φ ry).coeff j) ((-2 : ℤ) + μ * (j : ℚ)) :=
    hgen_bound ry (-2) (by intro x hx; simp [S_slopes, hx]) (fun n hn ↦ by
      change (ly k G).coeff n ≠ 0 at hn
      rw [ly, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply] at hn
      split_ifs at hn with h
      · subst h; norm_num
      · exact absurd rfl hn)
  have hbz_bnd : ∀ j : ℕ, HasLowBound1 ((φ rz).coeff j) ((0 : ℤ) + μ * (j : ℚ)) :=
    hgen_bound rz 0 (by intro x hx; simp [S_slopes, hx]) (fun n hn ↦ by
      simp only [rz, lz, LaurentPolynomial.C_apply] at hn
      split_ifs at hn with h
      · subst h; norm_num
      · exact absurd rfl hn)
  have hbt_bnd : ∀ j : ℕ, HasLowBound1 ((φ rt).coeff j) ((0 : ℤ) + μ * (j : ℚ)) :=
    hgen_bound rt 0 (by intro x hx; simp [S_slopes, hx]) (fun n hn ↦ by
      simp only [rt, lt, LaurentPolynomial.C_apply] at hn
      split_ifs at hn with h
      · subst h; norm_num
      · exact absurd rfl hn)
  -- Product stability of the `d + μ * j` bound
  have hmul_bnd : ∀ {u v : R} {d₁ d₂ : ℤ},
      (∀ j, HasLowBound1 ((φ u).coeff j) ((d₁ : ℚ) + μ * (j : ℚ))) →
      (∀ j, HasLowBound1 ((φ v).coeff j) ((d₂ : ℚ) + μ * (j : ℚ))) →
      ∀ j, HasLowBound1 ((φ (u * v)).coeff j) (((d₁ + d₂ : ℤ) : ℚ) + μ * (j : ℚ)) := by
    intro u v d₁ d₂ hu hv j
    rw [map_mul, Polynomial.coeff_mul]
    refine hasLowBound1_sum _ _ _ fun p hp ↦ ?_
    have hadd : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
    have h1 := hasLowBound1_mul (hu p.1) (hv p.2)
    have heq : ((d₁ : ℚ) + μ * (p.1 : ℚ)) + ((d₂ : ℚ) + μ * (p.2 : ℚ)) =
        ((d₁ + d₂ : ℤ) : ℚ) + μ * (j : ℚ) := by
      rw [← hadd, Int.cast_add, Nat.cast_add]; ring
    rwa [heq] at h1
  have hpow_bnd : ∀ {u : R} {d : ℤ},
      (∀ j, HasLowBound1 ((φ u).coeff j) ((d : ℚ) + μ * (j : ℚ))) →
      ∀ (m j : ℕ), HasLowBound1 ((φ (u ^ m)).coeff j) (((m * d : ℤ) : ℚ) + μ * (j : ℚ)) := by
    intro u d hu m
    induction m with
    | zero =>
      intro j
      rw [pow_zero, map_one]
      cases j with
      | zero =>
        rw [Polynomial.coeff_one_zero]
        intro n hn
        change (LaurentPolynomial.C (1 : Poly2 k)).coeff n ≠ 0 at hn
        rw [LaurentPolynomial.C_apply] at hn
        split_ifs at hn with h
        · subst h; simp
        · exact absurd rfl hn
      | succ j =>
        rw [Polynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero j)]
        exact hasLowBound1_zero _
    | succ m ih =>
      intro j
      rw [pow_succ]
      have h := hmul_bnd ih hu j
      have heq : (((m : ℤ) * d + d : ℤ) : ℚ) = ((((m + 1 : ℕ) : ℤ) * d : ℤ) : ℚ) := by
        push_cast; ring
      rwa [heq] at h
  -- `C q` has bound `0 + μ * j` for every `q : Poly2 k`
  have hC_bnd : ∀ (q : Poly2 k) (j : ℕ),
      HasLowBound1 ((φ ⟨LaurentPolynomial.C q, mem_asanuma_C k G q⟩).coeff j)
        ((0 : ℤ) + μ * (j : ℚ)) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      intro j
      have hcalg : (⟨LaurentPolynomial.C (MvPolynomial.C c),
          mem_asanuma_C k G (MvPolynomial.C c)⟩ : R) = algebraMap k R c := by
        apply Subtype.ext; rfl
      rw [hcalg, AlgHom.commutes]
      cases j with
      | zero =>
        have h0 : (algebraMap k R[X] c).coeff 0 = algebraMap k R c := Polynomial.coeff_C_zero
        rw [h0]
        intro n hn
        change (LaurentPolynomial.C (MvPolynomial.C c)).coeff n ≠ 0 at hn
        rw [LaurentPolynomial.C_apply] at hn
        split_ifs at hn with h
        · subst h; simp
        · exact absurd rfl hn
      | succ j =>
        have h0 : (algebraMap k R[X] c).coeff (j + 1) = 0 := Polynomial.coeff_C_succ
        rw [h0]
        exact hasLowBound1_zero _
    | add p q hp hq =>
      intro j
      have hadd : (⟨LaurentPolynomial.C (p + q), mem_asanuma_C k G (p + q)⟩ : R) =
          ⟨LaurentPolynomial.C p, mem_asanuma_C k G p⟩ +
          ⟨LaurentPolynomial.C q, mem_asanuma_C k G q⟩ := by
        apply Subtype.ext; simp [map_add]
      rw [hadd, map_add, Polynomial.coeff_add]
      exact hasLowBound1_add (hp j) (hq j)
    | mul_X p i hp =>
      intro j
      have hmul : (⟨LaurentPolynomial.C (p * MvPolynomial.X i),
          mem_asanuma_C k G (p * MvPolynomial.X i)⟩ : R) =
          ⟨LaurentPolynomial.C p, mem_asanuma_C k G p⟩ *
          (if i = 0 then rz else rt) := by
        apply Subtype.ext
        fin_cases i <;> simp [rz, rt, lz, lt, map_mul]
      rw [hmul]
      fin_cases i
      · simpa using hmul_bnd hp hbz_bnd j
      · simpa using hmul_bnd hp hbt_bnd j
  -- Main bound for ANY homogeneous element `homogPart1 d b`!
  have hhomog_bnd : ∀ (b : R) (d : ℤ) (j : ℕ),
      HasLowBound1 ((φ (homogPart1 d b)).coeff j) ((d : ℚ) + μ * (j : ℚ)) := by
    intro b d j
    by_cases hd : d < 0
    · obtain ⟨q, hq⟩ := (mem_asanuma_iff k G b.1).mp b.2 d
      set m := negHalfCeil d
      have hpar : d = -2 * (m : ℤ) ∨ d = 1 + -2 * (m : ℤ) := by
        simp only [m, negHalfCeil, hd, ↓reduceIte]; omega
      rcases hpar with h1 | h1
      · have heq : homogPart1 d b = ⟨LaurentPolynomial.C q, mem_asanuma_C k G q⟩ * ry ^ m := by
          apply Subtype.ext
          change LaurentPolynomial.C (b.1.coeff d) * LaurentPolynomial.T d =
            LaurentPolynomial.C q * (ly k G) ^ m
          rw [hq, map_mul, ly, mul_pow, LaurentPolynomial.T_pow, map_pow, h1]
          have : (m : ℤ) * (-2) = -2 * (m : ℤ) := by ring
          rw [this]; ring
        rw [heq]
        have h := hmul_bnd (hC_bnd q) (hpow_bnd hby_bnd m) j
        have hd_eq : ((0 + (m : ℤ) * (-2) : ℤ) : ℚ) = (d : ℚ) := by
          rw [h1]; push_cast; ring
        rwa [hd_eq] at h
      · have heq : homogPart1 d b =
            ⟨LaurentPolynomial.C q, mem_asanuma_C k G q⟩ * rx * ry ^ m := by
          apply Subtype.ext
          change LaurentPolynomial.C (b.1.coeff d) * LaurentPolynomial.T d =
            LaurentPolynomial.C q * lx k * (ly k G) ^ m
          rw [hq, map_mul, lx, ly, mul_pow, LaurentPolynomial.T_pow, map_pow, h1,
            LaurentPolynomial.T_add]
          have : (m : ℤ) * (-2) = -2 * (m : ℤ) := by ring
          rw [this]; ring
        rw [heq]
        have h1' := hmul_bnd (hC_bnd q) hbx_bnd
        have h := hmul_bnd h1' (hpow_bnd hby_bnd m) j
        have hd_eq : (((0 + 1 : ℤ) + (m : ℤ) * (-2) : ℤ) : ℚ) = (d : ℚ) := by
          rw [h1]; push_cast; ring
        rwa [hd_eq] at h
    · have hd0 : 0 ≤ d := not_lt.mp hd
      have heq : homogPart1 d b =
          ⟨LaurentPolynomial.C (b.1.coeff d), mem_asanuma_C k G (b.1.coeff d)⟩ * rx ^ d.toNat := by
        apply Subtype.ext
        change LaurentPolynomial.C (b.1.coeff d) * LaurentPolynomial.T d =
          LaurentPolynomial.C (b.1.coeff d) * (lx k) ^ d.toNat
        rw [lx, LaurentPolynomial.T_pow, mul_one, Int.toNat_of_nonneg hd0]
      rw [heq]
      have h := hmul_bnd (hC_bnd (b.1.coeff d)) (hpow_bnd hbx_bnd d.toNat) j
      have hd_eq : ((0 + (d.toNat : ℤ) * 1 : ℤ) : ℚ) = (d : ℚ) := by
        rw [Int.toNat_of_nonneg hd0]; push_cast; ring
      rwa [hd_eq] at h
  -- Define `ψ_homog d u j` on a degree-`d` homogeneous element `u`, and `ψ_coeff b j` on arbitrary `b`
  let pickDeg (d : ℤ) (j : ℕ) (u : R) : R :=
    if h : ∃ n : ℤ, (n : ℚ) = (d : ℚ) + μ * (j : ℚ) then
      homogPart1 (Classical.choose h) ((φ u).coeff j)
    else 0
  have hpickDeg_eq : ∀ (d n : ℤ) (j : ℕ) (u : R),
      (n : ℚ) = (d : ℚ) + μ * (j : ℚ) →
      pickDeg d j u = homogPart1 n ((φ u).coeff j) := by
    intro d n j u hn
    dsimp only [pickDeg]
    split_ifs with hex
    · have hch : Classical.choose hex = n := by
        exact_mod_cast (Classical.choose_spec hex).trans hn.symm
      rw [hch]
    · exact absurd ⟨n, hn⟩ hex
  have hpickDeg_zero : ∀ (d : ℤ) (j : ℕ), pickDeg d j 0 = 0 := by
    intro d j
    dsimp only [pickDeg]
    split_ifs <;> simp [homogPart1_zero]
  have hpickDeg_add : ∀ (d : ℤ) (j : ℕ) (u v : R),
      pickDeg d j (u + v) = pickDeg d j u + pickDeg d j v := by
    intro d j u v
    dsimp only [pickDeg]
    split_ifs
    · rw [map_add, Polynomial.coeff_add, homogPart1_add]
    · simp
  let ψ_coeff (b : R) (j : ℕ) : R :=
    ∑ d ∈ b.1.coeff.support, pickDeg d j (homogPart1 d b)
  have hψ_coeff_sum : ∀ (b : R) (S : Finset ℤ) (j : ℕ), b.1.coeff.support ⊆ S →
      ψ_coeff b j = ∑ d ∈ S, pickDeg d j (homogPart1 d b) := by
    intro b S j hS
    refine Finset.sum_subset hS fun d _ hd ↦ ?_
    rw [homogPart1_of_notMem d b hd, hpickDeg_zero]
  have hψ_coeff_homog : ∀ (b : R) (d : ℤ) (j : ℕ),
      (∀ m, m ≠ d → b.1.coeff m = 0) → ψ_coeff b j = pickDeg d j b := by
    intro b d j hb
    have hsub : b.1.coeff.support ⊆ {d} := by
      intro m hm
      rw [Finset.mem_singleton]
      by_contra hne
      exact Finsupp.mem_support_iff.mp hm (hb m hne)
    rw [hψ_coeff_sum b {d} j hsub, Finset.sum_singleton]
    have hbe : homogPart1 d b = b := by
      apply Subtype.ext; apply LaurentPolynomial.ext; intro m
      rw [homogPart1_coeff]
      split_ifs with h
      · subst h; rfl
      · exact (hb m (Ne.symm h)).symm
    rw [hbe]
  have hψ_coeff_fin : ∀ b : R, ∃ N : ℕ, ∀ j : ℕ, N < j → ψ_coeff b j = 0 := by
    intro b
    refine ⟨b.1.coeff.support.sup (fun d ↦ (φ (homogPart1 d b)).natDegree), fun j hj ↦ ?_⟩
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hle : (φ (homogPart1 d b)).natDegree ≤
        b.1.coeff.support.sup (fun d' ↦ (φ (homogPart1 d' b)).natDegree) :=
      Finset.le_sup (f := fun d' ↦ (φ (homogPart1 d' b)).natDegree) hd
    have h0 : (φ (homogPart1 d b)).coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle hj)
    dsimp only [pickDeg]
    split_ifs
    · rw [h0, homogPart1_zero]
    · rfl
  let ψ_fun (b : R) : R[X] :=
    let N := Classical.choose (hψ_coeff_fin b)
    Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff
      (Finsupp.onFinset (Finset.range (N + 1)) (ψ_coeff b) (fun j hj ↦ by
        rw [Finset.mem_range]
        by_contra hge
        exact hj (Classical.choose_spec (hψ_coeff_fin b) j (by omega)))))
  have hψ_fun_coeff : ∀ (b : R) (j : ℕ), (ψ_fun b).coeff j = ψ_coeff b j := fun _ _ ↦ rfl
  -- Key product formula on homogeneous elements `u` (deg `d₁`) and `v` (deg `d₂`)
  have hpickDeg_mul : ∀ {d₁ d₂ : ℤ} {u v : R} (hu : ∀ m, m ≠ d₁ → u.1.coeff m = 0)
      (hv : ∀ m, m ≠ d₂ → v.1.coeff m = 0) (j : ℕ),
      pickDeg (d₁ + d₂) j (u * v) =
        ∑ p ∈ Finset.antidiagonal j, pickDeg d₁ p.1 u * pickDeg d₂ p.2 v := by
    intro d₁ d₂ u v hu hv j
    have hu_eq : homogPart1 d₁ u = u := by
      apply Subtype.ext; apply LaurentPolynomial.ext; intro m
      rw [homogPart1_coeff]
      by_cases h : d₁ = m
      · subst h; simp
      · simp [h, hu m (Ne.symm h)]
    have hv_eq : homogPart1 d₂ v = v := by
      apply Subtype.ext; apply LaurentPolynomial.ext; intro m
      rw [homogPart1_coeff]
      by_cases h : d₂ = m
      · subst h; simp
      · simp [h, hv m (Ne.symm h)]
    have hub : ∀ j₁, HasLowBound1 ((φ u).coeff j₁) ((d₁ : ℚ) + μ * (j₁ : ℚ)) := fun j₁ ↦ by
      rw [← hu_eq]; exact hhomog_bnd u d₁ j₁
    have hvb : ∀ j₂, HasLowBound1 ((φ v).coeff j₂) ((d₂ : ℚ) + μ * (j₂ : ℚ)) := fun j₂ ↦ by
      rw [← hv_eq]; exact hhomog_bnd v d₂ j₂
    apply Subtype.ext; apply LaurentPolynomial.ext; intro m
    change (pickDeg (d₁ + d₂) j (u * v)).1.coeff m =
      (R.val (∑ p ∈ Finset.antidiagonal j, pickDeg d₁ p.1 u * pickDeg d₂ p.2 v)).coeff m
    rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    -- Compare coefficient at `m`
    by_cases hm : (m : ℚ) = ((d₁ + d₂ : ℤ) : ℚ) + μ * (j : ℚ)
    · rw [hpickDeg_eq (d₁ + d₂) m j (u * v) hm, homogPart1_coeff,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), map_mul, Polynomial.coeff_mul]
      change (R.val (∑ p ∈ Finset.antidiagonal j, (φ u).coeff p.1 * (φ v).coeff p.2)).coeff m = _
      rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hadd : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
      change (((φ u).coeff p.1).1 * ((φ v).coeff p.2).1).coeff m =
        ((pickDeg d₁ p.1 u).1 * (pickDeg d₂ p.2 v).1).coeff m
      by_cases h1 : ∃ n₁ : ℤ, (n₁ : ℚ) = (d₁ : ℚ) + μ * (p.1 : ℚ)
      · obtain ⟨n₁, hn₁⟩ := h1
        have hn₂ : ((m - n₁ : ℤ) : ℚ) = (d₂ : ℚ) + μ * (p.2 : ℚ) := by
          rw [Int.cast_sub, hm, hn₁, ← hadd, Int.cast_add, Nat.cast_add]; ring
        rw [hpickDeg_eq d₁ n₁ p.1 u hn₁, hpickDeg_eq d₂ (m - n₁) p.2 v hn₂]
        rw [coeff_mul_ambL, coeff_mul_ambL]
        -- On LHS only `(n₁, m - n₁)` can contribute because of `hub` and `hvb`
        have hlhs :
            ∑ m₁ ∈ ((φ u).coeff p.1).1.coeff.support,
              ∑ m₂ ∈ ((φ v).coeff p.2).1.coeff.support,
                (if m₁ + m₂ = m then ((φ u).coeff p.1).1.coeff m₁ * ((φ v).coeff p.2).1.coeff m₂ else 0) =
            ((φ u).coeff p.1).1.coeff n₁ * ((φ v).coeff p.2).1.coeff (m - n₁) := by
          by_cases hmem1 : n₁ ∈ ((φ u).coeff p.1).1.coeff.support
          · rw [Finset.sum_eq_single n₁]
            · by_cases hmem2 : m - n₁ ∈ ((φ v).coeff p.2).1.coeff.support
              · rw [Finset.sum_eq_single (m - n₁)]
                · simp
                · intro m₂ _ hm₂; simp [show n₁ + m₂ ≠ m by omega]
                · intro h; exact absurd hmem2 h
              · rw [Finset.sum_eq_zero]
                · rw [Finsupp.notMem_support_iff.mp hmem2, mul_zero]
                · intro m₂ hm₂
                  have hne : m₂ ≠ m - n₁ := fun h ↦ hmem2 (h ▸ hm₂)
                  simp [show n₁ + m₂ ≠ m by omega]
            · intro m₁ hm₁ hm₁n₁
              refine Finset.sum_eq_zero fun m₂ hm₂ ↦ ?_
              split_ifs with hsum
              · exfalso
                have hle1 : (d₁ : ℚ) + μ * (p.1 : ℚ) ≤ (m₁ : ℚ) :=
                  hub p.1 m₁ (Finsupp.mem_support_iff.mp hm₁)
                have hle2 : (d₂ : ℚ) + μ * (p.2 : ℚ) ≤ (m₂ : ℚ) :=
                  hvb p.2 m₂ (Finsupp.mem_support_iff.mp hm₂)
                have hsumq : (m₁ : ℚ) + (m₂ : ℚ) = (m : ℚ) := by exact_mod_cast hsum
                have hsplit : (m : ℚ) = ((d₁ : ℚ) + μ * (p.1 : ℚ)) + ((d₂ : ℚ) + μ * (p.2 : ℚ)) := by
                  rw [hm, Int.cast_add, ← hadd, Nat.cast_add]; ring
                have hm1_eq : (m₁ : ℚ) = (n₁ : ℚ) := by linarith
                exact hm₁n₁ (by exact_mod_cast hm1_eq)
              · rfl
            · intro h; exact absurd hmem1 h
          · rw [Finset.sum_eq_zero]
            · rw [Finsupp.notMem_support_iff.mp hmem1, zero_mul]
            · intro m₁ hm₁
              refine Finset.sum_eq_zero fun m₂ hm₂ ↦ ?_
              split_ifs with hsum
              · exfalso
                have hle1 : (d₁ : ℚ) + μ * (p.1 : ℚ) ≤ (m₁ : ℚ) :=
                  hub p.1 m₁ (Finsupp.mem_support_iff.mp hm₁)
                have hle2 : (d₂ : ℚ) + μ * (p.2 : ℚ) ≤ (m₂ : ℚ) :=
                  hvb p.2 m₂ (Finsupp.mem_support_iff.mp hm₂)
                have hsumq : (m₁ : ℚ) + (m₂ : ℚ) = (m : ℚ) := by exact_mod_cast hsum
                have hsplit : (m : ℚ) = ((d₁ : ℚ) + μ * (p.1 : ℚ)) + ((d₂ : ℚ) + μ * (p.2 : ℚ)) := by
                  rw [hm, Int.cast_add, ← hadd, Nat.cast_add]; ring
                have hm1_eq : m₁ = n₁ := by exact_mod_cast (by linarith : (m₁ : ℚ) = (n₁ : ℚ))
                exact hmem1 (hm1_eq ▸ hm₁)
              · rfl
        have hrhs :
            ∑ m₁ ∈ (homogPart1 n₁ ((φ u).coeff p.1)).1.coeff.support,
              ∑ m₂ ∈ (homogPart1 (m - n₁) ((φ v).coeff p.2)).1.coeff.support,
                (if m₁ + m₂ = m then
                  (homogPart1 n₁ ((φ u).coeff p.1)).1.coeff m₁ *
                  (homogPart1 (m - n₁) ((φ v).coeff p.2)).1.coeff m₂ else 0) =
            ((φ u).coeff p.1).1.coeff n₁ * ((φ v).coeff p.2).1.coeff (m - n₁) := by
          have h1s : (homogPart1 n₁ ((φ u).coeff p.1)).1.coeff.support ⊆ {n₁} := by
            intro x hx
            rw [Finset.mem_singleton]
            have := Finsupp.mem_support_iff.mp hx
            rw [homogPart1_coeff] at this
            split_ifs at this with h; exact h.symm; exact absurd rfl this
          have h2s : (homogPart1 (m - n₁) ((φ v).coeff p.2)).1.coeff.support ⊆ {m - n₁} := by
            intro x hx
            rw [Finset.mem_singleton]
            have := Finsupp.mem_support_iff.mp hx
            rw [homogPart1_coeff] at this
            split_ifs at this with h; exact h.symm; exact absurd rfl this
          rw [Finset.sum_subset h1s (fun x _ hx ↦ Finset.sum_eq_zero fun y _ ↦ by
            split_ifs <;> simp [Finsupp.notMem_support_iff.mp hx])]
          rw [Finset.sum_singleton]
          rw [Finset.sum_subset h2s (fun y _ hy ↦ by
            split_ifs <;> simp [Finsupp.notMem_support_iff.mp hy])]
          simp [homogPart1_coeff]
        rw [hlhs, hrhs]
      · -- `d₁ + μ * p.1 ∉ ℤ`, so both sides are `0`!
        have hr0 : pickDeg d₁ p.1 u = 0 := by dsimp only [pickDeg]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h h1]
        rw [hr0, Subalgebra.coe_zero, zero_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        rw [coeff_mul_ambL]
        refine Finset.sum_eq_zero fun m₁ hm₁ ↦ Finset.sum_eq_zero fun m₂ hm₂ ↦ ?_
        split_ifs with hsum
        · exfalso
          have hle1 : (d₁ : ℚ) + μ * (p.1 : ℚ) ≤ (m₁ : ℚ) :=
            hub p.1 m₁ (Finsupp.mem_support_iff.mp hm₁)
          have hle2 : (d₂ : ℚ) + μ * (p.2 : ℚ) ≤ (m₂ : ℚ) :=
            hvb p.2 m₂ (Finsupp.mem_support_iff.mp hm₂)
          have hsumq : (m₁ : ℚ) + (m₂ : ℚ) = (m : ℚ) := by exact_mod_cast hsum
          have hm1_eq : (m₁ : ℚ) = (d₁ : ℚ) + μ * (p.1 : ℚ) := by
            have : ((d₁ + d₂ : ℤ) : ℚ) + μ * (j : ℚ) =
                ((d₁ : ℚ) + μ * (p.1 : ℚ)) + ((d₂ : ℚ) + μ * (p.2 : ℚ)) := by
              rw [← hadd, Int.cast_add, Nat.cast_add]; ring
            linarith
          exact h1 ⟨m₁, hm1_eq⟩
        · rfl
    · -- `m ≠ d₁ + d₂ + μ * j`, so both sides have coeff `0` at `m`!
      have hl0 : (pickDeg (d₁ + d₂) j (u * v)).1.coeff m = 0 := by
        dsimp only [pickDeg]
        split_ifs with h
        · rw [homogPart1_coeff]
          have hne : Classical.choose h ≠ m := fun heq ↦
            hm (heq ▸ (Classical.choose_spec h))
          exact ite_eq_right_iff.mpr fun heq ↦ absurd heq hne
        · simp
      rw [hl0]
      symm
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hadd : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
      change ((pickDeg d₁ p.1 u).1 * (pickDeg d₂ p.2 v).1).coeff m = 0
      by_cases h1 : ∃ n₁ : ℤ, (n₁ : ℚ) = (d₁ : ℚ) + μ * (p.1 : ℚ)
      · obtain ⟨n₁, hn₁⟩ := h1
        by_cases h2 : ∃ n₂ : ℤ, (n₂ : ℚ) = (d₂ : ℚ) + μ * (p.2 : ℚ)
        · obtain ⟨n₂, hn₂⟩ := h2
          rw [hpickDeg_eq d₁ n₁ p.1 u hn₁, hpickDeg_eq d₂ n₂ p.2 v hn₂]
          have hne : m ≠ n₁ + n₂ := fun heq ↦ hm (by
            rw [heq, Int.cast_add, hn₁, hn₂, ← hadd, Int.cast_add, Nat.cast_add]; ring)
          exact homogPart1_homog_mul
            (fun x hx ↦ by rw [homogPart1_coeff]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx)
            (fun x hx ↦ by rw [homogPart1_coeff]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx)
            m hne
        · have hr0 : pickDeg d₂ p.2 v = 0 := by dsimp only [pickDeg]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h h2]
          rw [hr0, Subalgebra.coe_zero, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · have hr0 : pickDeg d₁ p.1 u = 0 := by dsimp only [pickDeg]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h h1]
        rw [hr0, Subalgebra.coe_zero, zero_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  -- Package `ψ : R →ₐ[k] R[X]`
  let ψ : R →ₐ[k] R[X] :=
    { toFun := ψ_fun
      map_one' := by
        apply Polynomial.ext; intro j
        rw [hψ_fun_coeff]
        have h1deg : ∀ m, m ≠ 0 → (1 : R).1.coeff m = 0 := fun m hm ↦ by
          change (LaurentPolynomial.C (1 : Poly2 k)).coeff m = 0
          rw [LaurentPolynomial.C_apply]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hm
        rw [hψ_coeff_homog 1 0 j h1deg]
        cases j with
        | zero =>
          rw [hpickDeg_eq 0 0 0 1 (by simp), hφ.coeff_zero, Polynomial.coeff_one_zero]
          apply Subtype.ext; apply LaurentPolynomial.ext; intro m
          rw [homogPart1_coeff]
          by_cases h : (0 : ℤ) = m
          · subst h; simp
          · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
            exact (h1deg m (Ne.symm h)).symm
        | succ j =>
          rw [Polynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero j)]
          dsimp only [pickDeg]
          split_ifs
          · rw [map_one, Polynomial.coeff_one,
              ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero j), homogPart1_zero]
          · rfl
      map_mul' := fun a b ↦ by
        apply Polynomial.ext; intro j
        rw [hψ_fun_coeff, Polynomial.coeff_mul]
        simp_rw [hψ_fun_coeff]
        have hadd_ψ : ∀ (u v : R) (t : ℕ), ψ_coeff (u + v) t = ψ_coeff u t + ψ_coeff v t := by
          intro u v t
          let S := u.1.coeff.support ∪ v.1.coeff.support
          have hsub : (u + v).1.coeff.support ⊆ S := by
            intro n hn
            have hne := Finsupp.mem_support_iff.mp hn
            change (u.1 + v.1).coeff n ≠ 0 at hne
            rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hne
            rw [Finset.mem_union]
            by_contra hnot; push Not at hnot
            rw [Finsupp.notMem_support_iff.mp hnot.1, Finsupp.notMem_support_iff.mp hnot.2,
              add_zero] at hne
            exact hne rfl
          rw [hψ_coeff_sum (u + v) S t hsub, hψ_coeff_sum u S t Finset.subset_union_left,
            hψ_coeff_sum v S t Finset.subset_union_right, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [homogPart1_add, hpickDeg_add]
        have hsum_ψ : ∀ (T : Finset ℤ) (f : ℤ → R) (t : ℕ),
            ψ_coeff (∑ x ∈ T, f x) t = ∑ x ∈ T, ψ_coeff (f x) t := by
          intro T f t
          induction T using Finset.cons_induction with
          | empty =>
            simp only [Finset.sum_empty]
            rw [hψ_coeff_homog 0 0 t (fun _ _ ↦ by simp), hpickDeg_zero]
          | cons x s hxs ih =>
            rw [Finset.sum_cons, Finset.sum_cons, hadd_ψ, ih]
        conv_lhs => rw [← sum_homogPart1 a, ← sum_homogPart1 b]
        rw [Finset.sum_mul, hsum_ψ]
        simp_rw [Finset.mul_sum, hsum_ψ]
        have hterm : ∀ d₁ ∈ a.1.coeff.support, ∀ d₂ ∈ b.1.coeff.support,
            ψ_coeff (homogPart1 d₁ a * homogPart1 d₂ b) j =
              ∑ p ∈ Finset.antidiagonal j,
                pickDeg d₁ p.1 (homogPart1 d₁ a) * pickDeg d₂ p.2 (homogPart1 d₂ b) := by
          intro d₁ _ d₂ _
          have ha1 : ∀ m, m ≠ d₁ → (homogPart1 d₁ a).1.coeff m = 0 := fun m hm ↦ by
            rw [homogPart1_coeff]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm
          have hb1 : ∀ m, m ≠ d₂ → (homogPart1 d₂ b).1.coeff m = 0 := fun m hm ↦ by
            rw [homogPart1_coeff]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm
          rw [hψ_coeff_homog _ (d₁ + d₂) j (homogPart1_homog_mul ha1 hb1)]
          exact hpickDeg_mul ha1 hb1 j
        calc ∑ d₁ ∈ a.1.coeff.support, ∑ d₂ ∈ b.1.coeff.support,
              ψ_coeff (homogPart1 d₁ a * homogPart1 d₂ b) j
            = ∑ d₁ ∈ a.1.coeff.support, ∑ d₂ ∈ b.1.coeff.support,
                ∑ p ∈ Finset.antidiagonal j,
                  pickDeg d₁ p.1 (homogPart1 d₁ a) * pickDeg d₂ p.2 (homogPart1 d₂ b) := by
              refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦
                hterm d₁ hd₁ d₂ hd₂
          _ = ∑ p ∈ Finset.antidiagonal j,
                ∑ d₁ ∈ a.1.coeff.support, ∑ d₂ ∈ b.1.coeff.support,
                  pickDeg d₁ p.1 (homogPart1 d₁ a) * pickDeg d₂ p.2 (homogPart1 d₂ b) := by
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext d₂
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
          _ = ∑ p ∈ Finset.antidiagonal j, ψ_coeff a p.1 * ψ_coeff b p.2 := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              dsimp only [ψ_coeff]
              rw [Finset.sum_mul]
              simp_rw [Finset.mul_sum]
      map_zero' := by
        apply Polynomial.ext; intro j
        rw [hψ_fun_coeff, Polynomial.coeff_zero]
        rw [hψ_coeff_homog 0 0 j (fun _ _ ↦ by simp), hpickDeg_zero]
      map_add' := fun a b ↦ by
        apply Polynomial.ext; intro j
        rw [Polynomial.coeff_add, hψ_fun_coeff, hψ_fun_coeff, hψ_fun_coeff]
        let S := a.1.coeff.support ∪ b.1.coeff.support
        have hsub : (a + b).1.coeff.support ⊆ S := by
          intro n hn
          have hne := Finsupp.mem_support_iff.mp hn
          change (a.1 + b.1).coeff n ≠ 0 at hne
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hne
          rw [Finset.mem_union]
          by_contra hnot; push Not at hnot
          rw [Finsupp.notMem_support_iff.mp hnot.1, Finsupp.notMem_support_iff.mp hnot.2,
            add_zero] at hne
          exact hne rfl
        rw [hψ_coeff_sum (a + b) S j hsub, hψ_coeff_sum a S j Finset.subset_union_left,
          hψ_coeff_sum b S j Finset.subset_union_right, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [homogPart1_add, hpickDeg_add]
      commutes' := fun c ↦ by
        apply Polynomial.ext; intro j
        rw [hψ_fun_coeff]
        have hcdeg : ∀ m, m ≠ 0 → (algebraMap k R c).1.coeff m = 0 := fun m hm ↦ by
          change (LaurentPolynomial.C (MvPolynomial.C c)).coeff m = 0
          rw [LaurentPolynomial.C_apply]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hm
        rw [hψ_coeff_homog (algebraMap k R c) 0 j hcdeg]
        cases j with
        | zero =>
          rw [hpickDeg_eq 0 0 0 _ (by simp), hφ.coeff_zero]
          change homogPart1 0 (algebraMap k R c) = (Polynomial.C (algebraMap k R c)).coeff 0
          rw [Polynomial.coeff_C_zero]
          apply Subtype.ext; apply LaurentPolynomial.ext; intro m
          rw [homogPart1_coeff]
          by_cases h : (0 : ℤ) = m
          · subst h; simp
          · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
            exact (hcdeg m (Ne.symm h)).symm
        | succ j =>
          change pickDeg 0 (j + 1) (algebraMap k R c) = (Polynomial.C (algebraMap k R c)).coeff (j + 1)
          rw [Polynomial.coeff_C_succ]
          dsimp only [pickDeg]
          split_ifs
          · rw [AlgHom.commutes]
            change homogPart1 _ ((Polynomial.C (algebraMap k R c)).coeff (j + 1)) = 0
            rw [Polynomial.coeff_C_succ, homogPart1_zero]
          · rfl }
  -- Verify `IsExpMap k R ψ`
  have hψ_exp : IsExpMap k R ψ := by
    refine ⟨fun b ↦ ?_, fun b j l ↦ ?_⟩
    · rw [show (ψ b).coeff 0 = ψ_coeff b 0 from rfl]
      have hterm : ∀ d ∈ b.1.coeff.support, pickDeg d 0 (homogPart1 d b) = homogPart1 d b := by
        intro d _
        rw [hpickDeg_eq d d 0 _ (by simp), hφ.coeff_zero]
        apply Subtype.ext; apply LaurentPolynomial.ext; intro m
        rw [homogPart1_coeff, homogPart1_coeff, homogPart1_coeff]
        by_cases h : d = m
        · subst h; simp
        · simp [h]
      exact (Finset.sum_congr rfl hterm).trans (sum_homogPart1 b)
    · -- Verify `coeff_comp` by decomposing `b = ∑ d, homogPart1 d b`
      have hcomp_homog : ∀ (d : ℤ) (u : R), (∀ m, m ≠ d → u.1.coeff m = 0) →
          (ψ ((ψ u).coeff j)).coeff l = ((j + l).choose j : R) * (ψ u).coeff (j + l) := by
        intro d u hu
        have hu_eq : homogPart1 d u = u := by
          apply Subtype.ext; apply LaurentPolynomial.ext; intro m
          rw [homogPart1_coeff]
          by_cases h : d = m
          · subst h; simp
          · simp [h, hu m (Ne.symm h)]
        have hψu_j : (ψ u).coeff j = pickDeg d j u := hψ_coeff_homog u d j hu
        have hψu_jl : (ψ u).coeff (j + l) = pickDeg d (j + l) u := hψ_coeff_homog u d (j + l) hu
        rw [hψu_j, hψu_jl]
        by_cases h1 : ∃ n₁ : ℤ, (n₁ : ℚ) = (d : ℚ) + μ * (j : ℚ)
        · obtain ⟨n₁, hn₁⟩ := h1
          rw [hpickDeg_eq d n₁ j u hn₁]
          have h1deg : ∀ m, m ≠ n₁ → (homogPart1 n₁ ((φ u).coeff j)).1.coeff m = 0 := fun m hm ↦ by
            rw [homogPart1_coeff]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm
          rw [show (ψ _).coeff l = ψ_coeff _ l from rfl, hψ_coeff_homog _ n₁ l h1deg]
          by_cases h2 : ∃ n₂ : ℤ, (n₂ : ℚ) = (n₁ : ℚ) + μ * (l : ℚ)
          · obtain ⟨n₂, hn₂⟩ := h2
            have hn2' : (n₂ : ℚ) = (d : ℚ) + μ * ((j + l : ℕ) : ℚ) := by
              rw [hn₂, hn₁, Nat.cast_add]; ring
            rw [hpickDeg_eq n₁ n₂ l _ hn₂, hpickDeg_eq d n₂ (j + l) u hn2']
            -- Compare `homogPart1 n₂ ((φ (homogPart1 n₁ ((φ u).coeff j))).coeff l)` with
            -- `homogPart1 n₂ ((φ ((φ u).coeff j)).coeff l)`!
            have hrem_eq : homogPart1 n₂ ((φ (homogPart1 n₁ ((φ u).coeff j))).coeff l) =
                homogPart1 n₂ ((φ ((φ u).coeff j)).coeff l) := by
              have hsplit : (φ u).coeff j = homogPart1 n₁ ((φ u).coeff j) +
                  ∑ r ∈ (((φ u).coeff j).1.coeff.support.erase n₁),
                    homogPart1 r ((φ u).coeff j) := by
                conv_lhs => rw [← sum_homogPart1 ((φ u).coeff j)]
                by_cases hmem : n₁ ∈ ((φ u).coeff j).1.coeff.support
                · rw [Finset.add_sum_erase _ (fun r ↦ homogPart1 r ((φ u).coeff j)) hmem]
                · rw [homogPart1_of_notMem n₁ _ hmem, zero_add, Finset.erase_eq_of_notMem hmem]
              have hrem0 : homogPart1 n₂ ((φ (∑ r ∈ ((φ u).coeff j).1.coeff.support.erase n₁,
                  homogPart1 r ((φ u).coeff j))).coeff l) = 0 := by
                rw [map_sum, Polynomial.finsetSum_coeff]
                apply Subtype.ext; apply LaurentPolynomial.ext; intro m
                rw [homogPart1_coeff]
                have hc0 : (∑ r ∈ ((φ u).coeff j).1.coeff.support.erase n₁,
                    (φ (homogPart1 r ((φ u).coeff j))).coeff l).1.coeff n₂ = 0 := by
                  change (R.val (∑ r ∈ _, (φ (homogPart1 r ((φ u).coeff j))).coeff l)).coeff n₂ = 0
                  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
                  refine Finset.sum_eq_zero fun r hr ↦ ?_
                  have hr_ne : r ≠ n₁ := (Finset.mem_erase.mp hr).1
                  have hr_sup : r ∈ ((φ u).coeff j).1.coeff.support := (Finset.mem_erase.mp hr).2
                  have hr_ge : (n₁ : ℚ) ≤ (r : ℚ) := by
                    rw [hn₁]; exact (hu_eq ▸ hhomog_bnd u d j) r (Finsupp.mem_support_iff.mp hr_sup)
                  have hr_gt : (n₁ : ℚ) < (r : ℚ) := lt_of_le_of_ne hr_ge (by exact_mod_cast hr_ne.symm)
                  by_contra hne
                  have hle := hhomog_bnd ((φ u).coeff j) r l n₂ hne
                  linarith
                rw [hc0]
                change (if n₂ = m then 0 else 0) = (0 : AmbL k).coeff m
                simp
              conv_rhs => rw [hsplit, map_add, Polynomial.coeff_add, homogPart1_add, hrem0, add_zero]
            rw [hrem_eq, hφ.coeff_comp]
            apply Subtype.ext; apply LaurentPolynomial.ext; intro m
            have hnat_mul : ∀ (w : R) (m : ℤ),
                (((j + l).choose j : R) * w).1.coeff m =
                  ((j + l).choose j : Poly2 k) * w.1.coeff m := by
              intro w m
              change (LaurentPolynomial.C ((j + l).choose j : Poly2 k) * w.1).coeff m = _
              exact coeff_C_mul_ambL _ _ _
            rw [homogPart1_coeff, hnat_mul, hnat_mul, homogPart1_coeff]
            split_ifs <;> simp
          · -- `n₁ + μ * l ∉ ℤ`, so `d + μ * (j + l) ∉ ℤ`, both sides `0`!
            have h2' : ¬ ∃ n₂ : ℤ, (n₂ : ℚ) = (d : ℚ) + μ * ((j + l : ℕ) : ℚ) := by
              rintro ⟨n₂, hn₂⟩
              apply h2
              refine ⟨n₂, ?_⟩
              rw [hn₂, hn₁, Nat.cast_add]; ring
            dsimp only [pickDeg]
            rw [dite_eq_right_iff.mpr fun h ↦ absurd h h2,
              dite_eq_right_iff.mpr fun h ↦ absurd h h2', mul_zero]
        · -- `d + μ * j ∉ ℤ`, so LHS is `0`; check RHS is also `0`!
          have hl0 : pickDeg d j u = 0 := by
            dsimp only [pickDeg]; exact dite_eq_right_iff.mpr fun h ↦ absurd h h1
          rw [hl0, map_zero, Polynomial.coeff_zero]
          by_cases h2 : ∃ n₂ : ℤ, (n₂ : ℚ) = (d : ℚ) + μ * ((j + l : ℕ) : ℚ)
          · obtain ⟨n₂, hn₂⟩ := h2
            rw [hpickDeg_eq d n₂ (j + l) u hn₂]
            have hcoeff0 : ((φ ((φ u).coeff j)).coeff l).1.coeff n₂ = 0 := by
              conv_lhs => rw [← sum_homogPart1 ((φ u).coeff j)]
              rw [map_sum, Polynomial.finsetSum_coeff]
              change (R.val (∑ r ∈ _, (φ (homogPart1 r ((φ u).coeff j))).coeff l)).coeff n₂ = 0
              rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
              refine Finset.sum_eq_zero fun r hr ↦ ?_
              have hr_ge : (d : ℚ) + μ * (j : ℚ) ≤ (r : ℚ) :=
                (hu_eq ▸ hhomog_bnd u d j) r (Finsupp.mem_support_iff.mp hr)
              have hr_gt : (d : ℚ) + μ * (j : ℚ) < (r : ℚ) :=
                lt_of_le_of_ne hr_ge fun heq ↦ h1 ⟨r, heq.symm⟩
              by_contra hne
              have hle := hhomog_bnd ((φ u).coeff j) r l n₂ hne
              have : (n₂ : ℚ) = ((d : ℚ) + μ * (j : ℚ)) + μ * (l : ℚ) := by
                rw [hn₂, Nat.cast_add]; ring
              linarith
            rw [hφ.coeff_comp] at hcoeff0
            symm
            apply Subtype.ext; apply LaurentPolynomial.ext; intro m
            have hnat_mul : ∀ (w : R) (m : ℤ),
                (((j + l).choose j : R) * w).1.coeff m =
                  ((j + l).choose j : Poly2 k) * w.1.coeff m := by
              intro w m
              change (LaurentPolynomial.C ((j + l).choose j : Poly2 k) * w.1).coeff m = _
              exact coeff_C_mul_ambL _ _ _
            rw [hnat_mul] at hcoeff0 ⊢
            rw [homogPart1_coeff]
            split_ifs with h
            · subst h; exact hcoeff0
            · simp
          · dsimp only [pickDeg]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero]
      conv_lhs => rw [← sum_homogPart1 b]
      conv_rhs => rw [← sum_homogPart1 b]
      simp only [map_sum, Polynomial.finsetSum_coeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ hcomp_homog d (homogPart1 d b) (fun m hm ↦ by
        rw [homogPart1_coeff]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm)
  -- Verify `IsNontrivialExpMap ψ` using `μ ∈ S_slopes`
  have hψ_nt : IsNontrivialExpMap ψ := by
    have hnt_of : ∀ (g : R) (d : ℤ), (∀ m, m ≠ d → g.1.coeff m = 0) → μ ∈ slopesOf g d →
        IsNontrivialExpMap ψ := by
      intro g d hg hmem
      simp only [slopesOf, Finset.mem_biUnion, Finset.mem_filter, Polynomial.mem_support_iff,
        Finset.mem_image] at hmem
      obtain ⟨j, ⟨_, hjpos⟩, n, hn, hμeq⟩ := hmem
      have hj_ne : (j : ℚ) ≠ 0 := by positivity
      have hn_eq : (n : ℚ) = (d : ℚ) + μ * (j : ℚ) := by
        rw [← hμeq, div_mul_cancel₀ _ hj_ne]; ring
      refine ⟨g, fun h ↦ ?_⟩
      have hj := congrArg (fun P : R[X] ↦ (P.coeff j).1.coeff n) h
      have hψj : (ψ g).coeff j = homogPart1 n ((φ g).coeff j) := by
        rw [show (ψ g).coeff j = ψ_coeff g j from rfl, hψ_coeff_homog g d j hg,
          hpickDeg_eq d n j g hn_eq]
      rw [hψj, homogPart1_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Polynomial.coeff_C,
        ite_eq_right_iff.mpr fun h' ↦ absurd h' (Nat.ne_of_gt hjpos)] at hj
      exact Finsupp.mem_support_iff.mp hn (by simpa using hj)
    simp only [S_slopes, Finset.mem_union] at hμ_mem
    rcases hμ_mem with ((h | h) | h) | h
    · exact hnt_of rx 1 (fun m hm ↦ by
        simp only [rx, lx, LaurentPolynomial.T_apply]
        exact ite_eq_right_iff.mpr fun h' ↦ absurd h'.symm hm) h
    · exact hnt_of ry (-2) (fun m hm ↦ by
        change (ly k G).coeff m = 0
        rw [ly, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply]
        exact ite_eq_right_iff.mpr fun h' ↦ absurd h'.symm hm) h
    · exact hnt_of rz 0 (fun m hm ↦ by
        simp only [rz, lz, LaurentPolynomial.C_apply]
        exact ite_eq_right_iff.mpr fun h' ↦ absurd h' hm) h
    · exact hnt_of rt 0 (fun m hm ↦ by
        simp only [rt, lt, LaurentPolynomial.C_apply]
        exact ite_eq_right_iff.mpr fun h' ↦ absurd h' hm) h
  -- Lowest-degree part of any nonzero `a ∈ expInvariants φ` lies in `expInvariants ψ`
  have hlow_inv : ∀ (a : R), a ∈ expInvariants φ → ∀ (ha : a ≠ 0),
      homogPart1 (a.1.coeff.support.min' (by
        rw [Finsupp.support_nonempty_iff]
        exact fun h0 ↦ ha (Subtype.ext (LaurentPolynomial.ext fun m ↦ by
          simpa using congrFun (congrArg DFunLike.coe h0) m)))) a ∈ expInvariants ψ := by
    intro a ha_inv ha
    set d₀ := a.1.coeff.support.min' _
    change ψ (homogPart1 d₀ a) = Polynomial.C (homogPart1 d₀ a)
    apply Polynomial.ext
    intro j
    cases j with
    | zero => rw [hψ_exp.coeff_zero, Polynomial.coeff_C_zero]
    | succ j =>
      rw [Polynomial.coeff_C_succ]
      have hd₀_deg : ∀ m, m ≠ d₀ → (homogPart1 d₀ a).1.coeff m = 0 := fun m hm ↦ by
        rw [homogPart1_coeff]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm
      rw [show (ψ _).coeff (j + 1) = ψ_coeff _ (j + 1) from rfl, hψ_coeff_homog _ d₀ (j + 1) hd₀_deg]
      by_cases hex : ∃ n : ℤ, (n : ℚ) = (d₀ : ℚ) + μ * ((j + 1 : ℕ) : ℚ)
      · obtain ⟨n, hn⟩ := hex
        rw [hpickDeg_eq d₀ n (j + 1) _ hn]
        have hφa0 : (φ a).coeff (j + 1) = 0 := by
          have ha' : φ a = Polynomial.C a := ha_inv
          rw [ha', Polynomial.coeff_C_succ]
        have hsplit : a = homogPart1 d₀ a + ∑ d ∈ a.1.coeff.support.erase d₀, homogPart1 d a := by
          conv_lhs => rw [← sum_homogPart1 a]
          rw [Finset.add_sum_erase _ (fun d ↦ homogPart1 d a) (Finset.min'_mem _ _)]
        have h0_at_n : ((φ (homogPart1 d₀ a)).coeff (j + 1)).1.coeff n = 0 := by
          have hsum0 : ((φ (homogPart1 d₀ a)).coeff (j + 1)).1.coeff n +
              (∑ d ∈ a.1.coeff.support.erase d₀, (φ (homogPart1 d a)).coeff (j + 1)).1.coeff n = 0 := by
            have h2 : (φ (homogPart1 d₀ a)).coeff (j + 1) +
                ∑ d ∈ a.1.coeff.support.erase d₀, (φ (homogPart1 d a)).coeff (j + 1) = 0 := by
              rw [← Polynomial.finsetSum_coeff, ← map_sum, ← Polynomial.coeff_add, ← map_add,
                ← hsplit]
              exact hφa0
            have h1 := congrArg (fun u : R ↦ u.1.coeff n) h2
            simpa [Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] using h1
          have hrest0 : (∑ d ∈ a.1.coeff.support.erase d₀,
              (φ (homogPart1 d a)).coeff (j + 1)).1.coeff n = 0 := by
            change (R.val (∑ d ∈ _, (φ (homogPart1 d a)).coeff (j + 1))).coeff n = 0
            rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
            refine Finset.sum_eq_zero fun d hd ↦ ?_
            have hd_ne : d ≠ d₀ := (Finset.mem_erase.mp hd).1
            have hd_sup : d ∈ a.1.coeff.support := (Finset.mem_erase.mp hd).2
            have hd_ge : d₀ ≤ d := Finset.min'_le _ d hd_sup
            have hd_gt : (d₀ : ℚ) < (d : ℚ) := by exact_mod_cast lt_of_le_of_ne hd_ge hd_ne.symm
            by_contra hne
            have hle := hhomog_bnd a d (j + 1) n hne
            linarith
          rw [hrest0, add_zero] at hsum0
          exact hsum0
        apply Subtype.ext; apply LaurentPolynomial.ext; intro m
        rw [homogPart1_coeff]; simp [h0_at_n]
      · dsimp only [pickDeg]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h hex]
  -- Every `homogPart1 d a` of any `a ∈ expInvariants ψ` lies in `expInvariants ψ`
  have hall_inv : ∀ (a : R), a ∈ expInvariants ψ → ∀ d : ℤ, homogPart1 d a ∈ expInvariants ψ := by
    intro a ha d
    change ψ (homogPart1 d a) = Polynomial.C (homogPart1 d a)
    apply Polynomial.ext
    intro j
    cases j with
    | zero => rw [hψ_exp.coeff_zero, Polynomial.coeff_C_zero]
    | succ j =>
      rw [Polynomial.coeff_C_succ]
      have hd_deg : ∀ m, m ≠ d → (homogPart1 d a).1.coeff m = 0 := fun m hm ↦ by
        rw [homogPart1_coeff]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm
      rw [show (ψ _).coeff (j + 1) = ψ_coeff _ (j + 1) from rfl, hψ_coeff_homog _ d (j + 1) hd_deg]
      by_cases hex : ∃ n : ℤ, (n : ℚ) = (d : ℚ) + μ * ((j + 1 : ℕ) : ℚ)
      · obtain ⟨n, hn⟩ := hex
        rw [hpickDeg_eq d n (j + 1) _ hn]
        have ha0 : (ψ a).coeff (j + 1) = 0 := by
          have ha' : ψ a = Polynomial.C a := ha
          rw [ha', Polynomial.coeff_C_succ]
        have h0_n : (ψ_coeff a (j + 1)).1.coeff n = 0 := by
          have h1 := congrArg (fun u : R ↦ u.1.coeff n) ha0
          simpa [ψ, hψ_fun_coeff] using h1
        have hsum_n : (ψ_coeff a (j + 1)).1.coeff n =
            ((φ (homogPart1 d a)).coeff (j + 1)).1.coeff n := by
          change (R.val (∑ d' ∈ a.1.coeff.support, pickDeg d' (j + 1) (homogPart1 d' a))).coeff n = _
          rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
          by_cases hd_mem : d ∈ a.1.coeff.support
          · rw [Finset.sum_eq_single d]
            · change (pickDeg d (j + 1) (homogPart1 d a)).1.coeff n = _
              rw [hpickDeg_eq d n (j + 1) _ hn, homogPart1_coeff,
                ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
            · intro d' _ hd'
              change (pickDeg d' (j + 1) (homogPart1 d' a)).1.coeff n = 0
              dsimp only [pickDeg]
              split_ifs with h'
              · rw [homogPart1_coeff]
                have hne : Classical.choose h' ≠ n := fun heq ↦ by
                  have hq := (Classical.choose_spec h').symm.trans (heq ▸ hn)
                  have hdq : (d' : ℚ) = (d : ℚ) := by linarith
                  exact hd' (by exact_mod_cast hdq)
                exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
              · simp
            · intro h; exact absurd hd_mem h
          · rw [Finset.sum_eq_zero]
            · rw [homogPart1_of_notMem d a hd_mem, map_zero, Polynomial.coeff_zero]
              simp
            · intro d' hd'
              have hne_d : d' ≠ d := fun h ↦ hd_mem (h ▸ hd')
              change (pickDeg d' (j + 1) (homogPart1 d' a)).1.coeff n = 0
              dsimp only [pickDeg]
              split_ifs with h'
              · rw [homogPart1_coeff]
                have hne : Classical.choose h' ≠ n := fun heq ↦ by
                  have hq := (Classical.choose_spec h').symm.trans (heq ▸ hn)
                  have hdq : (d' : ℚ) = (d : ℚ) := by linarith
                  exact hne_d (by exact_mod_cast hdq)
                exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
              · simp
        rw [hsum_n] at h0_n
        apply Subtype.ext; apply LaurentPolynomial.ext; intro m
        rw [homogPart1_coeff]; simp [h0_n]
      · dsimp only [pickDeg]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h hex]
  exact ⟨ψ, hψ_exp, hψ_nt, hlow_inv, hall_inv⟩

/-- Subalgebra `k[x, z, t]` inside `AsanumaSubalg k G` (elements with no negative `T`-powers). -/
private noncomputable def adjoinXZT (k : Type*) [CommRing k] (G : Poly2 k) :
    Subalgebra k (AsanumaSubalg k G) :=
  Algebra.adjoin k ({⟨lx k, Algebra.subset_adjoin (by simp)⟩,
    ⟨lz k, Algebra.subset_adjoin (by simp)⟩,
    ⟨lt k, Algebra.subset_adjoin (by simp)⟩} : Set (AsanumaSubalg k G))

private theorem adjoinXZT_ne_top {k : Type*} [CommRing k] {G : Poly2 k} (hG : G ≠ 0) :
    adjoinXZT k G ≠ ⊤ := by
  intro htop
  have hmem : (⟨ly k G, Algebra.subset_adjoin (by simp)⟩ : AsanumaSubalg k G) ∈ adjoinXZT k G := by
    rw [htop]; trivial
  have hmap : ly k G ∈ Algebra.adjoin k ({lx k, lz k, lt k} : Set (AmbL k)) := by
    have h1 := AlgHom.map_adjoin (AsanumaSubalg k G).val
      ({⟨lx k, Algebra.subset_adjoin (by simp)⟩,
        ⟨lz k, Algebra.subset_adjoin (by simp)⟩,
        ⟨lt k, Algebra.subset_adjoin (by simp)⟩} : Set (AsanumaSubalg k G))
    have h2 : (AsanumaSubalg k G).val ⟨ly k G, Algebra.subset_adjoin (by simp)⟩ ∈
        (adjoinXZT k G).map (AsanumaSubalg k G).val :=
      Subalgebra.mem_map.mpr ⟨_, hmem, rfl⟩
    rw [adjoinXZT, h1] at h2
    simpa [Set.image_insert_eq, Set.image_singleton] using h2
  exact ly_not_mem_adjoin_xzt k hG hmap

private theorem mem_adjoinXZT_of_nonneg {k : Type*} [CommRing k] {G : Poly2 k}
    (a : AsanumaSubalg k G) (ha : ∀ n : ℤ, n < 0 → a.1.coeff n = 0) :
    a ∈ adjoinXZT k G := by
  rw [← sum_homogPart1 a]
  refine (adjoinXZT k G).sum_mem fun n hn ↦ ?_
  have hn0 : 0 ≤ n := by
    by_contra hlt
    exact Finsupp.mem_support_iff.mp hn (ha n (not_le.mp hlt))
  have hC_mem : ∀ q : Poly2 k, ⟨LaurentPolynomial.C q, mem_asanuma_C k G q⟩ ∈ adjoinXZT k G := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      have : (⟨LaurentPolynomial.C (MvPolynomial.C c), mem_asanuma_C k G (MvPolynomial.C c)⟩ :
          AsanumaSubalg k G) = algebraMap k _ c := by apply Subtype.ext; rfl
      rw [this]; exact (adjoinXZT k G).algebraMap_mem c
    | add p q hp hq =>
      have : (⟨LaurentPolynomial.C (p + q), mem_asanuma_C k G (p + q)⟩ : AsanumaSubalg k G) =
          ⟨LaurentPolynomial.C p, mem_asanuma_C k G p⟩ +
          ⟨LaurentPolynomial.C q, mem_asanuma_C k G q⟩ := by apply Subtype.ext; simp [map_add]
      rw [this]; exact (adjoinXZT k G).add_mem hp hq
    | mul_X p i hp =>
      have : (⟨LaurentPolynomial.C (p * MvPolynomial.X i),
          mem_asanuma_C k G (p * MvPolynomial.X i)⟩ : AsanumaSubalg k G) =
          ⟨LaurentPolynomial.C p, mem_asanuma_C k G p⟩ *
          (if i = 0 then ⟨lz k, Algebra.subset_adjoin (by simp)⟩
           else ⟨lt k, Algebra.subset_adjoin (by simp)⟩) := by
        apply Subtype.ext; fin_cases i <;> simp [lz, lt, map_mul]
      rw [this]
      refine (adjoinXZT k G).mul_mem hp ?_
      fin_cases i
      · exact Algebra.subset_adjoin (by simp)
      · exact Algebra.subset_adjoin (by simp)
  have heq : homogPart1 n a =
      ⟨LaurentPolynomial.C (a.1.coeff n), mem_asanuma_C k G (a.1.coeff n)⟩ *
      (⟨lx k, Algebra.subset_adjoin (by simp)⟩ : AsanumaSubalg k G) ^ n.toNat := by
    apply Subtype.ext
    change LaurentPolynomial.C (a.1.coeff n) * LaurentPolynomial.T n =
      LaurentPolynomial.C (a.1.coeff n) * (lx k) ^ n.toNat
    rw [lx, LaurentPolynomial.T_pow, mul_one, Int.toNat_of_nonneg hn0]
  rw [heq]
  exact (adjoinXZT k G).mul_mem (hC_mem _)
    ((adjoinXZT k G).pow_mem (Algebra.subset_adjoin (by simp)) _)

/-- Corollary of Homogenization 1: if a nontrivial exponential map `φ` on `AsanumaSubalg k G`
does NOT satisfy `expInvariants φ ≤ adjoinXZT k G`, then there exists a nontrivial exponential
map `ψ` on `AsanumaSubalg k G` fixing `y`. -/
private theorem exists_expMap_fixing_y_of_not_le_xzt {k : Type*} [Field k] {G : Poly2 k}
    (hG : G ≠ 0) {φ : AsanumaSubalg k G →ₐ[k] (AsanumaSubalg k G)[X]}
    (hφ : IsExpMap k (AsanumaSubalg k G) φ) (hnt : IsNontrivialExpMap φ)
    (hnot : ¬ (expInvariants φ ≤ adjoinXZT k G)) :
    ∃ ψ : AsanumaSubalg k G →ₐ[k] (AsanumaSubalg k G)[X],
      IsExpMap k (AsanumaSubalg k G) ψ ∧
      IsNontrivialExpMap ψ ∧
      ⟨ly k G, Algebra.subset_adjoin (by simp)⟩ ∈ expInvariants ψ := by
  classical
  have : IsDomain (AsanumaSubalg k G) := asanuma_isDomain k G
  obtain ⟨ψ, hψ_exp, hψ_nt, hlow, _⟩ := homog1_expMap hG hφ hnt
  have hex : ∃ a ∈ expInvariants φ, a ∉ adjoinXZT k G := by
    by_contra h; push Not at h; exact hnot h
  obtain ⟨a, ha_inv, ha_not⟩ := hex
  have ha_ne : a ≠ 0 := fun h0 ↦ ha_not (h0 ▸ (adjoinXZT k G).zero_mem)
  have hneg : ∃ n : ℤ, n < 0 ∧ a.1.coeff n ≠ 0 := by
    by_contra hall; push Not at hall
    exact ha_not (mem_adjoinXZT_of_nonneg a hall)
  obtain ⟨n₁, hn₁_lt, hn₁_ne⟩ := hneg
  have hsup_ne : a.1.coeff.support.Nonempty := ⟨n₁, Finsupp.mem_support_iff.mpr hn₁_ne⟩
  set d₀ := a.1.coeff.support.min' hsup_ne
  have hd₀_lt : d₀ < 0 := lt_of_le_of_lt (Finset.min'_le _ n₁ (Finsupp.mem_support_iff.mpr hn₁_ne)) hn₁_lt
  have hd₀_inv : homogPart1 d₀ a ∈ expInvariants ψ := hlow a ha_inv ha_ne
  have hd₀_ne : homogPart1 d₀ a ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun u : AsanumaSubalg k G ↦ u.1.coeff d₀) h0
    rw [homogPart1_coeff, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcoeff
    exact Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsup_ne) (by simpa using hcoeff)
  -- Since `d₀ < 0`, `homogPart1 d₀ a = by_ * r` for some nonzero `r ∈ AsanumaSubalg k G`!
  obtain ⟨q, hq⟩ := (mem_asanuma_iff k G a.1).mp a.2 d₀
  set m := negHalfCeil d₀
  have hm_pos : 1 ≤ m := by simp only [m, negHalfCeil, hd₀_lt, ↓reduceIte]; omega
  have hpar : d₀ = -2 * (m : ℤ) ∨ d₀ = 1 + -2 * (m : ℤ) := by
    simp only [m, negHalfCeil, hd₀_lt, ↓reduceIte]; omega
  let by_ : AsanumaSubalg k G := ⟨ly k G, Algebra.subset_adjoin (by simp)⟩
  have hby_ne : by_ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun u : AsanumaSubalg k G ↦ u.1.coeff (-2)) h0
    change (ly k G).coeff (-2) = 0 at h1
    rw [ly, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at h1
    exact hG h1
  have hdvd : ∃ r : AsanumaSubalg k G, homogPart1 d₀ a = by_ * r := by
    rcases hpar with h1 | h1
    · refine ⟨⟨LaurentPolynomial.C q, mem_asanuma_C k G q⟩ * by_ ^ (m - 1), ?_⟩
      apply Subtype.ext
      change LaurentPolynomial.C (a.1.coeff d₀) * LaurentPolynomial.T d₀ =
        ly k G * (LaurentPolynomial.C q * (ly k G) ^ (m - 1))
      have hpow : ly k G * (ly k G) ^ (m - 1) = (ly k G) ^ m := by
        rw [← pow_succ', Nat.sub_add_cancel hm_pos]
      calc LaurentPolynomial.C (a.1.coeff d₀) * LaurentPolynomial.T d₀
          = LaurentPolynomial.C q * (ly k G) ^ m := by
            rw [hq, map_mul, ly, mul_pow, LaurentPolynomial.T_pow, map_pow, h1]
            have : (m : ℤ) * (-2) = -2 * (m : ℤ) := by ring
            rw [this]; ring
        _ = ly k G * (LaurentPolynomial.C q * (ly k G) ^ (m - 1)) := by rw [← hpow]; ring
    · refine ⟨⟨LaurentPolynomial.C q, mem_asanuma_C k G q⟩ *
          ⟨lx k, Algebra.subset_adjoin (by simp)⟩ * by_ ^ (m - 1), ?_⟩
      apply Subtype.ext
      change LaurentPolynomial.C (a.1.coeff d₀) * LaurentPolynomial.T d₀ =
        ly k G * (LaurentPolynomial.C q * lx k * (ly k G) ^ (m - 1))
      have hpow : ly k G * (ly k G) ^ (m - 1) = (ly k G) ^ m := by
        rw [← pow_succ', Nat.sub_add_cancel hm_pos]
      calc LaurentPolynomial.C (a.1.coeff d₀) * LaurentPolynomial.T d₀
          = LaurentPolynomial.C q * lx k * (ly k G) ^ m := by
            rw [hq, map_mul, lx, ly, mul_pow, LaurentPolynomial.T_pow, map_pow, h1,
              LaurentPolynomial.T_add]
            have : (m : ℤ) * (-2) = -2 * (m : ℤ) := by ring
            rw [this]; ring
        _ = ly k G * (LaurentPolynomial.C q * lx k * (ly k G) ^ (m - 1)) := by rw [← hpow]; ring
  obtain ⟨r, hr⟩ := hdvd
  have hr_ne : r ≠ 0 := fun h0 ↦ hd₀_ne (by rw [hr, h0, mul_zero])
  rw [hr] at hd₀_inv
  exact ⟨ψ, hψ_exp, hψ_nt, (expInvariants_factorially_closed hψ_exp hd₀_inv hby_ne hr_ne).1⟩

/-! #### Part 5b: `deg₂`-homogenization from `B = AsanumaSubalg k F` to `C = AsanumaSubalg k G₀` -/

/-- Monomial weight `(p + 1) * e 0 + p * e 1` on `Poly2 k = k[Z, T]`. -/
private def monoWt (p : ℕ) (e : Fin 2 →₀ ℕ) : ℕ :=
  (p + 1) * e 0 + p * e 1

private theorem monoWt_add (p : ℕ) (e₁ e₂ : Fin 2 →₀ ℕ) :
    monoWt p (e₁ + e₂) = monoWt p e₁ + monoWt p e₂ := by
  simp only [monoWt, Finsupp.add_apply]; ring

private theorem monoWt_zero (p : ℕ) : monoWt p 0 = 0 := by simp [monoWt]

/-- The weight-`d` homogeneous part of a 2-variable polynomial `q : Poly2 k`. -/
private noncomputable def polyHomog {k : Type*} [CommRing k] (p d : ℕ) (q : Poly2 k) : Poly2 k :=
  ∑ e ∈ q.support.filter (fun e ↦ monoWt p e = d), MvPolynomial.monomial e (q.coeff e)

private theorem polyHomog_coeff {k : Type*} [CommRing k] (p d : ℕ) (q : Poly2 k) (e : Fin 2 →₀ ℕ) :
    (polyHomog p d q).coeff e = if monoWt p e = d then q.coeff e else 0 := by
  classical
  simp only [polyHomog, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases h : monoWt p e = d
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
    by_cases hmem : e ∈ q.support
    · have hfm : e ∈ q.support.filter (fun e' ↦ monoWt p e' = d) :=
        Finset.mem_filter.mpr ⟨hmem, h⟩
      rw [Finset.sum_eq_single e]
      · simp
      · intro e' _ he'; exact ite_eq_right_iff.mpr fun h' ↦ absurd h' he'
      · intro hn; exact absurd hfm hn
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp hmem).symm
      · intro e' he'
        have heq : e' ≠ e := fun h' ↦ hmem (h' ▸ (Finset.mem_filter.mp he').1)
        exact ite_eq_right_iff.mpr fun h' ↦ absurd h' heq
  · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h)]
    refine Finset.sum_eq_zero fun e' he' ↦ ?_
    have heq : e' ≠ e := fun h' ↦ h (h' ▸ (Finset.mem_filter.mp he').2)
    exact ite_eq_right_iff.mpr fun h' ↦ absurd h' heq

private theorem polyHomog_zero {k : Type*} [CommRing k] (p d : ℕ) :
    polyHomog p d (0 : Poly2 k) = 0 := by
  ext e; simp [polyHomog_coeff]

private theorem polyHomog_add {k : Type*} [CommRing k] (p d : ℕ) (q₁ q₂ : Poly2 k) :
    polyHomog p d (q₁ + q₂) = polyHomog p d q₁ + polyHomog p d q₂ := by
  ext e
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, polyHomog_coeff]
  split_ifs <;> simp

private theorem sum_polyHomog {k : Type*} [CommRing k] (p : ℕ) (q : Poly2 k) :
    ∑ d ∈ q.support.image (monoWt p), polyHomog p d q = q := by
  classical
  ext e
  rw [MvPolynomial.coeff_sum]
  simp only [polyHomog_coeff]
  by_cases hmem : e ∈ q.support
  · have hdm : monoWt p e ∈ q.support.image (monoWt p) := Finset.mem_image_of_mem _ hmem
    rw [Finset.sum_eq_single (monoWt p e)]
    · simp
    · intro d _ hd; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hd
    · intro h; exact absurd hdm h
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
    · intro d _
      split_ifs
      · exact Finsupp.notMem_support_iff.mp hmem
      · rfl

/-- Predicate: every monomial in `q : Poly2 k` has `monoWt p e ≤ W`. -/
private def HasPolyWtBound {k : Type*} [CommRing k] (p : ℕ) (q : Poly2 k) (W : ℚ) : Prop :=
  ∀ e ∈ q.support, (monoWt p e : ℚ) ≤ W

private theorem hasPolyWtBound_zero {k : Type*} [CommRing k] (p : ℕ) (W : ℚ) :
    HasPolyWtBound p (0 : Poly2 k) W := fun e he ↦ by simp at he

private theorem hasPolyWtBound_add {k : Type*} [CommRing k] {p : ℕ} {q₁ q₂ : Poly2 k} {W : ℚ}
    (h1 : HasPolyWtBound p q₁ W) (h2 : HasPolyWtBound p q₂ W) :
    HasPolyWtBound p (q₁ + q₂) W := by
  intro e he
  have hne : (q₁ + q₂).coeff e ≠ 0 := Finsupp.mem_support_iff.mp he
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hne
  by_cases h10 : q₁.coeff e = 0
  · rw [h10, zero_add] at hne; exact h2 e (Finsupp.mem_support_iff.mpr hne)
  · exact h1 e (Finsupp.mem_support_iff.mpr h10)

private theorem coeff_mul_poly2 {k : Type*} [CommRing k] (q₁ q₂ : Poly2 k) (e : Fin 2 →₀ ℕ) :
    (q₁ * q₂).coeff e = ∑ e₁ ∈ q₁.support, ∑ e₂ ∈ q₂.support,
      if e₁ + e₂ = e then q₁.coeff e₁ * q₂.coeff e₂ else 0 := by
  classical
  change (q₁ * q₂).coeff e = ∑ e₁ ∈ q₁.coeff.support, ∑ e₂ ∈ q₂.coeff.support,
    if e₁ + e₂ = e then q₁.coeff e₁ * q₂.coeff e₂ else 0
  simpa [Finsupp.sum] using AddMonoidAlgebra.coeff_mul q₁ q₂ e

private theorem hasPolyWtBound_mul {k : Type*} [CommRing k] {p : ℕ} {q₁ q₂ : Poly2 k}
    {W₁ W₂ : ℚ} (h1 : HasPolyWtBound p q₁ W₁) (h2 : HasPolyWtBound p q₂ W₂) :
    HasPolyWtBound p (q₁ * q₂) (W₁ + W₂) := by
  intro e he
  have hne := Finsupp.mem_support_iff.mp he
  rw [coeff_mul_poly2] at hne
  obtain ⟨e₁, he₁, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨e₂, he₂, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
  split_ifs at hne2 with hadd
  · rw [← hadd, monoWt_add, Nat.cast_add]
    linarith [h1 e₁ he₁, h2 e₂ he₂]
  · exact absurd rfl hne2

private theorem polyHomog_mul_of_bound {k : Type*} [CommRing k] {p d₁ d₂ : ℕ} {q₁ q₂ : Poly2 k}
    (h1 : HasPolyWtBound p q₁ d₁) (h2 : HasPolyWtBound p q₂ d₂) :
    polyHomog p (d₁ + d₂) (q₁ * q₂) = polyHomog p d₁ q₁ * polyHomog p d₂ q₂ := by
  classical
  ext e
  rw [polyHomog_coeff, coeff_mul_poly2, coeff_mul_poly2]
  by_cases he : monoWt p e = d₁ + d₂
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]
    have hsub1 : (polyHomog p d₁ q₁).support ⊆ q₁.support := by
      intro e₁ he₁
      have hne := Finsupp.mem_support_iff.mp he₁
      rw [polyHomog_coeff] at hne
      split_ifs at hne
      · exact Finsupp.mem_support_iff.mpr hne
      · exact absurd rfl hne
    have hsub2 : (polyHomog p d₂ q₂).support ⊆ q₂.support := by
      intro e₂ he₂
      have hne := Finsupp.mem_support_iff.mp he₂
      rw [polyHomog_coeff] at hne
      split_ifs at hne
      · exact Finsupp.mem_support_iff.mpr hne
      · exact absurd rfl hne
    symm
    rw [Finset.sum_subset hsub1 (fun e₁ _ hnot ↦ Finset.sum_eq_zero fun e₂ _ ↦ by
      split_ifs <;> simp [Finsupp.notMem_support_iff.mp hnot])]
    refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
    rw [Finset.sum_subset hsub2 (fun e₂ _ hnot ↦ by
      split_ifs <;> simp [Finsupp.notMem_support_iff.mp hnot])]
    refine Finset.sum_congr rfl fun e₂ he₂ ↦ ?_
    split_ifs with hadd
    · have hw1 : monoWt p e₁ ≤ d₁ := by exact_mod_cast h1 e₁ he₁
      have hw2 : monoWt p e₂ ≤ d₂ := by exact_mod_cast h2 e₂ he₂
      have hsum : monoWt p e₁ + monoWt p e₂ = d₁ + d₂ := by rw [← monoWt_add, hadd, he]
      have h1eq : monoWt p e₁ = d₁ := by omega
      have h2eq : monoWt p e₂ = d₂ := by omega
      simp [polyHomog_coeff, h1eq, h2eq]
    · rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he]
    symm
    refine Finset.sum_eq_zero fun e₁ he₁ ↦ Finset.sum_eq_zero fun e₂ he₂ ↦ ?_
    split_ifs with hadd
    · exfalso
      have hne1 := Finsupp.mem_support_iff.mp he₁
      have hne2 := Finsupp.mem_support_iff.mp he₂
      rw [polyHomog_coeff] at hne1 hne2
      have h1eq : monoWt p e₁ = d₁ := by by_contra h; rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)] at hne1; exact hne1 rfl
      have h2eq : monoWt p e₂ = d₂ := by by_contra h; rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)] at hne2; exact hne2 rfl
      exact he (by rw [← hadd, monoWt_add, h1eq, h2eq])
    · rfl

private theorem polyHomog_pow_of_bound {k : Type*} [CommRing k] {p d : ℕ} {q : Poly2 k}
    (h : HasPolyWtBound p q d) (m : ℕ) :
    HasPolyWtBound p (q ^ m) (m * d : ℕ) ∧
    polyHomog p (m * d) (q ^ m) = (polyHomog p d q) ^ m := by
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro e he
      have h1 : (1 : Poly2 k) = MvPolynomial.monomial 0 1 := by simp
      rw [pow_zero, h1] at he
      have he0 : e = 0 := by
        have hne := Finsupp.mem_support_iff.mp he
        rw [MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with h0; exact h0.symm; exact absurd rfl hne
      subst he0; simp [monoWt]
    · ext e
      rw [pow_zero, pow_zero, zero_mul, polyHomog_coeff]
      have h1 : (1 : Poly2 k) = MvPolynomial.monomial 0 1 := by simp
      rw [h1, MvPolynomial.coeff_monomial]
      by_cases he : e = 0
      · subst he; simp [monoWt]
      · have hne : (0 : Fin 2 →₀ ℕ) ≠ e := Ne.symm he
        simp [hne]
  | succ m ih =>
    have hb : HasPolyWtBound p (q ^ m * q) (((m * d : ℕ) : ℚ) + (d : ℚ)) :=
      hasPolyWtBound_mul ih.1 h
    have heq : (((m * d : ℕ) : ℚ) + (d : ℚ)) = (((m + 1) * d : ℕ) : ℚ) := by push_cast; ring
    rw [heq] at hb
    refine ⟨by simpa [pow_succ] using hb, ?_⟩
    rw [pow_succ, pow_succ, show (m + 1) * d = m * d + d by ring,
      polyHomog_mul_of_bound ih.1 h, ih.2]

private theorem polyHomog_asanumaF (k : Type*) [Field k] (p : ℕ) [hp : Fact p.Prime] :
    HasPolyWtBound p (asanumaF k p) (p ^ 2 * (p + 1) : ℕ) ∧
    polyHomog p (p ^ 2 * (p + 1)) (asanumaF k p) = asanumaG0 k p := by
  have hX0 : ∀ m : ℕ, (MvPolynomial.X 0 : Poly2 k) ^ m = MvPolynomial.monomial (Finsupp.single 0 m) 1 := by
    intro m; simp [MvPolynomial.X_pow_eq_monomial]
  have hX1 : ∀ m : ℕ, (MvPolynomial.X 1 : Poly2 k) ^ m = MvPolynomial.monomial (Finsupp.single 1 m) 1 := by
    intro m; simp [MvPolynomial.X_pow_eq_monomial]
  have hX1_1 : (MvPolynomial.X 1 : Poly2 k) = MvPolynomial.monomial (Finsupp.single 1 1) 1 := by
    simpa using hX1 1
  have hw0 : monoWt p (Finsupp.single 0 (p ^ 2)) = p ^ 2 * (p + 1) := by
    simp [monoWt]; ring
  have hw1 : monoWt p (Finsupp.single 1 1) = p := by simp [monoWt]
  have hw2 : monoWt p (Finsupp.single 1 (p * (p + 1))) = p ^ 2 * (p + 1) := by
    simp [monoWt]; ring
  have hlt : p < p ^ 2 * (p + 1) := by
    have hp2 : 2 ≤ p := hp.out.two_le
    nlinarith
  have hmono_bnd : ∀ (e₀ : Fin 2 →₀ ℕ) (W : ℕ), monoWt p e₀ ≤ W →
      HasPolyWtBound p (MvPolynomial.monomial e₀ (1 : k)) W := by
    intro e₀ W hW e he
    have hne := Finsupp.mem_support_iff.mp he
    rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with h
    · subst h; exact_mod_cast hW
    · exact absurd rfl hne
  refine ⟨?_, ?_⟩
  · rw [asanumaF, hX0, hX1, hX1_1]
    exact hasPolyWtBound_add
      (hasPolyWtBound_add (hmono_bnd _ _ (by omega)) (hmono_bnd _ _ (by omega)))
      (hmono_bnd _ _ (by omega))
  · rw [asanumaF, asanumaG0, polyHomog_add, polyHomog_add, hX0, hX1, hX1_1]
    have hhom_mono : ∀ (e₀ : Fin 2 →₀ ℕ) (d : ℕ),
        polyHomog p d (MvPolynomial.monomial e₀ (1 : k)) =
          if monoWt p e₀ = d then MvPolynomial.monomial e₀ 1 else 0 := by
      intro e₀ d
      ext e
      rw [polyHomog_coeff]
      by_cases h1 : monoWt p e₀ = d
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
        by_cases h2 : monoWt p e = d
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, MvPolynomial.coeff_monomial]
          have hne : e₀ ≠ e := fun h ↦ h2 (h ▸ h1)
          exact (ite_eq_right_iff.mpr fun h ↦ absurd h hne).symm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
        by_cases h2 : monoWt p e = d
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, MvPolynomial.coeff_monomial,
            AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          have hne : e₀ ≠ e := fun h ↦ h1 (h ▸ h2)
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
        · simp [h2]
    rw [hhom_mono, hhom_mono, hhom_mono, hw0, hw1, hw2,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_lt hlt)),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), add_zero]

private theorem polyHomog_asanumaG0_homog (k : Type*) [Field k] (p : ℕ) [hp : Fact p.Prime]
    (e : Fin 2 →₀ ℕ) (he : e ∈ (asanumaG0 k p).support) :
    monoWt p e = p ^ 2 * (p + 1) := by
  have h1 := (polyHomog_asanumaF k p).2
  have hne := Finsupp.mem_support_iff.mp he
  rw [← h1, polyHomog_coeff] at hne
  by_contra h
  rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)] at hne
  exact hne rfl

/-- If `G₀ ^ m ∣ q` in `Poly2 k`, then `G₀ ^ m ∣ polyHomog p d q`. -/
private theorem polyHomog_dvd_G0_pow {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime]
    (m d : ℕ) {q : Poly2 k} (hdvd : asanumaG0 k p ^ m ∣ q) :
    asanumaG0 k p ^ m ∣ polyHomog p d q := by
  obtain ⟨r, rfl⟩ := hdvd
  set W0 := p ^ 2 * (p + 1)
  have hG0_homog : ∀ (n : ℕ) (e : Fin 2 →₀ ℕ), e ∈ (asanumaG0 k p ^ n).support →
      monoWt p e = n * W0 := by
    intro n
    induction n with
    | zero =>
      intro e he
      have h1 : (1 : Poly2 k) = MvPolynomial.monomial 0 1 := by simp
      rw [pow_zero, h1] at he
      have he0 : e = 0 := by
        have hne := Finsupp.mem_support_iff.mp he
        rw [MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with h; exact h.symm; exact absurd rfl hne
      subst he0; simp [monoWt]
    | succ n ih =>
      intro e he
      rw [pow_succ] at he
      have hne := Finsupp.mem_support_iff.mp he
      rw [coeff_mul_poly2] at hne
      obtain ⟨e₁, he₁, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨e₂, he₂, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
      split_ifs at hne2 with hadd
      · rw [← hadd, monoWt_add, ih e₁ he₁, polyHomog_asanumaG0_homog k p e₂ he₂]; ring
      · exact absurd rfl hne2
  by_cases hle : m * W0 ≤ d
  · refine ⟨polyHomog p (d - m * W0) r, ?_⟩
    ext e
    rw [polyHomog_coeff, coeff_mul_poly2, coeff_mul_poly2]
    by_cases he : monoWt p e = d
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]
      refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
      have hsub : (polyHomog p (d - m * W0) r).support ⊆ r.support := by
        intro e₂ he₂
        have hne := Finsupp.mem_support_iff.mp he₂
        rw [polyHomog_coeff] at hne
        split_ifs at hne
        · exact Finsupp.mem_support_iff.mpr hne
        · exact absurd rfl hne
      symm
      rw [Finset.sum_subset hsub (fun e₂ _ hnot ↦ by
        split_ifs <;> simp [Finsupp.notMem_support_iff.mp hnot])]
      refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      split_ifs with hadd
      · have hw1 : monoWt p e₁ = m * W0 := hG0_homog m e₁ he₁
        have hw2 : monoWt p e₂ = d - m * W0 := by
          have : monoWt p e₁ + monoWt p e₂ = d := by rw [← monoWt_add, hadd, he]
          omega
        rw [polyHomog_coeff, ite_eq_left_iff.mpr fun h ↦ absurd hw2 h]
      · rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he]
      symm
      refine Finset.sum_eq_zero fun e₁ he₁ ↦ Finset.sum_eq_zero fun e₂ he₂ ↦ ?_
      split_ifs with hadd
      · exfalso
        have hne2 := Finsupp.mem_support_iff.mp he₂
        rw [polyHomog_coeff] at hne2
        have hw2 : monoWt p e₂ = d - m * W0 := by
          by_contra h; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at hne2; exact hne2 rfl
        have hw1 : monoWt p e₁ = m * W0 := hG0_homog m e₁ he₁
        exact he (by rw [← hadd, monoWt_add, hw1, hw2]; omega)
      · rfl
  · refine ⟨0, ?_⟩
    rw [mul_zero]
    ext e
    rw [polyHomog_coeff]
    split_ifs with he
    · rw [coeff_mul_poly2]
      refine Finset.sum_eq_zero fun e₁ he₁ ↦ Finset.sum_eq_zero fun e₂ _ ↦ ?_
      split_ifs with hadd
      · exfalso
        have hw1 : monoWt p e₁ = m * W0 := hG0_homog m e₁ he₁
        have : monoWt p e₁ + monoWt p e₂ = d := by rw [← monoWt_add, hadd, he]
        omega
      · rfl
    · rfl

/-- If `HasPolyWtBound p (F ^ m * q) d`, then `G₀ ^ m ∣ polyHomog p d (F ^ m * q)` AND
`HasPolyWtBound p q (d - m * p²(p+1))` (in fact `m * p²(p+1) + monoWt e ≤ d` for all `e ∈ q.support`). -/
private theorem polyHomog_F_pow_mul {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime]
    (m d : ℕ) (q : Poly2 k) (hb : HasPolyWtBound p (asanumaF k p ^ m * q) d) :
    (∀ e ∈ q.support, m * (p ^ 2 * (p + 1)) + monoWt p e ≤ d) ∧
    asanumaG0 k p ^ m ∣ polyHomog p d (asanumaF k p ^ m * q) := by
  classical
  set W0 := p ^ 2 * (p + 1)
  have hFm := polyHomog_pow_of_bound (polyHomog_asanumaF k p).1 m
  rw [(polyHomog_asanumaF k p).2] at hFm
  by_cases hq0 : q = 0
  · subst hq0; simp [polyHomog_zero]
  · have hq_sup : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq0
    set wq := (q.support.image (monoWt p)).max' (hq_sup.image _)
    have hq_bnd : HasPolyWtBound p q wq := fun e he ↦ by
      exact_mod_cast Finset.le_max' _ _ (Finset.mem_image_of_mem _ he)
    have hq_top_ne : polyHomog p wq q ≠ 0 := by
      obtain ⟨e₀, he₀, hwe₀⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hq_sup.image (monoWt p)))
      intro h0
      have hc := congrArg (fun P : Poly2 k ↦ P.coeff e₀) h0
      rw [polyHomog_coeff, ite_eq_left_iff.mpr fun h ↦ absurd hwe₀ h] at hc
      exact Finsupp.mem_support_iff.mp he₀ (by simpa using hc)
    have hG0m_ne : asanumaG0 k p ^ m ≠ 0 := pow_ne_zero m (asanumaG0_ne_zero k p)
    have hprod_ne : polyHomog p (m * W0 + wq) (asanumaF k p ^ m * q) ≠ 0 := by
      rw [polyHomog_mul_of_bound hFm.1 hq_bnd, hFm.2]
      exact mul_ne_zero hG0m_ne hq_top_ne
    have hle : m * W0 + wq ≤ d := by
      have hne_sup : (polyHomog p (m * W0 + wq) (asanumaF k p ^ m * q)).support.Nonempty :=
        MvPolynomial.support_nonempty.mpr hprod_ne
      obtain ⟨e, he⟩ := hne_sup
      have hc := Finsupp.mem_support_iff.mp he
      rw [polyHomog_coeff] at hc
      have hwe : monoWt p e = m * W0 + wq := by
        by_contra h; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at hc; exact hc rfl
      have hmem : e ∈ (asanumaF k p ^ m * q).support := by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hwe h] at hc; exact Finsupp.mem_support_iff.mpr hc
      have hbd : (monoWt p e : ℚ) ≤ (d : ℚ) := hb e hmem
      rw [hwe] at hbd
      exact_mod_cast hbd
    refine ⟨fun e he ↦ ?_, ?_⟩
    · have : monoWt p e ≤ wq := Finset.le_max' _ _ (Finset.mem_image_of_mem _ he)
      omega
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [polyHomog_mul_of_bound hFm.1 hq_bnd, hFm.2]
        exact dvd_mul_right _ _
      · have hzero : polyHomog p d (asanumaF k p ^ m * q) = 0 := by
          ext e
          rw [polyHomog_coeff]
          split_ifs with he
          · by_contra hne
            have hbd := hasPolyWtBound_mul hFm.1 hq_bnd e (Finsupp.mem_support_iff.mpr hne)
            have hle' : d ≤ m * (p ^ 2 * (p + 1)) + wq := by
              rw [he] at hbd
              have : (d : ℚ) ≤ ((m * (p ^ 2 * (p + 1)) + wq : ℕ) : ℚ) := by
                push_cast at hbd ⊢; linarith
              exact_mod_cast this
            simp only [W0] at hlt
            omega
          · rfl
        rw [hzero]
        exact dvd_zero _

/-- Predicate: every Laurent coefficient of `b ∈ AsanumaSubalg k G` has `monoWt p ≤ W`. -/
private def HasDeg2Bound {k : Type*} [CommRing k] (p : ℕ) {G : Poly2 k}
    (b : AsanumaSubalg k G) (W : ℚ) : Prop :=
  ∀ n : ℤ, HasPolyWtBound p (b.1.coeff n) W

private theorem hasDeg2Bound_zero {k : Type*} [CommRing k] (p : ℕ) {G : Poly2 k} (W : ℚ) :
    HasDeg2Bound p (0 : AsanumaSubalg k G) W := fun _ ↦ hasPolyWtBound_zero p W

private theorem hasDeg2Bound_add {k : Type*} [CommRing k] {p : ℕ} {G : Poly2 k}
    {a b : AsanumaSubalg k G} {W : ℚ}
    (ha : HasDeg2Bound p a W) (hb : HasDeg2Bound p b W) : HasDeg2Bound p (a + b) W := by
  intro n
  change HasPolyWtBound p ((a.1 + b.1).coeff n) W
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact hasPolyWtBound_add (ha n) (hb n)

private theorem hasDeg2Bound_mul {k : Type*} [CommRing k] {p : ℕ} {G : Poly2 k}
    {a b : AsanumaSubalg k G} {W₁ W₂ : ℚ}
    (ha : HasDeg2Bound p a W₁) (hb : HasDeg2Bound p b W₂) : HasDeg2Bound p (a * b) (W₁ + W₂) := by
  intro n
  change HasPolyWtBound p ((a.1 * b.1).coeff n) (W₁ + W₂)
  rw [coeff_mul_ambL]
  have hsum : ∀ (s : Finset ℤ) (f : ℤ → Poly2 k),
      (∀ x ∈ s, HasPolyWtBound p (f x) (W₁ + W₂)) → HasPolyWtBound p (∑ x ∈ s, f x) (W₁ + W₂) := by
    classical
    intro s f hf
    induction s using Finset.induction with
    | empty => simpa using hasPolyWtBound_zero p (W₁ + W₂)
    | @insert x t hx ih =>
      rw [Finset.sum_insert hx]
      exact hasPolyWtBound_add (hf x (Finset.mem_insert_self x t))
        (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))
  refine hsum _ _ fun m₁ _ ↦ hsum _ _ fun m₂ _ ↦ ?_
  split_ifs
  · exact hasPolyWtBound_mul (ha m₁) (hb m₂)
  · exact hasPolyWtBound_zero p (W₁ + W₂)

private theorem hasDeg2Bound_sum {k α : Type*} [CommRing k] {p : ℕ} {G : Poly2 k}
    (s : Finset α) (f : α → AsanumaSubalg k G) (W : ℚ)
    (hf : ∀ x ∈ s, HasDeg2Bound p (f x) W) : HasDeg2Bound p (∑ x ∈ s, f x) W := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasDeg2Bound_zero p W
  | @insert x t hx ih =>
    rw [Finset.sum_insert hx]
    exact hasDeg2Bound_add (hf x (Finset.mem_insert_self x t))
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

/-- Weight-`d` graded part of `c ∈ C = AsanumaSubalg k (asanumaG0 k p)`. -/
private noncomputable def homogPartC {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime]
    (d : ℕ) (c : AsanumaSubalg k (asanumaG0 k p)) : AsanumaSubalg k (asanumaG0 k p) :=
  ⟨AddMonoidAlgebra.ofCoeff
    (Finsupp.onFinset c.1.coeff.support (fun n ↦ polyHomog p d (c.1.coeff n)) (fun n hn ↦ by
      by_contra hnot
      exact hn (by rw [Finsupp.notMem_support_iff.mp hnot, polyHomog_zero]))), by
    rw [mem_asanuma_iff]
    intro n
    change asanumaG0 k p ^ negHalfCeil n ∣ polyHomog p d (c.1.coeff n)
    exact polyHomog_dvd_G0_pow p (negHalfCeil n) d ((mem_asanuma_iff k _ c.1).mp c.2 n)⟩

private theorem homogPartC_coeff {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime]
    (d : ℕ) (c : AsanumaSubalg k (asanumaG0 k p)) (n : ℤ) :
    (homogPartC p d c).1.coeff n = polyHomog p d (c.1.coeff n) := rfl

/-- Project `b ∈ B = AsanumaSubalg k F` with `HasDeg2Bound p b d` to its top weight-`d` part in
`C = AsanumaSubalg k G₀`. -/
private noncomputable def gr2 {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime]
    (d : ℕ) (b : AsanumaSubalg k (asanumaF k p)) (hb : HasDeg2Bound p b d) :
    AsanumaSubalg k (asanumaG0 k p) :=
  ⟨AddMonoidAlgebra.ofCoeff
    (Finsupp.onFinset b.1.coeff.support (fun n ↦ polyHomog p d (b.1.coeff n)) (fun n hn ↦ by
      by_contra hnot
      exact hn (by rw [Finsupp.notMem_support_iff.mp hnot, polyHomog_zero]))), by
    rw [mem_asanuma_iff]
    intro n
    change asanumaG0 k p ^ negHalfCeil n ∣ polyHomog p d (b.1.coeff n)
    obtain ⟨q, hq⟩ := (mem_asanuma_iff k _ b.1).mp b.2 n
    rw [hq]
    exact (polyHomog_F_pow_mul p (negHalfCeil n) d q (hq ▸ hb n)).2⟩

private theorem gr2_coeff {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime]
    (d : ℕ) (b : AsanumaSubalg k (asanumaF k p)) (hb : HasDeg2Bound p b d) (n : ℤ) :
    (gr2 p d b hb).1.coeff n = polyHomog p d (b.1.coeff n) := rfl

private theorem gr2_add {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime]
    (d : ℕ) {a b : AsanumaSubalg k (asanumaF k p)}
    (ha : HasDeg2Bound p a d) (hb : HasDeg2Bound p b d) :
    gr2 p d (a + b) (hasDeg2Bound_add ha hb) = gr2 p d a ha + gr2 p d b hb := by
  apply Subtype.ext; apply LaurentPolynomial.ext; intro n
  simp only [gr2_coeff, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    polyHomog_add]

private theorem gr2_mul {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime]
    {d₁ d₂ : ℕ} {a b : AsanumaSubalg k (asanumaF k p)}
    (ha : HasDeg2Bound p a d₁) (hb : HasDeg2Bound p b d₂) :
    gr2 p (d₁ + d₂) (a * b) (by simpa [Nat.cast_add] using hasDeg2Bound_mul ha hb) =
      gr2 p d₁ a ha * gr2 p d₂ b hb := by
  classical
  apply Subtype.ext; apply LaurentPolynomial.ext; intro n
  rw [gr2_coeff]
  change polyHomog p (d₁ + d₂) ((a.1 * b.1).coeff n) = ((gr2 p d₁ a ha).1 * (gr2 p d₂ b hb).1).coeff n
  rw [coeff_mul_ambL, coeff_mul_ambL]
  have hph_sum : ∀ (s : Finset ℤ) (f : ℤ → Poly2 k),
      polyHomog p (d₁ + d₂) (∑ x ∈ s, f x) = ∑ x ∈ s, polyHomog p (d₁ + d₂) (f x) := by
    intro s f
    induction s using Finset.induction with
    | empty => simp [polyHomog_zero]
    | @insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, polyHomog_add, ih]
  rw [hph_sum]
  have hsub1 : (gr2 p d₁ a ha).1.coeff.support ⊆ a.1.coeff.support := by
    intro m hm
    by_contra hnot
    exact Finsupp.mem_support_iff.mp hm (by rw [gr2_coeff, Finsupp.notMem_support_iff.mp hnot, polyHomog_zero])
  have hsub2 : (gr2 p d₂ b hb).1.coeff.support ⊆ b.1.coeff.support := by
    intro m hm
    by_contra hnot
    exact Finsupp.mem_support_iff.mp hm (by rw [gr2_coeff, Finsupp.notMem_support_iff.mp hnot, polyHomog_zero])
  symm
  rw [Finset.sum_subset hsub1 (fun m₁ _ hnot ↦ Finset.sum_eq_zero fun m₂ _ ↦ by
    split_ifs <;> simp [Finsupp.notMem_support_iff.mp hnot])]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [hph_sum]
  rw [Finset.sum_subset hsub2 (fun m₂ _ hnot ↦ by
    split_ifs <;> simp [Finsupp.notMem_support_iff.mp hnot])]
  refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
  split_ifs
  · rw [gr2_coeff, gr2_coeff, polyHomog_mul_of_bound (ha m₁) (hb m₂)]
  · rw [polyHomog_zero]

/-- **Homogenization 2** (`B → C`): from any nontrivial exponential map `φ` on
`B = AsanumaSubalg k (asanumaF k p)` fixing `y_B`, construct a nontrivial exponential map `ψ` on
`C = AsanumaSubalg k (asanumaG0 k p)` fixing `y_C`. -/
private theorem homog2_expMap {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime]
    {φ : AsanumaSubalg k (asanumaF k p) →ₐ[k] (AsanumaSubalg k (asanumaF k p))[X]}
    (hφ : IsExpMap k (AsanumaSubalg k (asanumaF k p)) φ) (hnt : IsNontrivialExpMap φ)
    (hy : ⟨ly k (asanumaF k p), Algebra.subset_adjoin (by simp)⟩ ∈ expInvariants φ) :
    ∃ ψ : AsanumaSubalg k (asanumaG0 k p) →ₐ[k] (AsanumaSubalg k (asanumaG0 k p))[X],
      IsExpMap k (AsanumaSubalg k (asanumaG0 k p)) ψ ∧
      IsNontrivialExpMap ψ ∧
      ⟨ly k (asanumaG0 k p), Algebra.subset_adjoin (by simp)⟩ ∈ expInvariants ψ := by
  classical
  let F := asanumaF k p
  let G0 := asanumaG0 k p
  let B := AsanumaSubalg k F
  let C := AsanumaSubalg k G0
  have hF0 : F ≠ 0 := asanumaF_ne_zero k p
  have hG0 : G0 ≠ 0 := asanumaG0_ne_zero k p
  set W0 := p ^ 2 * (p + 1)
  let bx : B := ⟨lx k, Algebra.subset_adjoin (by simp)⟩
  let by_ : B := ⟨ly k F, Algebra.subset_adjoin (by simp)⟩
  let bz : B := ⟨lz k, Algebra.subset_adjoin (by simp)⟩
  let bt : B := ⟨lt k, Algebra.subset_adjoin (by simp)⟩
  -- Collect slopes `(monoWt e - d_g) / j` over the 4 generators `(bx, 0)`, `(by_, W0)`, `(bz, p+1)`, `(bt, p)`
  let slopesOf (g : B) (dg : ℕ) : Finset ℚ :=
    ((φ g).support.filter (fun j ↦ 0 < j)).biUnion fun j ↦
      (((φ g).coeff j).1.coeff.support).biUnion fun n ↦
        ((((φ g).coeff j).1.coeff n).support).image fun e ↦
          ((monoWt p e : ℚ) - (dg : ℚ)) / (j : ℚ)
  let S_slopes : Finset ℚ :=
    slopesOf bx 0 ∪ slopesOf by_ W0 ∪ slopesOf bz (p + 1) ∪ slopesOf bt p
  have hS_ne : S_slopes.Nonempty := by
    have hgen_nt : φ bx ≠ Polynomial.C bx ∨ φ by_ ≠ Polynomial.C by_ ∨
        φ bz ≠ Polynomial.C bz ∨ φ bt ≠ Polynomial.C bt := by
      by_contra hall; push Not at hall
      rcases hall with ⟨h1, h2, h3, h4⟩
      have heq : φ = Polynomial.CAlgHom (R := k) (A := B) := asanuma_hom_ext h1 h2 h3 h4
      obtain ⟨r, hr⟩ := hnt
      exact hr (AlgHom.congr_fun heq r)
    have hne_of : ∀ (g : B) (dg : ℕ), φ g ≠ Polynomial.C g → (slopesOf g dg).Nonempty := by
      intro g dg hg
      have hexj : ∃ j : ℕ, 0 < j ∧ (φ g).coeff j ≠ 0 := by
        by_contra hall; push Not at hall
        apply hg; apply Polynomial.ext; intro j
        cases j with
        | zero => rw [hφ.coeff_zero, Polynomial.coeff_C_zero]
        | succ j => rw [Polynomial.coeff_C_succ]; exact hall (j + 1) (Nat.succ_pos j)
      obtain ⟨j, hjpos, hgj⟩ := hexj
      have hnsup : (((φ g).coeff j).1.coeff.support).Nonempty := by
        rw [Finsupp.support_nonempty_iff]
        intro h0; apply hgj; apply Subtype.ext; apply LaurentPolynomial.ext; intro m
        simpa using congrFun (congrArg DFunLike.coe h0) m
      obtain ⟨n, hn⟩ := hnsup
      have hesup : ((((φ g).coeff j).1.coeff n).support).Nonempty :=
        MvPolynomial.support_nonempty.mpr (Finsupp.mem_support_iff.mp hn)
      obtain ⟨e, he⟩ := hesup
      refine ⟨((monoWt p e : ℚ) - (dg : ℚ)) / (j : ℚ), ?_⟩
      simp only [slopesOf, Finset.mem_biUnion, Finset.mem_filter, Polynomial.mem_support_iff,
        Finset.mem_image]
      exact ⟨j, ⟨hgj, hjpos⟩, n, hn, e, he, rfl⟩
    rcases hgen_nt with h | h | h | h
    · exact (hne_of bx 0 h).mono (by intro x hx; simp [S_slopes, hx])
    · exact (hne_of by_ W0 h).mono (by intro x hx; simp [S_slopes, hx])
    · exact (hne_of bz (p + 1) h).mono (by intro x hx; simp [S_slopes, hx])
    · exact (hne_of bt p h).mono (by intro x hx; simp [S_slopes, hx])
  let w : ℚ := S_slopes.max' hS_ne
  have hw_mem : w ∈ S_slopes := Finset.max'_mem S_slopes hS_ne
  -- Generator degree bounds
  have hgen_bnd : ∀ (g : B) (dg : ℕ), slopesOf g dg ⊆ S_slopes → HasDeg2Bound p g dg →
      ∀ j : ℕ, HasDeg2Bound p ((φ g).coeff j) ((dg : ℚ) + w * (j : ℚ)) := by
    intro g dg hsub hg0 j n e he
    cases j with
    | zero => rw [hφ.coeff_zero] at he; simpa using hg0 n e he
    | succ j =>
      have hjpos : (0 : ℚ) < ((j + 1 : ℕ) : ℚ) := by positivity
      have hn : n ∈ ((φ g).coeff (j + 1)).1.coeff.support :=
        Finsupp.mem_support_iff.mpr fun h0 ↦ by rw [h0] at he; simp at he
      have hgj : (φ g).coeff (j + 1) ≠ 0 := fun h0 ↦ by rw [h0] at hn; simp at hn
      have hmem : ((monoWt p e : ℚ) - (dg : ℚ)) / ((j + 1 : ℕ) : ℚ) ∈ slopesOf g dg := by
        simp only [slopesOf, Finset.mem_biUnion, Finset.mem_filter, Polynomial.mem_support_iff,
          Finset.mem_image]
        exact ⟨j + 1, ⟨hgj, Nat.succ_pos j⟩, n, hn, e, he, rfl⟩
      have hle : ((monoWt p e : ℚ) - (dg : ℚ)) / ((j + 1 : ℕ) : ℚ) ≤ w :=
        Finset.le_max' S_slopes _ (hsub hmem)
      have hmul := (div_le_iff₀ hjpos).mp hle
      linarith
  have hbx0 : HasDeg2Bound p bx ((0 : ℕ) : ℚ) := fun n e he ↦ by
    change e ∈ ((lx k).coeff n).support at he
    simp only [lx, LaurentPolynomial.T_apply] at he
    split_ifs at he with h
    · have h1 : (1 : Poly2 k) = MvPolynomial.monomial 0 1 := by simp
      rw [h1] at he
      have hne := Finsupp.mem_support_iff.mp he
      rw [MvPolynomial.coeff_monomial] at hne
      by_cases h0 : (0 : Fin 2 →₀ ℕ) = e
      · subst h0; simp [monoWt]
      · exact absurd (ite_eq_right_iff.mpr fun h' ↦ absurd h' h0) hne
    · simp at he
  have hby0 : HasDeg2Bound p by_ (W0 : ℚ) := fun n e he ↦ by
    change e ∈ ((ly k F).coeff n).support at he
    rw [ly, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at he
    split_ifs at he with h
    · exact (polyHomog_asanumaF k p).1 e he
    · simp at he
  have hbz0 : HasDeg2Bound p bz (((p + 1 : ℕ) : ℚ)) := fun n e he ↦ by
    change e ∈ ((lz k).coeff n).support at he
    simp only [lz, LaurentPolynomial.C_apply] at he
    split_ifs at he with h
    · have hX : (MvPolynomial.X 0 : Poly2 k) = MvPolynomial.monomial (Finsupp.single 0 1) 1 := by
        rw [← pow_one (MvPolynomial.X 0), MvPolynomial.X_pow_eq_monomial]
      rw [hX] at he
      have hne := Finsupp.mem_support_iff.mp he
      rw [MvPolynomial.coeff_monomial] at hne
      by_cases h0 : Finsupp.single (0 : Fin 2) 1 = e
      · subst h0; simp [monoWt]
      · exact absurd (ite_eq_right_iff.mpr fun h' ↦ absurd h' h0) hne
    · simp at he
  have hbt0 : HasDeg2Bound p bt (p : ℚ) := fun n e he ↦ by
    change e ∈ ((lt k).coeff n).support at he
    simp only [lt, LaurentPolynomial.C_apply] at he
    split_ifs at he with h
    · have hX : (MvPolynomial.X 1 : Poly2 k) = MvPolynomial.monomial (Finsupp.single 1 1) 1 := by
        rw [← pow_one (MvPolynomial.X 1), MvPolynomial.X_pow_eq_monomial]
      rw [hX] at he
      have hne := Finsupp.mem_support_iff.mp he
      rw [MvPolynomial.coeff_monomial] at hne
      by_cases h0 : Finsupp.single (1 : Fin 2) 1 = e
      · subst h0; simp [monoWt]
      · exact absurd (ite_eq_right_iff.mpr fun h' ↦ absurd h' h0) hne
    · simp at he
  have hbx_bnd := hgen_bnd bx 0 (by intro x hx; simp [S_slopes, hx]) hbx0
  have hby_bnd := hgen_bnd by_ W0 (by intro x hx; simp [S_slopes, hx]) hby0
  have hbz_bnd := hgen_bnd bz (p + 1) (by intro x hx; simp [S_slopes, hx]) hbz0
  have hbt_bnd := hgen_bnd bt p (by intro x hx; simp [S_slopes, hx]) hbt0
  -- Product and power closure of `HasDeg2Bound ((φ u).coeff j) (d + w * j)`
  have hmul_bnd : ∀ {u v : B} {d₁ d₂ : ℕ},
      (∀ j, HasDeg2Bound p ((φ u).coeff j) ((d₁ : ℚ) + w * (j : ℚ))) →
      (∀ j, HasDeg2Bound p ((φ v).coeff j) ((d₂ : ℚ) + w * (j : ℚ))) →
      ∀ j, HasDeg2Bound p ((φ (u * v)).coeff j) (((d₁ + d₂ : ℕ) : ℚ) + w * (j : ℚ)) := by
    intro u v d₁ d₂ hu hv j
    rw [map_mul, Polynomial.coeff_mul]
    refine hasDeg2Bound_sum _ _ _ fun q hq ↦ ?_
    have hadd : q.1 + q.2 = j := Finset.mem_antidiagonal.mp hq
    have h1 := hasDeg2Bound_mul (hu q.1) (hv q.2)
    have heq : ((d₁ : ℚ) + w * (q.1 : ℚ)) + ((d₂ : ℚ) + w * (q.2 : ℚ)) =
        ((d₁ + d₂ : ℕ) : ℚ) + w * (j : ℚ) := by rw [← hadd]; push_cast; ring
    rwa [heq] at h1
  have hpow_bnd : ∀ {u : B} {d : ℕ},
      (∀ j, HasDeg2Bound p ((φ u).coeff j) ((d : ℚ) + w * (j : ℚ))) →
      ∀ (m j : ℕ), HasDeg2Bound p ((φ (u ^ m)).coeff j) (((m * d : ℕ) : ℚ) + w * (j : ℚ)) := by
    intro u d hu m
    induction m with
    | zero =>
      intro j
      rw [pow_zero, map_one]
      cases j with
      | zero =>
        rw [Polynomial.coeff_one_zero]
        intro n e he
        change e ∈ ((LaurentPolynomial.C (1 : Poly2 k)).coeff n).support at he
        rw [LaurentPolynomial.C_apply] at he
        split_ifs at he with h
        · have h1 : (1 : Poly2 k) = MvPolynomial.monomial 0 1 := by simp
          rw [h1] at he
          have hne := Finsupp.mem_support_iff.mp he
          rw [MvPolynomial.coeff_monomial] at hne
          by_cases h0 : (0 : Fin 2 →₀ ℕ) = e
          · subst h0; simp [monoWt]
          · exact absurd (ite_eq_right_iff.mpr fun h' ↦ absurd h' h0) hne
        · simp at he
      | succ j =>
        rw [Polynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero j)]
        exact hasDeg2Bound_zero p _
    | succ m ih =>
      intro j
      rw [pow_succ]
      have h := hmul_bnd ih hu j
      have heq : (((m * d + d : ℕ) : ℚ)) = (((m + 1) * d : ℕ) : ℚ) := by push_cast; ring
      rwa [heq] at h
  -- Key no-cancellation theorem: EVERY `b ∈ B` with `HasDeg2Bound p b d` satisfies
  -- `HasDeg2Bound p ((φ b).coeff j) (d + w * j)`!
  have hmain_bnd : ∀ (b : B) (d : ℕ), HasDeg2Bound p b d →
      ∀ j : ℕ, HasDeg2Bound p ((φ b).coeff j) ((d : ℚ) + w * (j : ℚ)) := by
    intro b d hb j
    rw [← sum_homogPart1 b, map_sum, Polynomial.finsetSum_coeff]
    refine hasDeg2Bound_sum _ _ _ fun n _ ↦ ?_
    obtain ⟨q, hq⟩ := (mem_asanuma_iff k F b.1).mp b.2 n
    set m := negHalfCeil n
    have hq_mono : ∀ e ∈ q.support, m * W0 + monoWt p e ≤ d :=
      (polyHomog_F_pow_mul p m d q (hq ▸ hb n)).1
    -- Expand `q = ∑ e ∈ q.support, C (q.coeff e) * Z^(e 0) * T^(e 1)`
    have hq_sum : q = ∑ e ∈ q.support, MvPolynomial.monomial e (q.coeff e) :=
      MvPolynomial.as_sum q
    have hmono_bnd : ∀ (e : Fin 2 →₀ ℕ) (c : k),
        ∀ t : ℕ, HasDeg2Bound p ((φ ⟨LaurentPolynomial.C (MvPolynomial.monomial e c),
            mem_asanuma_C k F _⟩).coeff t) ((monoWt p e : ℚ) + w * (t : ℚ)) := by
      intro e c
      have hmeq : (⟨LaurentPolynomial.C (MvPolynomial.monomial e c), mem_asanuma_C k F _⟩ : B) =
          algebraMap k B c * (bz ^ (e 0) * bt ^ (e 1)) := by
        apply Subtype.ext
        have hmon : MvPolynomial.monomial e c =
            MvPolynomial.C c * (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two]
        change LaurentPolynomial.C (MvPolynomial.monomial e c) =
          algebraMap k (AmbL k) c * ((lz k) ^ e 0 * (lt k) ^ e 1)
        rw [hmon, algebraMap_ambL, lz, lt, map_mul, map_mul, map_pow, map_pow]
      rw [hmeq]
      have hc_bnd : ∀ t : ℕ, HasDeg2Bound p ((φ (algebraMap k B c)).coeff t)
          (((0 : ℕ) : ℚ) + w * (t : ℚ)) := by
        intro t
        rw [AlgHom.commutes]
        cases t with
        | zero =>
          have h0 : (algebraMap k B[X] c).coeff 0 = algebraMap k B c := Polynomial.coeff_C_zero
          rw [h0]
          intro n' e' he'
          change e' ∈ ((LaurentPolynomial.C (MvPolynomial.C c)).coeff n').support at he'
          rw [LaurentPolynomial.C_apply] at he'
          split_ifs at he' with h
          · have hC : MvPolynomial.C c = MvPolynomial.monomial (0 : Fin 2 →₀ ℕ) c := rfl
            rw [hC] at he'
            have hne := Finsupp.mem_support_iff.mp he'
            rw [MvPolynomial.coeff_monomial] at hne
            by_cases h0' : (0 : Fin 2 →₀ ℕ) = e'
            · subst h0'; simp [monoWt]
            · exact absurd (ite_eq_right_iff.mpr fun h' ↦ absurd h' h0') hne
          · simp at he'
        | succ t =>
          have h0 : (algebraMap k B[X] c).coeff (t + 1) = 0 := Polynomial.coeff_C_succ
          rw [h0]
          exact hasDeg2Bound_zero p _
      have hzt := hmul_bnd (hpow_bnd hbz_bnd (e 0)) (hpow_bnd hbt_bnd (e 1))
      have hall := hmul_bnd hc_bnd hzt
      intro t
      have heq : (((0 + (e 0 * (p + 1) + e 1 * p) : ℕ) : ℚ)) = (monoWt p e : ℚ) := by
        simp only [monoWt]; push_cast; ring
      have h := hall t
      rwa [heq] at h
    -- Split `n < 0` vs `0 ≤ n` to express `homogPart1 n b` as sum of generator monomials
    by_cases hn : n < 0
    · have hpar : n = -2 * (m : ℤ) ∨ n = 1 + -2 * (m : ℤ) := by
        simp only [m, negHalfCeil, hn, ↓reduceIte]; omega
      rcases hpar with h1 | h1
      · have heq : homogPart1 n b = ∑ e ∈ q.support,
            ⟨LaurentPolynomial.C (MvPolynomial.monomial e (q.coeff e)), mem_asanuma_C k F _⟩ *
              by_ ^ m := by
          apply Subtype.ext
          change (homogPart1 n b).1 = B.val (∑ e ∈ q.support, _)
          rw [map_sum]
          change LaurentPolynomial.C (b.1.coeff n) * LaurentPolynomial.T n =
            ∑ e ∈ q.support, LaurentPolynomial.C (MvPolynomial.monomial e (q.coeff e)) * (ly k F) ^ m
          rw [← Finset.sum_mul, ← map_sum, ← hq_sum, hq, map_mul, ly, mul_pow,
            LaurentPolynomial.T_pow, map_pow, h1]
          have : (m : ℤ) * (-2) = -2 * (m : ℤ) := by ring
          rw [this]; ring
        rw [heq, map_sum, Polynomial.finsetSum_coeff]
        refine hasDeg2Bound_sum _ _ _ fun e he ↦ ?_
        have h := hmul_bnd (hmono_bnd e (q.coeff e)) (hpow_bnd hby_bnd m) j
        have hle : ((monoWt p e + m * W0 : ℕ) : ℚ) ≤ (d : ℚ) := by
          have := hq_mono e he; exact_mod_cast (by omega : monoWt p e + m * W0 ≤ d)
        intro n' e' he'
        linarith [h n' e' he']
      · have heq : homogPart1 n b = ∑ e ∈ q.support,
            ⟨LaurentPolynomial.C (MvPolynomial.monomial e (q.coeff e)), mem_asanuma_C k F _⟩ *
              bx * by_ ^ m := by
          apply Subtype.ext
          change (homogPart1 n b).1 = B.val (∑ e ∈ q.support, _)
          rw [map_sum]
          change LaurentPolynomial.C (b.1.coeff n) * LaurentPolynomial.T n =
            ∑ e ∈ q.support,
              LaurentPolynomial.C (MvPolynomial.monomial e (q.coeff e)) * lx k * (ly k F) ^ m
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, ← hq_sum, hq, map_mul, lx, ly,
            mul_pow, LaurentPolynomial.T_pow, map_pow, h1, LaurentPolynomial.T_add]
          have : (m : ℤ) * (-2) = -2 * (m : ℤ) := by ring
          rw [this]; ring
        rw [heq, map_sum, Polynomial.finsetSum_coeff]
        refine hasDeg2Bound_sum _ _ _ fun e he ↦ ?_
        have h1' := hmul_bnd (hmono_bnd e (q.coeff e)) hbx_bnd
        have h := hmul_bnd h1' (hpow_bnd hby_bnd m) j
        have hle : (((monoWt p e + 0) + m * W0 : ℕ) : ℚ) ≤ (d : ℚ) := by
          have := hq_mono e he; exact_mod_cast (by omega : monoWt p e + 0 + m * W0 ≤ d)
        intro n' e' he'
        linarith [h n' e' he']
    · have hn0 : 0 ≤ n := not_lt.mp hn
      have hm0 : m = 0 := by simp [m, negHalfCeil, hn]
      have hqeq : b.1.coeff n = q := by simpa [hm0] using hq
      have heq : homogPart1 n b = ∑ e ∈ q.support,
          ⟨LaurentPolynomial.C (MvPolynomial.monomial e (q.coeff e)), mem_asanuma_C k F _⟩ *
            bx ^ n.toNat := by
        apply Subtype.ext
        change (homogPart1 n b).1 = B.val (∑ e ∈ q.support, _)
        rw [map_sum]
        change LaurentPolynomial.C (b.1.coeff n) * LaurentPolynomial.T n =
          ∑ e ∈ q.support, LaurentPolynomial.C (MvPolynomial.monomial e (q.coeff e)) * (lx k) ^ n.toNat
        rw [← Finset.sum_mul, ← map_sum, ← hq_sum, ← hqeq, lx, LaurentPolynomial.T_pow, mul_one,
          Int.toNat_of_nonneg hn0]
      rw [heq, map_sum, Polynomial.finsetSum_coeff]
      refine hasDeg2Bound_sum _ _ _ fun e he ↦ ?_
      have h := hmul_bnd (hmono_bnd e (q.coeff e)) (hpow_bnd hbx_bnd n.toNat) j
      have hle : ((monoWt p e + n.toNat * 0 : ℕ) : ℚ) ≤ (d : ℚ) := by
        have := hq_mono e he; simp only [hm0, zero_mul, zero_add] at this
        exact_mod_cast (by omega : monoWt p e + n.toNat * 0 ≤ d)
      intro n' e' he'
      linarith [h n' e' he']
  -- Strict-bound corollary: if `HasDeg2Bound p b d` and `gr2 p d b hb = 0`, then `HasDeg2Bound p ((φ b).coeff j) (d - 1 + w * j)`
  -- (so `polyHomog p m = 0` whenever `m = d + w * j`)!
  have hzero_of_gr2_zero : ∀ (b : B) (d : ℕ) (hb : HasDeg2Bound p b d),
      gr2 p d b hb = 0 → ∀ (j m : ℕ) (hm : (m : ℚ) = (d : ℚ) + w * (j : ℚ)),
      gr2 p m ((φ b).coeff j) (by rw [hm]; exact hmain_bnd b d hb j) = 0 := by
    intro b d hb hgr0 j m hm
    cases d with
    | zero =>
      -- If `d = 0` and `gr2 0 b = 0`, then `b = 0`!
      have hb0 : b = 0 := by
        apply Subtype.ext; apply LaurentPolynomial.ext; intro n
        ext e
        by_cases hwe : monoWt p e = 0
        · have h := congrArg (fun u : C ↦ (u.1.coeff n).coeff e) hgr0
          rw [gr2_coeff, polyHomog_coeff, ite_eq_left_iff.mpr fun h ↦ absurd hwe h] at h
          simpa using h
        · by_contra hne
          have hbd : (monoWt p e : ℚ) ≤ 0 := hb n e (Finsupp.mem_support_iff.mpr hne)
          have : monoWt p e = 0 := by exact_mod_cast le_antisymm hbd (by positivity)
          exact hwe this
      subst hb0
      apply Subtype.ext; apply LaurentPolynomial.ext; intro n
      rw [gr2_coeff, map_zero, Polynomial.coeff_zero]; simp [polyHomog_zero]
    | succ d' =>
      have hb' : HasDeg2Bound p b d' := fun n e he ↦ by
        have hle : monoWt p e ≤ d' + 1 := by exact_mod_cast hb n e he
        have hne : monoWt p e ≠ d' + 1 := by
          intro heq
          have h := congrArg (fun u : C ↦ (u.1.coeff n).coeff e) hgr0
          rw [gr2_coeff, polyHomog_coeff, ite_eq_left_iff.mpr fun h ↦ absurd heq h] at h
          exact Finsupp.mem_support_iff.mp he (by simpa using h)
        exact_mod_cast (by omega : monoWt p e ≤ d')
      have hbd' := hmain_bnd b d' hb' j
      apply Subtype.ext; apply LaurentPolynomial.ext; intro n
      rw [gr2_coeff]
      ext e
      rw [polyHomog_coeff]
      split_ifs with hme
      · by_contra hne
        have h1 := hbd' n e (Finsupp.mem_support_iff.mpr hne)
        rw [hme, hm] at h1
        have : ((d' + 1 : ℕ) : ℚ) ≤ (d' : ℚ) := by linarith
        have : d' + 1 ≤ d' := by exact_mod_cast this
        omega
      · rfl
  -- Canonical lift of a `wt`-homogeneous element `c ∈ C` of weight `d` to `B`!
  have hex_lift : ∀ (d : ℕ) (c : C), (∀ n, ∀ e ∈ (c.1.coeff n).support, monoWt p e = d) →
      ∃ (b : B) (hb : HasDeg2Bound p b d), gr2 p d b hb = c := by
    intro d c hc
    -- Replace `G0 ^ negHalfCeil n * q_n` by `F ^ negHalfCeil n * q_n`
    let q_of (n : ℤ) : Poly2 k := Classical.choose ((mem_asanuma_iff k G0 c.1).mp c.2 n)
    have hq_spec : ∀ n : ℤ, c.1.coeff n = G0 ^ negHalfCeil n * q_of n :=
      fun n ↦ Classical.choose_spec ((mem_asanuma_iff k G0 c.1).mp c.2 n)
    have hq_zero : ∀ n : ℤ, n ∉ c.1.coeff.support → q_of n = 0 := fun n hn ↦ by
      have h0 := hq_spec n
      rw [Finsupp.notMem_support_iff.mp hn] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero _ hG0)
    let b_raw : AmbL k := AddMonoidAlgebra.ofCoeff
      (Finsupp.onFinset c.1.coeff.support
        (fun n ↦ F ^ negHalfCeil n * q_of n)
        (fun n hn ↦ by by_contra hnot; exact hn (by rw [hq_zero n hnot, mul_zero])))
    have hb_mem : b_raw ∈ B := by
      rw [mem_asanuma_iff]; intro n; exact ⟨q_of n, rfl⟩
    let b : B := ⟨b_raw, hb_mem⟩
    have hb_bnd : HasDeg2Bound p b d := by
      intro n
      change HasPolyWtBound p (F ^ negHalfCeil n * q_of n) d
      by_cases hqn : q_of n = 0
      · rw [hqn, mul_zero]; exact hasPolyWtBound_zero p d
      · have hFm := polyHomog_pow_of_bound (polyHomog_asanumaF k p).1 (negHalfCeil n)
        have hq_sup : (q_of n).support.Nonempty := MvPolynomial.support_nonempty.mpr hqn
        set wq := ((q_of n).support.image (monoWt p)).max' (hq_sup.image _)
        have hq_bnd : HasPolyWtBound p (q_of n) wq := fun e he ↦ by
          exact_mod_cast Finset.le_max' _ _ (Finset.mem_image_of_mem _ he)
        have hG0m := polyHomog_pow_of_bound
          (fun e he ↦ by rw [polyHomog_asanumaG0_homog k p e he]) (negHalfCeil n)
        have hG0_self : polyHomog p W0 G0 = G0 := by
          ext e; rw [polyHomog_coeff]
          by_cases hmem : e ∈ G0.support
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd (polyHomog_asanumaG0_homog k p e hmem) h]
          · split_ifs <;> simp [Finsupp.notMem_support_iff.mp hmem]
        rw [hG0_self] at hG0m
        have htop_ne : polyHomog p (negHalfCeil n * W0 + wq) (c.1.coeff n) ≠ 0 := by
          rw [hq_spec n, polyHomog_mul_of_bound hG0m.1 hq_bnd, hG0m.2]
          refine mul_ne_zero (pow_ne_zero _ hG0) ?_
          obtain ⟨e₀, he₀, hwe₀⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hq_sup.image (monoWt p)))
          intro h0
          have hc0 := congrArg (fun P : Poly2 k ↦ P.coeff e₀) h0
          rw [polyHomog_coeff, ite_eq_left_iff.mpr fun h ↦ absurd hwe₀ h] at hc0
          exact Finsupp.mem_support_iff.mp he₀ (by simpa using hc0)
        have hweq : negHalfCeil n * W0 + wq = d := by
          obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr htop_ne
          have hce := Finsupp.mem_support_iff.mp he
          rw [polyHomog_coeff] at hce
          have hw1 : monoWt p e = negHalfCeil n * W0 + wq := by
            by_contra h; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at hce; exact hce rfl
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hw1 h] at hce
          exact hw1.symm.trans (hc n e (Finsupp.mem_support_iff.mpr hce))
        have hprod := hasPolyWtBound_mul hFm.1 hq_bnd
        have heq : ((negHalfCeil n * W0 : ℕ) : ℚ) + (wq : ℚ) = (d : ℚ) := by
          rw [← hweq]; push_cast; ring
        rwa [heq] at hprod
    refine ⟨b, hb_bnd, ?_⟩
    apply Subtype.ext; apply LaurentPolynomial.ext; intro n
    rw [gr2_coeff]
    change polyHomog p d (F ^ negHalfCeil n * q_of n) = c.1.coeff n
    by_cases hqn : q_of n = 0
    · rw [hqn, mul_zero, polyHomog_zero, hq_spec n, hqn, mul_zero]
    · have hFm := polyHomog_pow_of_bound (polyHomog_asanumaF k p).1 (negHalfCeil n)
      rw [(polyHomog_asanumaF k p).2] at hFm
      have hG0m := polyHomog_pow_of_bound
        (fun e he ↦ by rw [polyHomog_asanumaG0_homog k p e he]) (negHalfCeil n)
      have hG0_self : polyHomog p W0 G0 = G0 := by
        ext e; rw [polyHomog_coeff]
        by_cases hmem : e ∈ G0.support
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (polyHomog_asanumaG0_homog k p e hmem) h]
        · split_ifs <;> simp [Finsupp.notMem_support_iff.mp hmem]
      rw [hG0_self] at hG0m
      have hq_mono := (polyHomog_F_pow_mul p (negHalfCeil n) d (q_of n) (hb_bnd n)).1
      have hle : negHalfCeil n * W0 ≤ d := by
        obtain ⟨e₀, he₀⟩ := MvPolynomial.support_nonempty.mpr hqn
        have := hq_mono e₀ he₀; simp only [W0]; omega
      have hq_bnd : HasPolyWtBound p (q_of n) (d - negHalfCeil n * W0 : ℕ) := fun e he ↦ by
        have := hq_mono e he; simp only [W0] at hle ⊢
        exact_mod_cast (by omega : monoWt p e ≤ d - negHalfCeil n * (p ^ 2 * (p + 1)))
      have hd_eq : negHalfCeil n * W0 + (d - negHalfCeil n * W0) = d := Nat.add_sub_cancel' hle
      have h1 : polyHomog p d (F ^ negHalfCeil n * q_of n) =
          G0 ^ negHalfCeil n * polyHomog p (d - negHalfCeil n * W0) (q_of n) := by
        conv_lhs => rw [← hd_eq]
        rw [polyHomog_mul_of_bound hFm.1 hq_bnd, hFm.2]
      have h2 : polyHomog p d (c.1.coeff n) = c.1.coeff n := by
        ext e; rw [polyHomog_coeff]
        by_cases hmem : e ∈ (c.1.coeff n).support
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hc n e hmem) h]
        · split_ifs <;> simp [Finsupp.notMem_support_iff.mp hmem]
      have h3 : polyHomog p d (c.1.coeff n) =
          G0 ^ negHalfCeil n * polyHomog p (d - negHalfCeil n * W0) (q_of n) := by
        rw [hq_spec n]
        conv_lhs => rw [← hd_eq]
        rw [polyHomog_mul_of_bound hG0m.1 hq_bnd, hG0m.2]
      rw [h1, ← h3, h2]
  -- Define `ψ_homog d j c` on `wt`-homogeneous `c ∈ C` (independent of lift!)
  let ψ_homog (d j : ℕ) (c : C) : C :=
    if hc : ∀ n, ∀ e ∈ (c.1.coeff n).support, monoWt p e = d then
      if hm : ∃ m : ℕ, (m : ℚ) = (d : ℚ) + w * (j : ℚ) then
        let b := Classical.choose (hex_lift d c hc)
        let hb := Classical.choose (Classical.choose_spec (hex_lift d c hc))
        let m := Classical.choose hm
        gr2 p m ((φ b).coeff j) (by
          rw [Classical.choose_spec hm]; exact hmain_bnd b d hb j)
      else 0
    else 0
  have hψ_homog_eq : ∀ (d j m : ℕ) (c : C) (b : B) (hb : HasDeg2Bound p b d),
      (∀ n, ∀ e ∈ (c.1.coeff n).support, monoWt p e = d) →
      gr2 p d b hb = c →
      ∀ (hm : (m : ℚ) = (d : ℚ) + w * (j : ℚ)),
      ψ_homog d j c = gr2 p m ((φ b).coeff j) (by rw [hm]; exact hmain_bnd b d hb j) := by
    intro d j m c b hb hc hgr hm
    dsimp only [ψ_homog]
    split_ifs with hexm
    · set b' := Classical.choose (hex_lift d c hc)
      set hb' := Classical.choose (Classical.choose_spec (hex_lift d c hc))
      have hgr' : gr2 p d b' hb' = c :=
        Classical.choose_spec (Classical.choose_spec (hex_lift d c hc))
      have hm_eq : Classical.choose hexm = m := by
        exact_mod_cast (Classical.choose_spec hexm).trans hm.symm
      -- Show `gr2 m ((φ b').coeff j) = gr2 m ((φ b).coeff j)` via `hzero_of_gr2_zero` on `b' - b`!
      have hneg_bnd : HasDeg2Bound p (-b) d := fun n e he ↦ by
        have h1 : (-b).1.coeff n = -(b.1.coeff n) := rfl
        rw [h1] at he
        exact hb n e (by simpa using he)
      have hdiff_eq : b' - b = b' + -b := sub_eq_add_neg b' b
      have hdiff_bnd : HasDeg2Bound p (b' - b) d := by
        rw [hdiff_eq]; exact hasDeg2Bound_add hb' hneg_bnd
      have hdiff_gr : gr2 p d (b' - b) hdiff_bnd = 0 := by
        apply Subtype.ext; apply LaurentPolynomial.ext; intro n
        rw [gr2_coeff]
        have hsub : (b' - b).1.coeff n = b'.1.coeff n - b.1.coeff n := rfl
        rw [hsub, sub_eq_add_neg, polyHomog_add]
        have hneg : polyHomog p d (-(b.1.coeff n)) = -polyHomog p d (b.1.coeff n) := by
          ext e; rw [polyHomog_coeff, MvPolynomial.coeff_neg, MvPolynomial.coeff_neg, polyHomog_coeff]
          split_ifs <;> simp
        rw [hneg, ← gr2_coeff p d b' hb' n, ← gr2_coeff p d b hb n, hgr', hgr, add_neg_cancel]
        rfl
      have hz := hzero_of_gr2_zero (b' - b) d hdiff_bnd hdiff_gr j m hm
      have hφsub : (φ (b' - b)).coeff j + (φ b).coeff j = (φ b').coeff j := by
        have hba : (b' - b : B) + b = b' := sub_add_cancel b' b
        rw [← Polynomial.coeff_add, ← map_add, hba]
      apply Subtype.ext; apply LaurentPolynomial.ext; intro n
      rw [gr2_coeff, gr2_coeff, hm_eq]
      have hz_n := congrArg (fun u : C ↦ u.1.coeff n) hz
      rw [gr2_coeff] at hz_n
      have hadd_n : ((φ b').coeff j).1.coeff n =
          ((φ (b' - b)).coeff j).1.coeff n + ((φ b).coeff j).1.coeff n := by
        rw [← hφsub]; rfl
      rw [hadd_n, polyHomog_add, hz_n]
      simp
    · exact absurd ⟨m, hm⟩ hexm
  have hψ_homog_of_not_ex : ∀ {d j : ℕ} {c : C},
      (¬ ∃ m : ℕ, (m : ℚ) = (d : ℚ) + w * (j : ℚ)) → ψ_homog d j c = 0 := by
    intro d j c hm
    dsimp only [ψ_homog]
    split_ifs <;> rfl
  -- Support of weights occurring in `c : C`
  let wtSupport (c : C) : Finset ℕ :=
    c.1.coeff.support.biUnion fun n ↦ (c.1.coeff n).support.image (monoWt p)
  have hsum_homogC : ∀ c : C, ∑ d ∈ wtSupport c, homogPartC p d c = c := by
    intro c
    apply Subtype.ext; apply LaurentPolynomial.ext; intro n
    change (C.val (∑ d ∈ wtSupport c, homogPartC p d c)).coeff n = c.1.coeff n
    rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp_rw [Subalgebra.coe_val, homogPartC_coeff]
    by_cases hn : n ∈ c.1.coeff.support
    · have hsub : (c.1.coeff n).support.image (monoWt p) ⊆ wtSupport c :=
        Finset.subset_biUnion_of_mem (fun m ↦ (c.1.coeff m).support.image (monoWt p)) hn
      rw [← Finset.sum_subset hsub (fun d _ hnot ↦ by
        ext e; rw [polyHomog_coeff]
        split_ifs with he
        · by_contra hne
          exact hnot (Finset.mem_image.mpr ⟨e, Finsupp.mem_support_iff.mpr hne, he⟩)
        · rfl)]
      exact sum_polyHomog p (c.1.coeff n)
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp hn).symm
      · intro d _; rw [Finsupp.notMem_support_iff.mp hn, polyHomog_zero]
  have hhomogC_pure : ∀ (d : ℕ) (c : C),
      ∀ n, ∀ e ∈ ((homogPartC p d c).1.coeff n).support, monoWt p e = d := by
    intro d c n e he
    have hne := Finsupp.mem_support_iff.mp he
    rw [homogPartC_coeff, polyHomog_coeff] at hne
    by_contra h
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at hne
    exact hne rfl
  let ψ_coeff (c : C) (j : ℕ) : C :=
    ∑ d ∈ wtSupport c, ψ_homog d j (homogPartC p d c)
  have hψ_homog_zero : ∀ d j : ℕ, ψ_homog d j 0 = 0 := by
    intro d j
    by_cases hm : ∃ m : ℕ, (m : ℚ) = (d : ℚ) + w * (j : ℚ)
    · obtain ⟨m, hm⟩ := hm
      rw [hψ_homog_eq d j m 0 0 (hasDeg2Bound_zero p d) (fun _ _ he ↦ by simp at he)
        (by apply Subtype.ext; apply LaurentPolynomial.ext; intro n; rw [gr2_coeff]; simp [polyHomog_zero]) hm]
      apply Subtype.ext; apply LaurentPolynomial.ext; intro n
      rw [gr2_coeff, map_zero, Polynomial.coeff_zero]; simp [polyHomog_zero]
    · dsimp only [ψ_homog]; split_ifs <;> rfl
  have hψ_coeff_sum : ∀ (c : C) (S : Finset ℕ) (j : ℕ), wtSupport c ⊆ S →
      ψ_coeff c j = ∑ d ∈ S, ψ_homog d j (homogPartC p d c) := by
    intro c S j hS
    refine Finset.sum_subset hS fun d _ hd ↦ ?_
    have hc0 : homogPartC p d c = 0 := by
      apply Subtype.ext; apply LaurentPolynomial.ext; intro n
      rw [homogPartC_coeff]
      ext e; rw [polyHomog_coeff]
      split_ifs with he
      · by_contra hne
        have hn : n ∈ c.1.coeff.support :=
          Finsupp.mem_support_iff.mpr fun h0 ↦ hne (by rw [h0]; simp)
        exact hd (Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image.mpr
          ⟨e, Finsupp.mem_support_iff.mpr hne, he⟩⟩)
      · rfl
    rw [hc0, hψ_homog_zero]
  have hψ_coeff_pure : ∀ (d j : ℕ) (c : C),
      (∀ n, ∀ e ∈ (c.1.coeff n).support, monoWt p e = d) →
      ψ_coeff c j = ψ_homog d j c := by
    intro d j c hc
    have hsub : wtSupport c ⊆ {d} := by
      intro d' hd'
      rw [Finset.mem_singleton]
      obtain ⟨n, _, hmem⟩ := Finset.mem_biUnion.mp hd'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hmem
      exact hc n e he
    rw [hψ_coeff_sum c {d} j hsub, Finset.sum_singleton]
    have heq : homogPartC p d c = c := by
      apply Subtype.ext; apply LaurentPolynomial.ext; intro n
      rw [homogPartC_coeff]
      ext e; rw [polyHomog_coeff]
      by_cases hmem : e ∈ (c.1.coeff n).support
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hc n e hmem) h]
      · have hc0 : (c.1.coeff n).coeff e = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [hc0]; split_ifs <;> rfl
    rw [heq]
  have hψ_coeff_fin : ∀ c : C, ∃ N : ℕ, ∀ j : ℕ, N < j → ψ_coeff c j = 0 := by
    intro c
    let degOf (d : ℕ) : ℕ :=
      (φ (Classical.choose (hex_lift d (homogPartC p d c) (hhomogC_pure d c)))).natDegree
    refine ⟨(wtSupport c).sup degOf, fun j hj ↦ Finset.sum_eq_zero fun d hd ↦ ?_⟩
    have hle : degOf d ≤ (wtSupport c).sup degOf := Finset.le_sup (f := degOf) hd
    have h0 : (φ (Classical.choose (hex_lift d (homogPartC p d c) (hhomogC_pure d c)))).coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle hj)
    by_cases hm : ∃ m : ℕ, (m : ℚ) = (d : ℚ) + w * (j : ℚ)
    · obtain ⟨m, hm⟩ := hm
      have hb := Classical.choose_spec (hex_lift d (homogPartC p d c) (hhomogC_pure d c))
      rw [hψ_homog_eq d j m (homogPartC p d c) _ hb.1 (hhomogC_pure d c) hb.2 hm]
      apply Subtype.ext; apply LaurentPolynomial.ext; intro n
      rw [gr2_coeff, h0]; simp [polyHomog_zero]
    · exact hψ_homog_of_not_ex hm
  let ψ_fun (c : C) : C[X] :=
    let N := Classical.choose (hψ_coeff_fin c)
    Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff
      (Finsupp.onFinset (Finset.range (N + 1)) (ψ_coeff c) (fun j hj ↦ by
        rw [Finset.mem_range]
        by_contra hge
        exact hj (Classical.choose_spec (hψ_coeff_fin c) j (by omega)))))
  have hψ_fun_coeff : ∀ (c : C) (j : ℕ), (ψ_fun c).coeff j = ψ_coeff c j := fun _ _ ↦ rfl
  -- Homogeneity of `ψ_homog` output
  have hψ_homog_add : ∀ (d j : ℕ) (c₁ c₂ : C)
      (hc₁ : ∀ n, ∀ e ∈ (c₁.1.coeff n).support, monoWt p e = d)
      (hc₂ : ∀ n, ∀ e ∈ (c₂.1.coeff n).support, monoWt p e = d),
      ψ_homog d j (c₁ + c₂) = ψ_homog d j c₁ + ψ_homog d j c₂ := by
    intro d j c₁ c₂ hc₁ hc₂
    have hc12 : ∀ n, ∀ e ∈ ((c₁ + c₂).1.coeff n).support, monoWt p e = d := by
      intro n e he
      have hne := Finsupp.mem_support_iff.mp he
      change (c₁.1.coeff n + c₂.1.coeff n).coeff e ≠ 0 at hne
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hne
      by_cases h1 : (c₁.1.coeff n).coeff e = 0
      · rw [h1, zero_add] at hne; exact hc₂ n e (Finsupp.mem_support_iff.mpr hne)
      · exact hc₁ n e (Finsupp.mem_support_iff.mpr h1)
    by_cases hm : ∃ m : ℕ, (m : ℚ) = (d : ℚ) + w * (j : ℚ)
    · obtain ⟨m, hm⟩ := hm
      obtain ⟨b₁, hb₁, hgr₁⟩ := hex_lift d c₁ hc₁
      obtain ⟨b₂, hb₂, hgr₂⟩ := hex_lift d c₂ hc₂
      rw [hψ_homog_eq d j m (c₁ + c₂) (b₁ + b₂) (hasDeg2Bound_add hb₁ hb₂) hc12
        (by rw [gr2_add p d hb₁ hb₂, hgr₁, hgr₂]) hm,
        hψ_homog_eq d j m c₁ b₁ hb₁ hc₁ hgr₁ hm,
        hψ_homog_eq d j m c₂ b₂ hb₂ hc₂ hgr₂ hm]
      apply Subtype.ext; apply LaurentPolynomial.ext; intro n
      simp only [gr2_coeff, map_add, Polynomial.coeff_add, Subalgebra.coe_add,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, polyHomog_add]
    · rw [hψ_homog_of_not_ex hm, hψ_homog_of_not_ex hm, hψ_homog_of_not_ex hm, add_zero]
  have hψ_homog_mul : ∀ {d₁ d₂ : ℕ} {c₁ c₂ : C}
      (hc₁ : ∀ n, ∀ e ∈ (c₁.1.coeff n).support, monoWt p e = d₁)
      (hc₂ : ∀ n, ∀ e ∈ (c₂.1.coeff n).support, monoWt p e = d₂) (j : ℕ),
      ψ_homog (d₁ + d₂) j (c₁ * c₂) =
        ∑ q ∈ Finset.antidiagonal j, ψ_homog d₁ q.1 c₁ * ψ_homog d₂ q.2 c₂ := by
    intro d₁ d₂ c₁ c₂ hc₁ hc₂ j
    have hc12 : ∀ n, ∀ e ∈ ((c₁ * c₂).1.coeff n).support, monoWt p e = d₁ + d₂ := by
      intro n e he
      have hne := Finsupp.mem_support_iff.mp he
      change ((c₁.1 * c₂.1).coeff n).coeff e ≠ 0 at hne
      rw [coeff_mul_ambL, MvPolynomial.coeff_sum] at hne
      obtain ⟨n₁, _, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [MvPolynomial.coeff_sum] at hne1
      obtain ⟨n₂, _, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
      split_ifs at hne2 with hadd
      · rw [coeff_mul_poly2] at hne2
        obtain ⟨e₁, he₁, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
        obtain ⟨e₂, he₂, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
        split_ifs at h2 with headd
        · rw [← headd, monoWt_add, hc₁ n₁ e₁ he₁, hc₂ n₂ e₂ he₂]
        · exact absurd rfl h2
      · exact absurd rfl hne2
    obtain ⟨b₁, hb₁, hgr₁⟩ := hex_lift d₁ c₁ hc₁
    obtain ⟨b₂, hb₂, hgr₂⟩ := hex_lift d₂ c₂ hc₂
    by_cases hm : ∃ m : ℕ, (m : ℚ) = ((d₁ + d₂ : ℕ) : ℚ) + w * (j : ℚ)
    · obtain ⟨m, hm⟩ := hm
      have hb12 : HasDeg2Bound p (b₁ * b₂) (d₁ + d₂ : ℕ) := by
        simpa [Nat.cast_add] using hasDeg2Bound_mul hb₁ hb₂
      rw [hψ_homog_eq (d₁ + d₂) j m (c₁ * c₂) (b₁ * b₂) hb12 hc12
        (by rw [gr2_mul p hb₁ hb₂, hgr₁, hgr₂]) hm]
      apply Subtype.ext; apply LaurentPolynomial.ext; intro n
      rw [gr2_coeff, map_mul, Polynomial.coeff_mul]
      change polyHomog p m ((B.val (∑ q ∈ Finset.antidiagonal j,
          (φ b₁).coeff q.1 * (φ b₂).coeff q.2)).coeff n) =
        (C.val (∑ q ∈ Finset.antidiagonal j, ψ_homog d₁ q.1 c₁ * ψ_homog d₂ q.2 c₂)).coeff n
      rw [map_sum, map_sum, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
      have hph_sum : ∀ (s : Finset (ℕ × ℕ)) (f : (ℕ × ℕ) → Poly2 k),
          polyHomog p m (∑ x ∈ s, f x) = ∑ x ∈ s, polyHomog p m (f x) := by
        intro s f
        induction s using Finset.induction with
        | empty => simp [polyHomog_zero]
        | @insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, polyHomog_add, ih]
      rw [hph_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqadd : q.1 + q.2 = j := Finset.mem_antidiagonal.mp hq
      by_cases hm1 : ∃ m₁ : ℕ, (m₁ : ℚ) = (d₁ : ℚ) + w * (q.1 : ℚ)
      · obtain ⟨m₁, hm₁⟩ := hm1
        by_cases hm2 : ∃ m₂ : ℕ, (m₂ : ℚ) = (d₂ : ℚ) + w * (q.2 : ℚ)
        · obtain ⟨m₂, hm₂⟩ := hm2
          have hm12 : m₁ + m₂ = m := by
            have : ((m₁ + m₂ : ℕ) : ℚ) = (m : ℚ) := by
              rw [Nat.cast_add, hm₁, hm₂, hm, Nat.cast_add, ← hqadd, Nat.cast_add]; ring
            exact_mod_cast this
          have h1 := hψ_homog_eq d₁ q.1 m₁ c₁ b₁ hb₁ hc₁ hgr₁ hm₁
          have h2 := hψ_homog_eq d₂ q.2 m₂ c₂ b₂ hb₂ hc₂ hgr₂ hm₂
          rw [h1, h2]
          have hb1' : HasDeg2Bound p ((φ b₁).coeff q.1) m₁ := by
            rw [hm₁]; exact hmain_bnd b₁ d₁ hb₁ q.1
          have hb2' : HasDeg2Bound p ((φ b₂).coeff q.2) m₂ := by
            rw [hm₂]; exact hmain_bnd b₂ d₂ hb₂ q.2
          have hmul := congrArg (fun u : C ↦ u.1.coeff n) (gr2_mul p hb1' hb2')
          rw [gr2_coeff, hm12] at hmul
          exact hmul
        · have hr0 : ψ_homog d₂ q.2 c₂ = 0 := hψ_homog_of_not_ex hm2
          rw [hr0, mul_zero, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          ext e
          rw [polyHomog_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          split_ifs with hme
          · by_contra hne
            have h1 := hmain_bnd b₁ d₁ hb₁ q.1
            have h2 := hmain_bnd b₂ d₂ hb₂ q.2
            have hm_bnd := hasDeg2Bound_mul h1 h2 n e (Finsupp.mem_support_iff.mpr hne)
            -- Actually `e = e₁ + e₂` with `monoWt e₂ < d₂ + w * q.2` strictly!
            change ((((φ b₁).coeff q.1).1 * ((φ b₂).coeff q.2).1).coeff n).coeff e ≠ 0 at hne
            rw [coeff_mul_ambL, MvPolynomial.coeff_sum] at hne
            obtain ⟨n₁, _, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            rw [MvPolynomial.coeff_sum] at hne1
            obtain ⟨n₂, _, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
            split_ifs at hne2 with hnadd
            · rw [coeff_mul_poly2] at hne2
              obtain ⟨e₁, he₁, ha1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
              obtain ⟨e₂, he₂, ha2⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha1
              split_ifs at ha2 with headd
              · have hw1 := h1 n₁ e₁ he₁
                have hw2 := h2 n₂ e₂ he₂
                have hw2_lt : (monoWt p e₂ : ℚ) < (d₂ : ℚ) + w * (q.2 : ℚ) :=
                  lt_of_le_of_ne hw2 fun heq ↦ hm2 ⟨monoWt p e₂, heq⟩
                have hsum_q : (m : ℚ) = (monoWt p e₁ : ℚ) + (monoWt p e₂ : ℚ) := by
                  rw [← hme, ← headd, monoWt_add, Nat.cast_add]
                have hm_q : (m : ℚ) = ((d₁ : ℚ) + w * (q.1 : ℚ)) + ((d₂ : ℚ) + w * (q.2 : ℚ)) := by
                  rw [hm, Nat.cast_add, ← hqadd, Nat.cast_add]; ring
                linarith
              · exact absurd rfl ha2
            · exact absurd rfl hne2
          · rfl
      · have hr0 : ψ_homog d₁ q.1 c₁ = 0 := hψ_homog_of_not_ex hm1
        rw [hr0, zero_mul, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        ext e
        rw [polyHomog_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        split_ifs with hme
        · by_contra hne
          have h1 := hmain_bnd b₁ d₁ hb₁ q.1
          have h2 := hmain_bnd b₂ d₂ hb₂ q.2
          change ((((φ b₁).coeff q.1).1 * ((φ b₂).coeff q.2).1).coeff n).coeff e ≠ 0 at hne
          rw [coeff_mul_ambL, MvPolynomial.coeff_sum] at hne
          obtain ⟨n₁, _, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          rw [MvPolynomial.coeff_sum] at hne1
          obtain ⟨n₂, _, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
          split_ifs at hne2 with hnadd
          · rw [coeff_mul_poly2] at hne2
            obtain ⟨e₁, he₁, ha1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
            obtain ⟨e₂, he₂, ha2⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha1
            split_ifs at ha2 with headd
            · have hw1 := h1 n₁ e₁ he₁
              have hw2 := h2 n₂ e₂ he₂
              have hw1_lt : (monoWt p e₁ : ℚ) < (d₁ : ℚ) + w * (q.1 : ℚ) :=
                lt_of_le_of_ne hw1 fun heq ↦ hm1 ⟨monoWt p e₁, heq⟩
              have hsum_q : (m : ℚ) = (monoWt p e₁ : ℚ) + (monoWt p e₂ : ℚ) := by
                rw [← hme, ← headd, monoWt_add, Nat.cast_add]
              have hm_q : (m : ℚ) = ((d₁ : ℚ) + w * (q.1 : ℚ)) + ((d₂ : ℚ) + w * (q.2 : ℚ)) := by
                rw [hm, Nat.cast_add, ← hqadd, Nat.cast_add]; ring
              linarith
            · exact absurd rfl ha2
          · exact absurd rfl hne2
        · rfl
    · have hl0 : ψ_homog (d₁ + d₂) j (c₁ * c₂) = 0 := hψ_homog_of_not_ex hm
      rw [hl0]
      symm
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hqadd : q.1 + q.2 = j := Finset.mem_antidiagonal.mp hq
      by_cases hm1 : ∃ m₁ : ℕ, (m₁ : ℚ) = (d₁ : ℚ) + w * (q.1 : ℚ)
      · obtain ⟨m₁, hm₁⟩ := hm1
        have hm2 : ¬ ∃ m₂ : ℕ, (m₂ : ℚ) = (d₂ : ℚ) + w * (q.2 : ℚ) := by
          rintro ⟨m₂, hm₂⟩
          apply hm
          refine ⟨m₁ + m₂, ?_⟩
          rw [Nat.cast_add, hm₁, hm₂, Nat.cast_add, ← hqadd, Nat.cast_add]; ring
        rw [hψ_homog_of_not_ex hm2, mul_zero]
      · rw [hψ_homog_of_not_ex hm1, zero_mul]
  -- Additivity of `ψ_coeff`
  have hψ_coeff_add : ∀ (c₁ c₂ : C) (j : ℕ), ψ_coeff (c₁ + c₂) j = ψ_coeff c₁ j + ψ_coeff c₂ j := by
    intro c₁ c₂ j
    let S := wtSupport c₁ ∪ wtSupport c₂
    have hsub : wtSupport (c₁ + c₂) ⊆ S := by
      intro d hd
      obtain ⟨n, _, hmem⟩ := Finset.mem_biUnion.mp hd
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hmem
      have hne := Finsupp.mem_support_iff.mp he
      change (c₁.1.coeff n + c₂.1.coeff n).coeff e ≠ 0 at hne
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hne
      rw [Finset.mem_union]
      by_cases h1 : (c₁.1.coeff n).coeff e = 0
      · right
        rw [h1, zero_add] at hne
        have hn2 : n ∈ c₂.1.coeff.support :=
          Finsupp.mem_support_iff.mpr fun h0 ↦ hne (by rw [h0]; simp)
        exact Finset.mem_biUnion.mpr ⟨n, hn2, Finset.mem_image.mpr
          ⟨e, Finsupp.mem_support_iff.mpr hne, rfl⟩⟩
      · left
        have hn1 : n ∈ c₁.1.coeff.support :=
          Finsupp.mem_support_iff.mpr fun h0 ↦ h1 (by rw [h0]; simp)
        exact Finset.mem_biUnion.mpr ⟨n, hn1, Finset.mem_image.mpr
          ⟨e, Finsupp.mem_support_iff.mpr h1, rfl⟩⟩
    rw [hψ_coeff_sum (c₁ + c₂) S j hsub, hψ_coeff_sum c₁ S j Finset.subset_union_left,
      hψ_coeff_sum c₂ S j Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hpart_add : homogPartC p d (c₁ + c₂) = homogPartC p d c₁ + homogPartC p d c₂ := by
      apply Subtype.ext; apply LaurentPolynomial.ext; intro n
      simp only [homogPartC_coeff, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, polyHomog_add]
    rw [hpart_add, hψ_homog_add d j _ _ (hhomogC_pure d c₁) (hhomogC_pure d c₂)]
  have hψ_coeff_sum_fin : ∀ (T : Finset ℕ) (f : ℕ → C) (j : ℕ),
      ψ_coeff (∑ x ∈ T, f x) j = ∑ x ∈ T, ψ_coeff (f x) j := by
    intro T f j
    induction T using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      rw [hψ_coeff_pure 0 j 0 (fun _ _ he ↦ by simp at he), hψ_homog_zero]
    | cons x s hxs ih =>
      rw [Finset.sum_cons, Finset.sum_cons, hψ_coeff_add, ih]
  have hgr_congr : ∀ {d : ℕ} {b₁ b₂ : B} (hb₁ : HasDeg2Bound p b₁ d) (hb₂ : HasDeg2Bound p b₂ d),
      b₁ = b₂ → gr2 p d b₁ hb₁ = gr2 p d b₂ hb₂ := by
    rintro d b₁ _ hb₁ hb₂ rfl; rfl
  -- Package `ψ : C →ₐ[k] C[X]`
  have h1_pure : ∀ n, ∀ e ∈ ((1 : C).1.coeff n).support, monoWt p e = 0 := fun n e he ↦ by
    change e ∈ ((LaurentPolynomial.C (1 : Poly2 k)).coeff n).support at he
    rw [LaurentPolynomial.C_apply] at he
    split_ifs at he with h
    · have h1 : (1 : Poly2 k) = MvPolynomial.monomial 0 1 := by simp
      rw [h1] at he
      have hne := Finsupp.mem_support_iff.mp he
      rw [MvPolynomial.coeff_monomial] at hne
      by_cases h0 : (0 : Fin 2 →₀ ℕ) = e
      · subst h0; simp [monoWt]
      · exact absurd (ite_eq_right_iff.mpr fun h' ↦ absurd h' h0) hne
    · simp at he
  have h1_bnd : HasDeg2Bound p (1 : B) (0 : ℕ) := fun n e he ↦ by
    change e ∈ ((LaurentPolynomial.C (1 : Poly2 k)).coeff n).support at he
    rw [LaurentPolynomial.C_apply] at he
    split_ifs at he with h
    · have h1 : (1 : Poly2 k) = MvPolynomial.monomial 0 1 := by simp
      rw [h1] at he
      have hne := Finsupp.mem_support_iff.mp he
      rw [MvPolynomial.coeff_monomial] at hne
      by_cases h0 : (0 : Fin 2 →₀ ℕ) = e
      · subst h0; simp [monoWt]
      · exact absurd (ite_eq_right_iff.mpr fun h' ↦ absurd h' h0) hne
    · simp at he
  have h1_gr : gr2 p 0 (1 : B) h1_bnd = 1 := by
    apply Subtype.ext; apply LaurentPolynomial.ext; intro n
    rw [gr2_coeff]; ext e; rw [polyHomog_coeff]
    change (if monoWt p e = 0 then ((LaurentPolynomial.C (1 : Poly2 k)).coeff n).coeff e else 0) =
      ((LaurentPolynomial.C (1 : Poly2 k)).coeff n).coeff e
    by_cases hmem : e ∈ ((1 : C).1.coeff n).support
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (h1_pure n e hmem) h]
    · have hc0 : ((LaurentPolynomial.C (1 : Poly2 k)).coeff n).coeff e = 0 :=
        Finsupp.notMem_support_iff.mp hmem
      rw [hc0]; split_ifs <;> rfl
  let ψ : C →ₐ[k] C[X] :=
    { toFun := ψ_fun
      map_one' := by
        apply Polynomial.ext; intro j
        rw [hψ_fun_coeff, hψ_coeff_pure 0 j 1 h1_pure]
        cases j with
        | zero =>
          rw [hψ_homog_eq 0 0 0 1 1 h1_bnd h1_pure h1_gr (by simp), Polynomial.coeff_one_zero]
          exact (hgr_congr _ h1_bnd (hφ.coeff_zero 1)).trans h1_gr
        | succ j =>
          rw [Polynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero j)]
          by_cases hm : ∃ m : ℕ, (m : ℚ) = (0 : ℕ) + w * ((j + 1 : ℕ) : ℚ)
          · obtain ⟨m, hm⟩ := hm
            rw [hψ_homog_eq 0 (j + 1) m 1 1 h1_bnd h1_pure h1_gr hm]
            apply Subtype.ext; apply LaurentPolynomial.ext; intro n
            rw [gr2_coeff, map_one, Polynomial.coeff_one,
              ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero j)]; simp [polyHomog_zero]
          · exact hψ_homog_of_not_ex hm
      map_mul' := fun c₁ c₂ ↦ by
        apply Polynomial.ext; intro j
        rw [hψ_fun_coeff, Polynomial.coeff_mul]
        simp_rw [hψ_fun_coeff]
        conv_lhs => rw [← hsum_homogC c₁, ← hsum_homogC c₂]
        rw [Finset.sum_mul, hψ_coeff_sum_fin]
        simp_rw [Finset.mul_sum, hψ_coeff_sum_fin]
        have hterm : ∀ d₁ ∈ wtSupport c₁, ∀ d₂ ∈ wtSupport c₂,
            ψ_coeff (homogPartC p d₁ c₁ * homogPartC p d₂ c₂) j =
              ∑ q ∈ Finset.antidiagonal j,
                ψ_homog d₁ q.1 (homogPartC p d₁ c₁) * ψ_homog d₂ q.2 (homogPartC p d₂ c₂) := by
          intro d₁ _ d₂ _
          have hc12 : ∀ n, ∀ e ∈ ((homogPartC p d₁ c₁ * homogPartC p d₂ c₂).1.coeff n).support,
              monoWt p e = d₁ + d₂ := by
            intro n e he
            have hne := Finsupp.mem_support_iff.mp he
            change (((homogPartC p d₁ c₁).1 * (homogPartC p d₂ c₂).1).coeff n).coeff e ≠ 0 at hne
            rw [coeff_mul_ambL, MvPolynomial.coeff_sum] at hne
            obtain ⟨n₁, _, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            rw [MvPolynomial.coeff_sum] at hne1
            obtain ⟨n₂, _, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
            split_ifs at hne2 with hadd
            · rw [coeff_mul_poly2] at hne2
              obtain ⟨e₁, he₁, ha1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
              obtain ⟨e₂, he₂, ha2⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha1
              split_ifs at ha2 with headd
              · rw [← headd, monoWt_add, hhomogC_pure d₁ c₁ n₁ e₁ he₁,
                  hhomogC_pure d₂ c₂ n₂ e₂ he₂]
              · exact absurd rfl ha2
            · exact absurd rfl hne2
          rw [hψ_coeff_pure (d₁ + d₂) j _ hc12]
          exact hψ_homog_mul (hhomogC_pure d₁ c₁) (hhomogC_pure d₂ c₂) j
        calc ∑ d₁ ∈ wtSupport c₁, ∑ d₂ ∈ wtSupport c₂,
              ψ_coeff (homogPartC p d₁ c₁ * homogPartC p d₂ c₂) j
            = ∑ d₁ ∈ wtSupport c₁, ∑ d₂ ∈ wtSupport c₂,
                ∑ q ∈ Finset.antidiagonal j,
                  ψ_homog d₁ q.1 (homogPartC p d₁ c₁) * ψ_homog d₂ q.2 (homogPartC p d₂ c₂) := by
              refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦
                hterm d₁ hd₁ d₂ hd₂
          _ = ∑ q ∈ Finset.antidiagonal j,
                ∑ d₁ ∈ wtSupport c₁, ∑ d₂ ∈ wtSupport c₂,
                  ψ_homog d₁ q.1 (homogPartC p d₁ c₁) * ψ_homog d₂ q.2 (homogPartC p d₂ c₂) := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext d₂; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
          _ = ∑ q ∈ Finset.antidiagonal j, ψ_coeff c₁ q.1 * ψ_coeff c₂ q.2 := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              dsimp only [ψ_coeff]
              rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      map_zero' := by
        apply Polynomial.ext; intro j
        rw [hψ_fun_coeff, Polynomial.coeff_zero, hψ_coeff_pure 0 j 0 (fun _ _ he ↦ by simp at he),
          hψ_homog_zero]
      map_add' := fun c₁ c₂ ↦ by
        apply Polynomial.ext; intro j
        rw [Polynomial.coeff_add, hψ_fun_coeff, hψ_fun_coeff, hψ_fun_coeff, hψ_coeff_add]
      commutes' := fun a ↦ by
        have ha_pure : ∀ n, ∀ e ∈ ((algebraMap k C a).1.coeff n).support, monoWt p e = 0 := by
          intro n e he
          change e ∈ ((LaurentPolynomial.C (MvPolynomial.C a)).coeff n).support at he
          rw [LaurentPolynomial.C_apply] at he
          split_ifs at he with h
          · have hC : MvPolynomial.C a = MvPolynomial.monomial (0 : Fin 2 →₀ ℕ) a := rfl
            rw [hC] at he
            have hne := Finsupp.mem_support_iff.mp he
            rw [MvPolynomial.coeff_monomial] at hne
            by_cases h0 : (0 : Fin 2 →₀ ℕ) = e
            · subst h0; simp [monoWt]
            · exact absurd (ite_eq_right_iff.mpr fun h' ↦ absurd h' h0) hne
          · simp at he
        have ha_bnd : HasDeg2Bound p (algebraMap k B a) (0 : ℕ) := fun n e he ↦ by
          change e ∈ ((LaurentPolynomial.C (MvPolynomial.C a)).coeff n).support at he
          rw [LaurentPolynomial.C_apply] at he
          split_ifs at he with h
          · have hC : MvPolynomial.C a = MvPolynomial.monomial (0 : Fin 2 →₀ ℕ) a := rfl
            rw [hC] at he
            have hne := Finsupp.mem_support_iff.mp he
            rw [MvPolynomial.coeff_monomial] at hne
            by_cases h0 : (0 : Fin 2 →₀ ℕ) = e
            · subst h0; simp [monoWt]
            · exact absurd (ite_eq_right_iff.mpr fun h' ↦ absurd h' h0) hne
          · simp at he
        have ha_gr : gr2 p 0 (algebraMap k B a) ha_bnd = algebraMap k C a := by
          apply Subtype.ext; apply LaurentPolynomial.ext; intro n
          rw [gr2_coeff]; ext e; rw [polyHomog_coeff]
          change (if monoWt p e = 0 then ((LaurentPolynomial.C (MvPolynomial.C a)).coeff n).coeff e else 0) =
            ((LaurentPolynomial.C (MvPolynomial.C a)).coeff n).coeff e
          by_cases hmem : e ∈ ((algebraMap k C a).1.coeff n).support
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd (ha_pure n e hmem) h]
          · have hc0 : ((LaurentPolynomial.C (MvPolynomial.C a)).coeff n).coeff e = 0 :=
              Finsupp.notMem_support_iff.mp hmem
            rw [hc0]; split_ifs <;> rfl
        apply Polynomial.ext; intro j
        rw [hψ_fun_coeff, hψ_coeff_pure 0 j _ ha_pure]
        cases j with
        | zero =>
          change ψ_homog 0 0 (algebraMap k C a) = (Polynomial.C (algebraMap k C a)).coeff 0
          rw [Polynomial.coeff_C_zero, hψ_homog_eq 0 0 0 _ _ ha_bnd ha_pure ha_gr (by simp)]
          exact (hgr_congr _ ha_bnd (hφ.coeff_zero _)).trans ha_gr
        | succ j =>
          change ψ_homog 0 (j + 1) (algebraMap k C a) = (Polynomial.C (algebraMap k C a)).coeff (j + 1)
          rw [Polynomial.coeff_C_succ]
          by_cases hm : ∃ m : ℕ, (m : ℚ) = (0 : ℕ) + w * ((j + 1 : ℕ) : ℚ)
          · obtain ⟨m, hm⟩ := hm
            rw [hψ_homog_eq 0 (j + 1) m _ _ ha_bnd ha_pure ha_gr hm]
            apply Subtype.ext; apply LaurentPolynomial.ext; intro n
            rw [gr2_coeff, AlgHom.commutes]
            change polyHomog p m (((Polynomial.C (algebraMap k B a)).coeff (j + 1)).1.coeff n) = 0
            rw [Polynomial.coeff_C_succ]; simp [polyHomog_zero]
          · exact hψ_homog_of_not_ex hm }
  -- Verify `IsExpMap k C ψ`
  have hψ_exp : IsExpMap k C ψ := by
    refine ⟨fun c ↦ ?_, fun c j l ↦ ?_⟩
    · rw [show (ψ c).coeff 0 = ψ_coeff c 0 from rfl]
      have hterm : ∀ d ∈ wtSupport c, ψ_homog d 0 (homogPartC p d c) = homogPartC p d c := by
        intro d _
        obtain ⟨b, hb, hgr⟩ := hex_lift d (homogPartC p d c) (hhomogC_pure d c)
        rw [hψ_homog_eq d 0 d _ b hb (hhomogC_pure d c) hgr (by simp)]
        exact (hgr_congr _ hb (hφ.coeff_zero b)).trans hgr
      exact (Finset.sum_congr rfl hterm).trans (hsum_homogC c)
    · have hcomp_pure : ∀ (d : ℕ) (u : C), (∀ n, ∀ e ∈ (u.1.coeff n).support, monoWt p e = d) →
          (ψ ((ψ u).coeff j)).coeff l = ((j + l).choose j : C) * (ψ u).coeff (j + l) := by
        intro d u hu
        obtain ⟨b, hb, hgr⟩ := hex_lift d u hu
        rw [show (ψ u).coeff j = ψ_coeff u j from rfl, hψ_coeff_pure d j u hu,
          show (ψ u).coeff (j + l) = ψ_coeff u (j + l) from rfl, hψ_coeff_pure d (j + l) u hu]
        by_cases hm1 : ∃ m₁ : ℕ, (m₁ : ℚ) = (d : ℚ) + w * (j : ℚ)
        · obtain ⟨m₁, hm₁⟩ := hm1
          have hb1 : HasDeg2Bound p ((φ b).coeff j) m₁ := by rw [hm₁]; exact hmain_bnd b d hb j
          have hu1_pure : ∀ n, ∀ e ∈ ((gr2 p m₁ ((φ b).coeff j) hb1).1.coeff n).support,
              monoWt p e = m₁ := by
            intro n e he
            have hne := Finsupp.mem_support_iff.mp he
            rw [gr2_coeff, polyHomog_coeff] at hne
            by_contra h; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at hne; exact hne rfl
          rw [hψ_homog_eq d j m₁ u b hb hu hgr hm₁,
            show (ψ _).coeff l = ψ_coeff _ l from rfl, hψ_coeff_pure m₁ l _ hu1_pure]
          by_cases hm2 : ∃ m₂ : ℕ, (m₂ : ℚ) = (m₁ : ℚ) + w * (l : ℚ)
          · obtain ⟨m₂, hm₂⟩ := hm2
            have hm2' : (m₂ : ℚ) = (d : ℚ) + w * ((j + l : ℕ) : ℚ) := by
              rw [hm₂, hm₁, Nat.cast_add]; ring
            rw [hψ_homog_eq m₁ l m₂ _ ((φ b).coeff j) hb1 hu1_pure rfl hm₂,
              hψ_homog_eq d (j + l) m₂ u b hb hu hgr hm2']
            apply Subtype.ext; apply LaurentPolynomial.ext; intro n
            rw [gr2_coeff, hφ.coeff_comp]
            have hnat_B : (((j + l).choose j : B) * (φ b).coeff (j + l)).1.coeff n =
                ((j + l).choose j : Poly2 k) * ((φ b).coeff (j + l)).1.coeff n := by
              change (LaurentPolynomial.C ((j + l).choose j : Poly2 k) *
                ((φ b).coeff (j + l)).1).coeff n = _
              exact coeff_C_mul_ambL _ _ _
            have hnat_C : ∀ hb2 : HasDeg2Bound p ((φ b).coeff (j + l)) m₂,
                (((j + l).choose j : C) * gr2 p m₂ ((φ b).coeff (j + l)) hb2).1.coeff n =
                ((j + l).choose j : Poly2 k) * (gr2 p m₂ ((φ b).coeff (j + l)) hb2).1.coeff n :=
              fun hb2 ↦ by
                change (LaurentPolynomial.C ((j + l).choose j : Poly2 k) * _).coeff n = _
                exact coeff_C_mul_ambL _ _ _
            rw [hnat_B, hnat_C, gr2_coeff]
            ext e
            have hnat_coeff : ∀ (q : Poly2 k), (((j + l).choose j : Poly2 k) * q).coeff e =
                ((j + l).choose j : k) * q.coeff e := fun q ↦ by
              change (MvPolynomial.C ((j + l).choose j : k) * q).coeff e = _
              rw [MvPolynomial.coeff_C_mul]
            rw [polyHomog_coeff, hnat_coeff, hnat_coeff, polyHomog_coeff]
            split_ifs <;> simp
          · have hm2' : ¬ ∃ m₂ : ℕ, (m₂ : ℚ) = (d : ℚ) + w * ((j + l : ℕ) : ℚ) := by
              rintro ⟨m₂, hm₂⟩; apply hm2; refine ⟨m₂, ?_⟩; rw [hm₂, hm₁, Nat.cast_add]; ring
            rw [hψ_homog_of_not_ex hm2, hψ_homog_of_not_ex hm2', mul_zero]
        · -- `d + w * j ∉ ℕ`: LHS is `0`; check RHS is `0`!
          rw [hψ_homog_of_not_ex hm1, map_zero, Polynomial.coeff_zero]
          by_cases hm2 : ∃ m₂ : ℕ, (m₂ : ℚ) = (d : ℚ) + w * ((j + l : ℕ) : ℚ)
          · obtain ⟨m₂, hm₂⟩ := hm2
            rw [hψ_homog_eq d (j + l) m₂ u b hb hu hgr hm₂]
            -- Since `d + w * j ∉ ℕ`, every monomial of `(φ b).coeff j` has weight strictly `< d + w * j`!
            have hstrict : ∀ n e, e ∈ (((φ ((φ b).coeff j)).coeff l).1.coeff n).support →
                (monoWt p e : ℚ) < (m₂ : ℚ) := by
              by_cases h0 : (φ b).coeff j = 0
              · intro n e he; rw [h0, map_zero, Polynomial.coeff_zero] at he; simp at he
              · have hsupp_ne : (((φ b).coeff j).1.coeff.support.biUnion
                    fun n ↦ (((φ b).coeff j).1.coeff n).support.image (monoWt p)).Nonempty := by
                  have hnsup : ((φ b).coeff j).1.coeff.support.Nonempty := by
                    rw [Finsupp.support_nonempty_iff]
                    intro h; apply h0; apply Subtype.ext; apply LaurentPolynomial.ext; intro m
                    simpa using congrFun (congrArg DFunLike.coe h) m
                  obtain ⟨n, hn⟩ := hnsup
                  obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr (Finsupp.mem_support_iff.mp hn)
                  exact ⟨monoWt p e, Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image_of_mem _ he⟩⟩
                set m₁' := (((φ b).coeff j).1.coeff.support.biUnion
                    fun n ↦ (((φ b).coeff j).1.coeff n).support.image (monoWt p)).max' hsupp_ne
                have hm1'_lt : (m₁' : ℚ) < (d : ℚ) + w * (j : ℚ) := by
                  obtain ⟨n, hn, hmem⟩ := Finset.mem_biUnion.mp (Finset.max'_mem _ hsupp_ne)
                  obtain ⟨e, he, hwe⟩ := Finset.mem_image.mp hmem
                  have hle := hmain_bnd b d hb j n e he
                  rw [hwe] at hle
                  exact lt_of_le_of_ne hle fun heq ↦ hm1 ⟨m₁', heq⟩
                have hb1' : HasDeg2Bound p ((φ b).coeff j) m₁' := fun n e he ↦ by
                  have hn : n ∈ ((φ b).coeff j).1.coeff.support :=
                    Finsupp.mem_support_iff.mpr fun h ↦ by rw [h] at he; simp at he
                  exact_mod_cast Finset.le_max' _ _ (Finset.mem_biUnion.mpr
                    ⟨n, hn, Finset.mem_image_of_mem _ he⟩)
                intro n e he
                have hle := hmain_bnd ((φ b).coeff j) m₁' hb1' l n e he
                have hm2_eq : (m₂ : ℚ) = ((d : ℚ) + w * (j : ℚ)) + w * (l : ℚ) := by
                  rw [hm₂, Nat.cast_add]; ring
                linarith
            symm
            apply Subtype.ext; apply LaurentPolynomial.ext; intro n
            have hnat_C : ∀ hb2 : HasDeg2Bound p ((φ b).coeff (j + l)) m₂,
                (((j + l).choose j : C) * gr2 p m₂ ((φ b).coeff (j + l)) hb2).1.coeff n =
                ((j + l).choose j : Poly2 k) * (gr2 p m₂ ((φ b).coeff (j + l)) hb2).1.coeff n :=
              fun hb2 ↦ by
                change (LaurentPolynomial.C ((j + l).choose j : Poly2 k) * _).coeff n = _
                exact coeff_C_mul_ambL _ _ _
            rw [hnat_C, gr2_coeff]
            ext e
            have hnat_coeff : ∀ (q : Poly2 k), (((j + l).choose j : Poly2 k) * q).coeff e =
                ((j + l).choose j : k) * q.coeff e := fun q ↦ by
              change (MvPolynomial.C ((j + l).choose j : k) * q).coeff e = _
              rw [MvPolynomial.coeff_C_mul]
            rw [hnat_coeff, polyHomog_coeff, Subalgebra.coe_zero, AddMonoidAlgebra.coeff_zero,
              Finsupp.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
            split_ifs with hme
            · by_contra hne
              have hprod : ((((j + l).choose j : B) * (φ b).coeff (j + l)).1.coeff n).coeff e ≠ 0 := by
                have hnat_B : (((j + l).choose j : B) * (φ b).coeff (j + l)).1.coeff n =
                    ((j + l).choose j : Poly2 k) * ((φ b).coeff (j + l)).1.coeff n := by
                  change (LaurentPolynomial.C ((j + l).choose j : Poly2 k) * _).coeff n = _
                  exact coeff_C_mul_ambL _ _ _
                rw [hnat_B, hnat_coeff]
                exact hne
              rw [← hφ.coeff_comp] at hprod
              have hlt := hstrict n e (Finsupp.mem_support_iff.mpr hprod)
              rw [hme] at hlt
              exact lt_irrefl _ hlt
            · simp
          · rw [hψ_homog_of_not_ex hm2, mul_zero]
      conv_lhs => rw [← hsum_homogC c]
      conv_rhs => rw [← hsum_homogC c]
      simp only [map_sum, Polynomial.finsetSum_coeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ hcomp_pure d (homogPartC p d c) (hhomogC_pure d c)
  -- Generators of `C` and their lifts in `B`
  let cx : C := ⟨lx k, Algebra.subset_adjoin (by simp)⟩
  let cy : C := ⟨ly k G0, Algebra.subset_adjoin (by simp)⟩
  let cz : C := ⟨lz k, Algebra.subset_adjoin (by simp)⟩
  let ct : C := ⟨lt k, Algebra.subset_adjoin (by simp)⟩
  have hcx_pure : ∀ n, ∀ e ∈ (cx.1.coeff n).support, monoWt p e = 0 := fun n e he ↦ by
    have hle : (monoWt p e : ℚ) ≤ (0 : ℕ) := hbx0 n e he
    have : monoWt p e = 0 := by exact_mod_cast le_antisymm hle (by positivity)
    exact this
  have hcy_pure : ∀ n, ∀ e ∈ (cy.1.coeff n).support, monoWt p e = W0 := fun n e he ↦ by
    change e ∈ ((ly k G0).coeff n).support at he
    rw [ly, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at he
    split_ifs at he with h
    · exact polyHomog_asanumaG0_homog k p e he
    · simp at he
  have hcz_pure : ∀ n, ∀ e ∈ (cz.1.coeff n).support, monoWt p e = p + 1 := fun n e he ↦ by
    change e ∈ ((lz k).coeff n).support at he
    simp only [lz, LaurentPolynomial.C_apply] at he
    split_ifs at he with h
    · have hX : (MvPolynomial.X 0 : Poly2 k) = MvPolynomial.monomial (Finsupp.single 0 1) 1 := by
        rw [← pow_one (MvPolynomial.X 0), MvPolynomial.X_pow_eq_monomial]
      rw [hX] at he
      have hne := Finsupp.mem_support_iff.mp he
      rw [MvPolynomial.coeff_monomial] at hne
      by_cases h0 : Finsupp.single (0 : Fin 2) 1 = e
      · subst h0; simp [monoWt]
      · exact absurd (ite_eq_right_iff.mpr fun h' ↦ absurd h' h0) hne
    · simp at he
  have hct_pure : ∀ n, ∀ e ∈ (ct.1.coeff n).support, monoWt p e = p := fun n e he ↦ by
    change e ∈ ((lt k).coeff n).support at he
    simp only [lt, LaurentPolynomial.C_apply] at he
    split_ifs at he with h
    · have hX : (MvPolynomial.X 1 : Poly2 k) = MvPolynomial.monomial (Finsupp.single 1 1) 1 := by
        rw [← pow_one (MvPolynomial.X 1), MvPolynomial.X_pow_eq_monomial]
      rw [hX] at he
      have hne := Finsupp.mem_support_iff.mp he
      rw [MvPolynomial.coeff_monomial] at hne
      by_cases h0 : Finsupp.single (1 : Fin 2) 1 = e
      · subst h0; simp [monoWt]
      · exact absurd (ite_eq_right_iff.mpr fun h' ↦ absurd h' h0) hne
    · simp at he
  have hgr_x : gr2 p 0 bx hbx0 = cx := by
    apply Subtype.ext; apply LaurentPolynomial.ext; intro n
    rw [gr2_coeff]; ext e; rw [polyHomog_coeff]
    by_cases hmem : e ∈ (cx.1.coeff n).support
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hcx_pure n e hmem) h]
    · have hc0 : (cx.1.coeff n).coeff e = 0 := Finsupp.notMem_support_iff.mp hmem
      simp [hc0, bx, cx]
  have hgr_y : gr2 p W0 by_ hby0 = cy := by
    apply Subtype.ext; apply LaurentPolynomial.ext; intro n
    rw [gr2_coeff]
    change polyHomog p W0 ((ly k F).coeff n) = (ly k G0).coeff n
    rw [ly, ly, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs
    · exact (polyHomog_asanumaF k p).2
    · exact polyHomog_zero p W0
  have hgr_z : gr2 p (p + 1) bz hbz0 = cz := by
    apply Subtype.ext; apply LaurentPolynomial.ext; intro n
    rw [gr2_coeff]; ext e; rw [polyHomog_coeff]
    by_cases hmem : e ∈ (cz.1.coeff n).support
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hcz_pure n e hmem) h]
    · have hc0 : (cz.1.coeff n).coeff e = 0 := Finsupp.notMem_support_iff.mp hmem
      simp [hc0, bz, cz]
  have hgr_t : gr2 p p bt hbt0 = ct := by
    apply Subtype.ext; apply LaurentPolynomial.ext; intro n
    rw [gr2_coeff]; ext e; rw [polyHomog_coeff]
    by_cases hmem : e ∈ (ct.1.coeff n).support
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hct_pure n e hmem) h]
    · have hc0 : (ct.1.coeff n).coeff e = 0 := Finsupp.notMem_support_iff.mp hmem
      simp [hc0, bt, ct]
  -- Verify `IsNontrivialExpMap ψ` using `w ∈ S_slopes`
  have hψ_nt : IsNontrivialExpMap ψ := by
    have hnt_of : ∀ (gB : B) (gC : C) (dg : ℕ) (hgB : HasDeg2Bound p gB dg)
        (hgC : ∀ n, ∀ e ∈ (gC.1.coeff n).support, monoWt p e = dg),
        gr2 p dg gB hgB = gC → w ∈ slopesOf gB dg → IsNontrivialExpMap ψ := by
      intro gB gC dg hgB hgC hgr hmem
      simp only [slopesOf, Finset.mem_biUnion, Finset.mem_filter, Polynomial.mem_support_iff,
        Finset.mem_image] at hmem
      obtain ⟨j, ⟨_, hjpos⟩, n, hn, e, he, hweq⟩ := hmem
      have hj_ne : (j : ℚ) ≠ 0 := by positivity
      have hm_eq : (monoWt p e : ℚ) = (dg : ℚ) + w * (j : ℚ) := by
        rw [← hweq, div_mul_cancel₀ _ hj_ne]; ring
      refine ⟨gC, fun h ↦ ?_⟩
      have hj := congrArg (fun P : C[X] ↦ ((P.coeff j).1.coeff n).coeff e) h
      rw [show (ψ gC).coeff j = ψ_coeff gC j from rfl, hψ_coeff_pure dg j gC hgC,
        hψ_homog_eq dg j (monoWt p e) gC gB hgB hgC hgr hm_eq, gr2_coeff, polyHomog_coeff,
        ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h'), Polynomial.coeff_C,
        ite_eq_right_iff.mpr fun h' ↦ absurd h' (Nat.ne_of_gt hjpos)] at hj
      exact Finsupp.mem_support_iff.mp he (by simpa using hj)
    simp only [S_slopes, Finset.mem_union] at hw_mem
    rcases hw_mem with ((h | h) | h) | h
    · exact hnt_of bx cx 0 hbx0 hcx_pure hgr_x h
    · exact hnt_of by_ cy W0 hby0 hcy_pure hgr_y h
    · exact hnt_of bz cz (p + 1) hbz0 hcz_pure hgr_z h
    · exact hnt_of bt ct p hbt0 hct_pure hgr_t h
  -- Verify `cy ∈ expInvariants ψ`
  have hcy_inv : cy ∈ expInvariants ψ := by
    change ψ cy = Polynomial.C cy
    apply Polynomial.ext; intro j
    cases j with
    | zero => rw [hψ_exp.coeff_zero, Polynomial.coeff_C_zero]
    | succ j =>
      rw [Polynomial.coeff_C_succ, show (ψ cy).coeff (j + 1) = ψ_coeff cy (j + 1) from rfl,
        hψ_coeff_pure W0 (j + 1) cy hcy_pure]
      by_cases hm : ∃ m : ℕ, (m : ℚ) = (W0 : ℚ) + w * ((j + 1 : ℕ) : ℚ)
      · obtain ⟨m, hm⟩ := hm
        rw [hψ_homog_eq W0 (j + 1) m cy by_ hby0 hcy_pure hgr_y hm]
        have hy' : φ by_ = Polynomial.C by_ := hy
        apply Subtype.ext; apply LaurentPolynomial.ext; intro n
        rw [gr2_coeff, hy', Polynomial.coeff_C_succ]; simp [polyHomog_zero]
      · exact hψ_homog_of_not_ex hm
  exact ⟨ψ, hψ_exp, hψ_nt, hcy_inv⟩

end Homogenizations

/-! ### Section 6: Case I (no exponential map on `C` fixing both `x` and `y`) and Irreducibility of `Z^p + T^(p+1)` -/

section CaseIAndIrreducibility

private theorem coeff_comp_X_pow {K : Type*} [CommRing K] {p : ℕ} (hp : 0 < p)
    (g : K[X]) (n : ℕ) :
    (g.comp (Polynomial.X ^ p)).coeff n = if p ∣ n then g.coeff (n / p) else 0 := by
  induction g using Polynomial.induction_on' with
  | add u v hu hv =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hu, hv]
    split_ifs <;> simp
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left m hp]
      by_cases hmk : k = m
      · subst hmk; simp
      · have hne : p * m ≠ p * k := fun h ↦ hmk (Nat.eq_of_mul_eq_mul_left hp h).symm
        simp [hmk, hne]
    · have hne : n ≠ p * k := fun h ↦ hd ⟨k, h⟩
      simp [hd, hne]

private theorem comp_X_pow_injective {K : Type*} [CommRing K] {p : ℕ} (hp : 0 < p) :
    Function.Injective (fun g : K[X] ↦ g.comp (Polynomial.X ^ p)) := by
  intro g₁ g₂ h
  apply Polynomial.ext; intro k
  have hk := congrArg (fun P : K[X] ↦ P.coeff (p * k)) h
  simp only [coeff_comp_X_pow hp, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left k hp] at hk
  exact hk

private theorem exists_comp_X_pow_of_derivative_eq_zero {K : Type*} [Field K] {p : ℕ}
    [hp : Fact p.Prime] [CharP K p] (f : K[X]) (hf : Polynomial.derivative f = 0) :
    ∃ g : K[X], f = g.comp (Polynomial.X ^ p) := by
  have hcoeff0 : ∀ n : ℕ, ¬ p ∣ n → f.coeff n = 0 := by
    intro n hnd
    have hn0 : n ≠ 0 := fun h ↦ hnd (h ▸ dvd_zero p)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have hder := congrArg (fun P : K[X] ↦ P.coeff m) hf
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hder
    have hcast : ((m + 1 : ℕ) : K) ≠ 0 := by
      intro h0
      exact hnd ((CharP.cast_eq_zero_iff K p (m + 1)).mp h0)
    have hmul : ((m + 1 : ℕ) : K) * f.coeff (m + 1) = 0 := by
      simpa [mul_comm] using hder
    exact (mul_eq_zero.mp hmul).resolve_left hcast
  let g : K[X] := Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff
    (Finsupp.onFinset (Finset.range (f.natDegree + 1)) (fun k ↦ f.coeff (p * k))
      (fun k hk ↦ by
        rw [Finset.mem_range]
        by_contra hge
        have hlt : f.natDegree < p * k := by
          have hp2 : 2 ≤ p := hp.out.two_le
          nlinarith
        exact hk (Polynomial.coeff_eq_zero_of_natDegree_lt hlt))))
  refine ⟨g, ?_⟩
  apply Polynomial.ext; intro n
  rw [coeff_comp_X_pow hp.out.pos g n]
  split_ifs with hd
  · change f.coeff n = f.coeff (p * (n / p))
    rw [Nat.mul_div_cancel' hd]
  · exact hcoeff0 n hd

private theorem derivative_aeval_poly2_of_snd_zero {K : Type*} [CommRing K]
    (pz pt : K[X]) (hpt : Polynomial.derivative pt = 0) (Q : Poly2 K) :
    ∃ R : K[X], Polynomial.derivative (MvPolynomial.aeval ![pz, pt] Q) = R * Polynomial.derivative pz := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, ?_⟩
    simp [Polynomial.derivative_C]
  | add P Q hP hQ =>
    obtain ⟨R₁, hR₁⟩ := hP
    obtain ⟨R₂, hR₂⟩ := hQ
    refine ⟨R₁ + R₂, ?_⟩
    rw [map_add, map_add, hR₁, hR₂, add_mul]
  | mul_X P i hP =>
    obtain ⟨R, hR⟩ := hP
    rw [map_mul, Polynomial.derivative_mul, hR]
    fin_cases i
    · refine ⟨R * pz + MvPolynomial.aeval ![pz, pt] P, ?_⟩
      simp only [Fin.zero_eta, MvPolynomial.aeval_X, Matrix.cons_val_zero]
      ring
    · refine ⟨R * pt, ?_⟩
      simp only [Fin.mk_one, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
        hpt, mul_zero, add_zero]
      ring

private theorem no_poly_rel_charP {K : Type*} [Field K] {p : ℕ}
    [hp : Fact p.Prime] [CharP K p] (pz pt : K[X]) (c : K)
    (hc_eq : pz ^ p + pt ^ (p + 1) = Polynomial.C c)
    (hX_mem : ∃ Q : Poly2 K, Polynomial.X = MvPolynomial.aeval ![pz, pt] Q) :
    False := by
  have hp0 : ((p : ℕ) : K) = 0 := CharP.cast_eq_zero K p
  have hp1 : ((p + 1 : ℕ) : K) = 1 := by rw [Nat.cast_add, Nat.cast_one, hp0, zero_add]
  -- Differentiate `pz^p + pt^(p+1) = C c` to get `pt' = 0`
  have hpt_der : Polynomial.derivative pt = 0 := by
    have hder := congrArg Polynomial.derivative hc_eq
    rw [map_add, Polynomial.derivative_pow, Polynomial.derivative_pow, Polynomial.derivative_C,
      hp0, hp1, map_zero, map_one] at hder
    simp only [zero_mul, one_mul, zero_add, Nat.add_sub_cancel] at hder
    rcases mul_eq_zero.mp hder with hpt0 | hder0
    · have hpt_zero : pt = 0 := eq_zero_of_pow_eq_zero hpt0
      rw [hpt_zero, map_zero]
    · exact hder0
  obtain ⟨Q, hQ⟩ := hX_mem
  obtain ⟨R, hR⟩ := derivative_aeval_poly2_of_snd_zero pz pt hpt_der Q
  rw [← hQ, Polynomial.derivative_X] at hR
  -- `1 = R * pz'`, so `pz' = C c₁` with `c₁ ≠ 0`
  have hpz'_ne : Polynomial.derivative pz ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hR; exact one_ne_zero hR
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hR; exact one_ne_zero hR
  have hpz'_deg : (Polynomial.derivative pz).natDegree = 0 := by
    have hdeg := congrArg Polynomial.natDegree hR
    rw [Polynomial.natDegree_one, Polynomial.natDegree_mul hR_ne hpz'_ne] at hdeg
    omega
  set c₁ : K := (Polynomial.derivative pz).coeff 0
  have hpz'_eq : Polynomial.derivative pz = Polynomial.C c₁ :=
    Polynomial.eq_C_of_natDegree_eq_zero hpz'_deg
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hpz'_ne (by rw [hpz'_eq, h0, map_zero])
  -- Write `pt = h.comp (X^p)` and `pz = C c₁ * X + g.comp (X^p)`
  obtain ⟨h, hh⟩ := exists_comp_X_pow_of_derivative_eq_zero pt hpt_der
  have hpz_sub_der : Polynomial.derivative (pz - Polynomial.C c₁ * Polynomial.X) = 0 := by
    rw [map_sub, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X, mul_one, hpz'_eq, sub_self]
  obtain ⟨g, hg⟩ := exists_comp_X_pow_of_derivative_eq_zero _ hpz_sub_der
  have hpz_eq : pz = Polynomial.C c₁ * Polynomial.X + g.comp (Polynomial.X ^ p) :=
    eq_add_of_sub_eq' hg
  -- Substitute into `pz^p + pt^(p+1) = C c` and cancel `.comp (X^p)`
  have hcomp_eq : (Polynomial.C (c₁ ^ p) * Polynomial.X + g ^ p + h ^ (p + 1)).comp (Polynomial.X ^ p) =
      (Polynomial.C c).comp (Polynomial.X ^ p) := by
    rw [Polynomial.add_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_comp, Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.C_comp]
    rw [← hh, ← hc_eq, hpz_eq, add_pow_char (p := p), mul_pow, ← Polynomial.C_pow]
  have heq : Polynomial.C (c₁ ^ p) * Polynomial.X + g ^ p + h ^ (p + 1) = Polynomial.C c :=
    comp_X_pow_injective hp.out.pos hcomp_eq
  -- Differentiate `C (c₁^p) * X + g^p + h^(p+1) = C c`
  have hder2 := congrArg Polynomial.derivative heq
  rw [map_add, map_add, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_X, mul_one, Polynomial.derivative_pow, Polynomial.derivative_pow,
    Polynomial.derivative_C, hp0, hp1, map_zero, map_one] at hder2
  simp only [zero_mul, one_mul, add_zero, Nat.add_sub_cancel] at hder2
  have hprod : h ^ p * Polynomial.derivative h = -Polynomial.C (c₁ ^ p) :=
    eq_neg_of_add_eq_zero_right hder2
  have hrhs_ne : -Polynomial.C (c₁ ^ p) ≠ 0 := by
    rw [neg_ne_zero, Polynomial.C_ne_zero]
    exact pow_ne_zero p hc₁_ne
  have hh_ne : h ≠ 0 := fun h0 ↦ hrhs_ne (by rw [← hprod, h0, zero_pow hp.out.ne_zero, zero_mul])
  have hh'_ne : Polynomial.derivative h ≠ 0 := fun h0 ↦ hrhs_ne (by rw [← hprod, h0, mul_zero])
  have hdeg2 := congrArg Polynomial.natDegree hprod
  rw [Polynomial.natDegree_mul (pow_ne_zero p hh_ne) hh'_ne, Polynomial.natDegree_pow,
    Polynomial.natDegree_neg, Polynomial.natDegree_C] at hdeg2
  have hh_deg : h.natDegree = 0 := by
    have : p * h.natDegree = 0 := by omega
    exact (mul_eq_zero.mp this).resolve_left hp.out.ne_zero
  have hh_C : h = Polynomial.C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hh_deg
  exact hh'_ne (by rw [hh_C, Polynomial.derivative_C])

/-- **Case I**: On a 4-generated `k`-algebra domain `R` satisfying `rx^2 * ry = (rz^p + rt^(p+1))^p`
over any field `k` of characteristic `p`, there is NO nontrivial exponential map fixing both `rx` and `ry`. -/
private theorem no_expMap_fixing_x_and_y {k R : Type*} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] {p : ℕ} [hp : Fact p.Prime] [CharP k p] {rx ry rz rt : R}
    (hgen : Algebra.adjoin k ({rx, ry, rz, rt} : Set R) = ⊤)
    (hrel : rx ^ 2 * ry = (rz ^ p + rt ^ (p + 1)) ^ p)
    {φ : R →ₐ[k] R[X]} (hφ : IsExpMap k R φ) (hnt : IsNontrivialExpMap φ)
    (hx : rx ∈ expInvariants φ) (hy : ry ∈ expInvariants φ) :
    False := by
  classical
  let F := FractionRing R
  let ι : R →+* F := algebraMap R F
  obtain ⟨K, D, hK_mem, hD_mem, ⟨e⟩⟩ := expMap_localize_miyanishi (R := R) (p := p) hφ hnt
  let ιkK : k →+* K :=
    { toFun := fun c ↦ ⟨ι (algebraMap k R c), (hK_mem _).mpr ⟨algebraMap k R c, 1,
        by change φ (algebraMap k R c) = Polynomial.C (algebraMap k R c); exact φ.commutes c,
        (expInvariants φ).one_mem, one_ne_zero, by simp [ι, F]⟩⟩
      map_one' := by apply Subtype.ext; simp [ι]
      map_mul' := fun a b ↦ by apply Subtype.ext; simp [ι]
      map_zero' := by apply Subtype.ext; simp [ι]
      map_add' := fun a b ↦ by apply Subtype.ext; simp [ι] }
  have hCharK : CharP K p := charP_of_injective_ringHom ιkK.injective p
  let ιD : R →+* D :=
    { toFun := fun r ↦ ⟨ι r, (hD_mem _).mpr ⟨r, 1, (expInvariants φ).one_mem, one_ne_zero, by simp [ι, F]⟩⟩
      map_one' := by apply Subtype.ext; simp [ι]
      map_mul' := fun a b ↦ by apply Subtype.ext; simp [ι]
      map_zero' := by apply Subtype.ext; simp [ι]
      map_add' := fun a b ↦ by apply Subtype.ext; simp [ι] }
  let kx : K := ⟨ι rx, (hK_mem _).mpr ⟨rx, 1, hx, (expInvariants φ).one_mem, one_ne_zero, by simp [ι, F]⟩⟩
  let ky : K := ⟨ι ry, (hK_mem _).mpr ⟨ry, 1, hy, (expInvariants φ).one_mem, one_ne_zero, by simp [ι, F]⟩⟩
  have hkx_eq : algebraMap K D kx = ιD rx := by apply Subtype.ext; rfl
  have hky_eq : algebraMap K D ky = ιD ry := by apply Subtype.ext; rfl
  let pz : K[X] := e.symm (ιD rz)
  let pt : K[X] := e.symm (ιD rt)
  have hrel_KX : Polynomial.C (kx ^ 2 * ky) = (pz ^ p + pt ^ (p + 1)) ^ p := by
    have h1 := congrArg (fun r : R ↦ e.symm (ιD r)) hrel
    have hlhs : e.symm (ιD (rx ^ 2 * ry)) = Polynomial.C (kx ^ 2 * ky) := by
      have hD_eq : ιD (rx ^ 2 * ry) = algebraMap K D (kx ^ 2 * ky) := by
        rw [map_mul, map_pow, ← hkx_eq, ← hky_eq, ← map_pow, ← map_mul]
      rw [hD_eq, e.symm.commutes]
      rfl
    have hrhs : e.symm (ιD ((rz ^ p + rt ^ (p + 1)) ^ p)) = (pz ^ p + pt ^ (p + 1)) ^ p := by
      rw [map_pow, map_add, map_pow, map_pow, map_pow, map_add, map_pow, map_pow]
    rw [hlhs, hrhs] at h1
    exact h1
  obtain ⟨c, hc_eq⟩ : ∃ c : K, pz ^ p + pt ^ (p + 1) = Polynomial.C c := by
    set u := pz ^ p + pt ^ (p + 1)
    by_cases hu : u = 0
    · exact ⟨0, by rw [hu, map_zero]⟩
    · have hdeg : (u ^ p).natDegree = 0 := by
        rw [← hrel_KX, Polynomial.natDegree_C]
      rw [Polynomial.natDegree_pow] at hdeg
      have hu_deg : u.natDegree = 0 := (mul_eq_zero.mp hdeg).resolve_left hp.out.ne_zero
      exact ⟨u.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hu_deg⟩
  have hX_mem : ∃ Q : Poly2 K, Polynomial.X = MvPolynomial.aeval ![pz, pt] Q := by
    let S_img : Subalgebra K K[X] := (MvPolynomial.aeval ![pz, pt]).range
    have hR_in : ∀ r : R, e.symm (ιD r) ∈ S_img := by
      intro r
      have hr : r ∈ Algebra.adjoin k ({rx, ry, rz, rt} : Set R) := hgen.symm ▸ Algebra.mem_top
      induction hr using Algebra.adjoin_induction with
      | mem u hu =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with h | h | h | h
        · rw [h, ← hkx_eq, e.symm.commutes]; exact S_img.algebraMap_mem kx
        · rw [h, ← hky_eq, e.symm.commutes]; exact S_img.algebraMap_mem ky
        · rw [h]; exact ⟨MvPolynomial.X 0, by simp [pz]⟩
        · rw [h]; exact ⟨MvPolynomial.X 1, by simp [pt]⟩
      | algebraMap c =>
        have hcm : ιD (algebraMap k R c) = algebraMap K D (ιkK c) := by apply Subtype.ext; rfl
        rw [hcm, e.symm.commutes]
        exact S_img.algebraMap_mem (ιkK c)
      | add u v _ _ ihu ihv => rw [map_add, map_add]; exact S_img.add_mem ihu ihv
      | mul u v _ _ ihu ihv => rw [map_mul, map_mul]; exact S_img.mul_mem ihu ihv
    obtain ⟨r, s, hs, hs0, hxD⟩ := (hD_mem (e Polynomial.X).1).mp (e Polynomial.X).2
    let ksinv : K := ⟨(ι s)⁻¹, (hK_mem _).mpr ⟨1, s, (expInvariants φ).one_mem, hs, hs0,
      by rw [inv_eq_one_div, map_one]⟩⟩
    have hxD_eq : e Polynomial.X = algebraMap K D ksinv * ιD r := by
      apply Subtype.ext
      change (e Polynomial.X).1 = (ι s)⁻¹ * ι r
      rw [hxD, div_eq_inv_mul]
    have hX_eq : Polynomial.X = algebraMap K K[X] ksinv * e.symm (ιD r) := by
      have := congrArg e.symm hxD_eq
      rw [e.symm_apply_apply, map_mul, e.symm.commutes] at this
      exact this
    have hX_in : Polynomial.X ∈ S_img := by
      rw [hX_eq]
      exact S_img.mul_mem (S_img.algebraMap_mem ksinv) (hR_in r)
    obtain ⟨Q, hQ⟩ := hX_in
    exact ⟨Q, hQ.symm⟩
  exact no_poly_rel_charP pz pt c hc_eq hX_mem

/-- `Z ^ p + T ^ (p + 1)` is irreducible in `k[Z, T]` for every field `k` and prime `p`. -/
private theorem zp_add_tpp1_irreducible {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime] :
    Irreducible ((MvPolynomial.X 0 : Poly2 k) ^ p + (MvPolynomial.X 1 : Poly2 k) ^ (p + 1)) := by
  classical
  set P : Poly2 k := MvPolynomial.X 0 ^ p + MvPolynomial.X 1 ^ (p + 1)
  set wP : ℕ := p * (p + 1)
  have hp_pos : 0 < p := hp.out.pos
  have he01 : (Finsupp.single (0 : Fin 2) p) ≠ Finsupp.single (1 : Fin 2) (p + 1) := by
    intro h
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    simp at h0
    omega
  have hP_coeff : ∀ e : Fin 2 →₀ ℕ,
      P.coeff e = (if e = Finsupp.single 0 p then 1 else 0) +
        (if e = Finsupp.single 1 (p + 1) then 1 else 0) := fun e ↦ by
    simp only [P, MvPolynomial.X_pow_eq_monomial, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_monomial, eq_comm]
  have hP_ne : P ≠ 0 := by
    intro h0
    have h := congrArg (fun Q : Poly2 k ↦ Q.coeff (Finsupp.single 0 p)) h0
    rw [hP_coeff, ite_eq_left_iff.mpr fun h' ↦ absurd rfl h',
      ite_eq_right_iff.mpr fun h' ↦ absurd h' he01, add_zero] at h
    simp at h
  have hP_wt : ∀ e ∈ P.support, monoWt p e = wP := by
    intro e he
    have hne := Finsupp.mem_support_iff.mp he
    rw [hP_coeff] at hne
    by_cases h1 : e = Finsupp.single 0 p
    · subst h1; simp [monoWt, wP, mul_comm]
    · by_cases h2 : e = Finsupp.single 1 (p + 1)
      · subst h2; simp [monoWt, wP]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2] at hne
        exact absurd (add_zero 0) hne
  have hnot_unit : ¬ IsUnit P := by
    rintro ⟨u, hu⟩
    have hmul : P * (u⁻¹ : (Poly2 k)ˣ).1 = 1 := by rw [← hu]; exact u.mul_inv
    let evZ : Poly2 k →ₐ[k] k[X] := MvPolynomial.aeval ![Polynomial.X, 0]
    have h1 := congrArg evZ hmul
    rw [map_mul, map_one] at h1
    have hevP : evZ P = Polynomial.X ^ p := by
      simp [evZ, P, zero_pow (Nat.succ_ne_zero p)]
    rw [hevP] at h1
    have hdeg := congrArg Polynomial.natDegree h1
    have hv_ne : evZ (u⁻¹ : (Poly2 k)ˣ).1 ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at h1; exact zero_ne_one h1
    rw [Polynomial.natDegree_mul (pow_ne_zero p Polynomial.X_ne_zero) hv_ne,
      Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
    omega
  refine ⟨hnot_unit, fun A B hAB ↦ ?_⟩
  have hA_ne : A ≠ 0 := fun h0 ↦ hP_ne (by rw [hAB, h0, zero_mul])
  have hB_ne : B ≠ 0 := fun h0 ↦ hP_ne (by rw [hAB, h0, mul_zero])
  have hAsup : A.support.Nonempty := MvPolynomial.support_nonempty.mpr hA_ne
  have hBsup : B.support.Nonempty := MvPolynomial.support_nonempty.mpr hB_ne
  set wA_max := (A.support.image (monoWt p)).max' (hAsup.image _)
  set wB_max := (B.support.image (monoWt p)).max' (hBsup.image _)
  set wA_min := (A.support.image (monoWt p)).min' (hAsup.image _)
  set wB_min := (B.support.image (monoWt p)).min' (hBsup.image _)
  -- Top weight part is nonzero, so `wA_max + wB_max = wP`
  have hA_bnd : HasPolyWtBound p A wA_max := fun e he ↦ by
    exact_mod_cast Finset.le_max' _ _ (Finset.mem_image_of_mem _ he)
  have hB_bnd : HasPolyWtBound p B wB_max := fun e he ↦ by
    exact_mod_cast Finset.le_max' _ _ (Finset.mem_image_of_mem _ he)
  have htop_A : polyHomog p wA_max A ≠ 0 := by
    obtain ⟨e, he, hwe⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hAsup.image (monoWt p)))
    intro h0
    have h := congrArg (fun Q : Poly2 k ↦ Q.coeff e) h0
    rw [polyHomog_coeff, ite_eq_left_iff.mpr fun h' ↦ absurd hwe h'] at h
    exact Finsupp.mem_support_iff.mp he (by simpa using h)
  have htop_B : polyHomog p wB_max B ≠ 0 := by
    obtain ⟨e, he, hwe⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hBsup.image (monoWt p)))
    intro h0
    have h := congrArg (fun Q : Poly2 k ↦ Q.coeff e) h0
    rw [polyHomog_coeff, ite_eq_left_iff.mpr fun h' ↦ absurd hwe h'] at h
    exact Finsupp.mem_support_iff.mp he (by simpa using h)
  have hmax_eq : wA_max + wB_max = wP := by
    have hne : polyHomog p (wA_max + wB_max) P ≠ 0 := by
      rw [hAB, polyHomog_mul_of_bound hA_bnd hB_bnd]
      exact mul_ne_zero htop_A htop_B
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hne
    have hce := Finsupp.mem_support_iff.mp he
    rw [polyHomog_coeff] at hce
    have hw : monoWt p e = wA_max + wB_max := by
      by_contra h; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at hce; exact hce rfl
    rw [ite_eq_left_iff.mpr fun h' ↦ absurd hw h'] at hce
    exact hw.symm.trans (hP_wt e (Finsupp.mem_support_iff.mpr hce))
  -- Bottom weight part is nonzero, so `wA_min + wB_min = wP`
  have hbot_A : polyHomog p wA_min A ≠ 0 := by
    obtain ⟨e, he, hwe⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hAsup.image (monoWt p)))
    intro h0
    have h := congrArg (fun Q : Poly2 k ↦ Q.coeff e) h0
    rw [polyHomog_coeff, ite_eq_left_iff.mpr fun h' ↦ absurd hwe h'] at h
    exact Finsupp.mem_support_iff.mp he (by simpa using h)
  have hbot_B : polyHomog p wB_min B ≠ 0 := by
    obtain ⟨e, he, hwe⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hBsup.image (monoWt p)))
    intro h0
    have h := congrArg (fun Q : Poly2 k ↦ Q.coeff e) h0
    rw [polyHomog_coeff, ite_eq_left_iff.mpr fun h' ↦ absurd hwe h'] at h
    exact Finsupp.mem_support_iff.mp he (by simpa using h)
  have hbot_mul : polyHomog p (wA_min + wB_min) (A * B) =
      polyHomog p wA_min A * polyHomog p wB_min B := by
    ext e
    rw [polyHomog_coeff]
    by_cases hwe : monoWt p e = wA_min + wB_min
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hwe h', MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hadd : x.1 + x.2 = e := Finset.mem_antidiagonal.mp hx
      have hwt_add : monoWt p x.1 + monoWt p x.2 = wA_min + wB_min := by
        rw [← monoWt_add, hadd, hwe]
      rw [polyHomog_coeff, polyHomog_coeff]
      by_cases hx1 : A.coeff x.1 = 0
      · simp [hx1]
      · by_cases hx2 : B.coeff x.2 = 0
        · simp [hx2]
        · have h1 : wA_min ≤ monoWt p x.1 :=
            Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hx1))
          have h2 : wB_min ≤ monoWt p x.2 :=
            Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hx2))
          have heq1 : monoWt p x.1 = wA_min := by omega
          have heq2 : monoWt p x.2 = wB_min := by omega
          simp [heq1, heq2]
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hwe, MvPolynomial.coeff_mul]
      symm; refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hadd : x.1 + x.2 = e := Finset.mem_antidiagonal.mp hx
      rw [polyHomog_coeff, polyHomog_coeff]
      split_ifs with h1 h2
      · exfalso; apply hwe; rw [← hadd, monoWt_add, h1, h2]
      · simp
      · simp
      · simp
  have hmin_eq : wA_min + wB_min = wP := by
    have hne : polyHomog p (wA_min + wB_min) P ≠ 0 := by
      rw [hAB, hbot_mul]; exact mul_ne_zero hbot_A hbot_B
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hne
    have hce := Finsupp.mem_support_iff.mp he
    rw [polyHomog_coeff] at hce
    have hw : monoWt p e = wA_min + wB_min := by
      by_contra h; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at hce; exact hce rfl
    rw [ite_eq_left_iff.mpr fun h' ↦ absurd hw h'] at hce
    exact hw.symm.trans (hP_wt e (Finsupp.mem_support_iff.mpr hce))
  have hA_le : wA_min ≤ wA_max :=
    Finset.min'_le _ _ (Finset.max'_mem _ (hAsup.image (monoWt p)))
  have hB_le : wB_min ≤ wB_max :=
    Finset.min'_le _ _ (Finset.max'_mem _ (hBsup.image (monoWt p)))
  have hA_pure : ∀ e ∈ A.support, monoWt p e = wA_max := fun e he ↦ by
    have h1 : wA_min ≤ monoWt p e := Finset.min'_le _ _ (Finset.mem_image_of_mem _ he)
    have h2 : monoWt p e ≤ wA_max := Finset.le_max' _ _ (Finset.mem_image_of_mem _ he)
    omega
  have hB_pure : ∀ e ∈ B.support, monoWt p e = wB_max := fun e he ↦ by
    have h1 : wB_min ≤ monoWt p e := Finset.min'_le _ _ (Finset.mem_image_of_mem _ he)
    have h2 : monoWt p e ≤ wB_max := Finset.le_max' _ _ (Finset.mem_image_of_mem _ he)
    omega
  -- Evaluate at `(X, 0)` and `(0, X)` in `k[X]`
  let evZ : Poly2 k →ₐ[k] k[X] := MvPolynomial.aeval ![Polynomial.X, 0]
  let evT : Poly2 k →ₐ[k] k[X] := MvPolynomial.aeval ![0, Polynomial.X]
  have hevZ_coeff : ∀ (Q : Poly2 k) (m : ℕ), (evZ Q).coeff m = Q.coeff (Finsupp.single 0 m) := by
    intro Q m
    induction Q using MvPolynomial.induction_on' with
    | monomial e a =>
      simp only [evZ, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.coeff_monomial]
      by_cases he1 : e 1 = 0
      · rw [he1, pow_zero, mul_one, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow]
        have he_eq : e = Finsupp.single 0 (e 0) := by
          ext i; fin_cases i
          · simp
          · simp [he1]
        by_cases hm : m = e 0
        · subst hm; simp [← he_eq]
        · have hne : e ≠ Finsupp.single 0 m := fun h ↦ hm (by simpa using congrArg (fun f ↦ f 0) h.symm)
          simp [hm, hne]
      · rw [zero_pow he1, mul_zero, mul_zero, Polynomial.coeff_zero]
        have hne : e ≠ Finsupp.single 0 m := fun h ↦ he1 (by simpa using congrArg (fun f ↦ f 1) h)
        simp [hne]
    | add u v hu hv =>
      rw [map_add, Polynomial.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hu, hv]
  have hevT_coeff : ∀ (Q : Poly2 k) (m : ℕ), (evT Q).coeff m = Q.coeff (Finsupp.single 1 m) := by
    intro Q m
    induction Q using MvPolynomial.induction_on' with
    | monomial e a =>
      simp only [evT, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.coeff_monomial]
      by_cases he0 : e 0 = 0
      · rw [he0, pow_zero, one_mul, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow]
        have he_eq : e = Finsupp.single 1 (e 1) := by
          ext i; fin_cases i
          · simp [he0]
          · simp
        by_cases hm : m = e 1
        · subst hm; simp [← he_eq]
        · have hne : e ≠ Finsupp.single 1 m := fun h ↦ hm (by simpa using congrArg (fun f ↦ f 1) h.symm)
          simp [hm, hne]
      · rw [zero_pow he0, zero_mul, mul_zero, Polynomial.coeff_zero]
        have hne : e ≠ Finsupp.single 1 m := fun h ↦ he0 (by simpa using congrArg (fun f ↦ f 0) h)
        simp [hne]
    | add u v hu hv =>
      rw [map_add, Polynomial.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hu, hv]
  have hAB_Z : evZ A * evZ B = Polynomial.X ^ p := by
    rw [← map_mul, ← hAB]; simp [evZ, P, zero_pow (Nat.succ_ne_zero p)]
  have hAB_T : evT A * evT B = Polynomial.X ^ (p + 1) := by
    rw [← map_mul, ← hAB]; simp [evT, P, zero_pow hp.out.ne_zero]
  have hevZA_ne : evZ A ≠ 0 := fun h0 ↦
    pow_ne_zero p Polynomial.X_ne_zero (by rw [← hAB_Z, h0, zero_mul])
  have hevZB_ne : evZ B ≠ 0 := fun h0 ↦
    pow_ne_zero p Polynomial.X_ne_zero (by rw [← hAB_Z, h0, mul_zero])
  have hevTA_ne : evT A ≠ 0 := fun h0 ↦
    pow_ne_zero (p + 1) Polynomial.X_ne_zero (by rw [← hAB_T, h0, zero_mul])
  set d₁ := (evZ A).natDegree
  set e₁ := (evT A).natDegree
  have hd₁_le : d₁ ≤ p := by
    have h := congrArg Polynomial.natDegree hAB_Z
    rw [Polynomial.natDegree_mul hevZA_ne hevZB_ne, Polynomial.natDegree_X_pow] at h
    omega
  have hwA_Z : wA_max = (p + 1) * d₁ := by
    have hlc : (evZ A).coeff d₁ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hevZA_ne
    rw [hevZ_coeff] at hlc
    have hmem : Finsupp.single (0 : Fin 2) d₁ ∈ A.support := Finsupp.mem_support_iff.mpr hlc
    have hw := hA_pure _ hmem
    simpa [monoWt] using hw.symm
  have hwA_T : wA_max = p * e₁ := by
    have hlc : (evT A).coeff e₁ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hevTA_ne
    rw [hevT_coeff] at hlc
    have hmem : Finsupp.single (1 : Fin 2) e₁ ∈ A.support := Finsupp.mem_support_iff.mpr hlc
    have hw := hA_pure _ hmem
    simpa [monoWt] using hw.symm
  have hcop : Nat.Coprime p (p + 1) := by
    simp
  have hdvd : p ∣ d₁ := hcop.dvd_of_dvd_mul_left ⟨e₁, by rw [← hwA_T, hwA_Z]⟩
  have hcases : d₁ = 0 ∨ d₁ = p := by
    obtain ⟨m, hm⟩ := hdvd
    rcases m with _ | _ | m
    · left; omega
    · right; omega
    · exfalso; nlinarith
  have hisUnit_of_wt0 : ∀ Q : Poly2 k, Q ≠ 0 → (∀ e ∈ Q.support, monoWt p e = 0) → IsUnit Q := by
    intro Q hQ0 hQwt
    have hQeq : Q = MvPolynomial.C (Q.coeff 0) := by
      ext e
      rw [MvPolynomial.coeff_C]
      by_cases he0 : e = 0
      · subst he0; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm he0]
        by_contra hne
        have h0 := hQwt e (Finsupp.mem_support_iff.mpr hne)
        simp only [monoWt] at h0
        apply he0; ext i; fin_cases i <;> simp <;> nlinarith
    have hc0 : Q.coeff 0 ≠ 0 := fun h ↦ hQ0 (by rw [hQeq, h, map_zero])
    rw [hQeq]
    exact (IsUnit.mk0 (Q.coeff 0) hc0).map MvPolynomial.C
  rcases hcases with hd0 | hdp
  · left
    exact hisUnit_of_wt0 A hA_ne fun e he ↦ by rw [hA_pure e he, hwA_Z, hd0, mul_zero]
  · right
    have hwB0 : wB_max = 0 := by
      have : wA_max = wP := by change wA_max = p * (p + 1); rw [hwA_Z, hdp, mul_comm]
      omega
    exact hisUnit_of_wt0 B hB_ne fun e he ↦ by rw [hB_pure e he, hwB0]

end CaseIAndIrreducibility

/-! ### Section 7: Dual-number obstruction, `f`-adic initial form, Lemma 3.5, and Main Theorem -/

section FAdicAndDual3

/-! #### Part 7a: The 3-dimensional local ring `Dual3 L = L[ε₁, ε₂]/(ε₁, ε₂)²` -/

/-- The 3-dimensional local `L`-algebra `L[ε₁, ε₂]/(ε₁, ε₂)²` on triples `(a0, a1, a2)`. -/
@[ext]
private structure Dual3 (L : Type*) where
  a0 : L
  a1 : L
  a2 : L

private instance instZeroDual3 {L : Type*} [Zero L] : Zero (Dual3 L) := ⟨⟨0, 0, 0⟩⟩
private instance instOneDual3 {L : Type*} [Zero L] [One L] : One (Dual3 L) := ⟨⟨1, 0, 0⟩⟩
private instance instAddDual3 {L : Type*} [Add L] : Add (Dual3 L) :=
  ⟨fun x y ↦ ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2⟩⟩
private instance instNegDual3 {L : Type*} [Neg L] : Neg (Dual3 L) :=
  ⟨fun x ↦ ⟨-x.a0, -x.a1, -x.a2⟩⟩
private instance instSubDual3 {L : Type*} [Sub L] : Sub (Dual3 L) :=
  ⟨fun x y ↦ ⟨x.a0 - y.a0, x.a1 - y.a1, x.a2 - y.a2⟩⟩
private instance instMulDual3 {L : Type*} [Add L] [Mul L] : Mul (Dual3 L) :=
  ⟨fun x y ↦ ⟨x.a0 * y.a0, x.a0 * y.a1 + x.a1 * y.a0, x.a0 * y.a2 + x.a2 * y.a0⟩⟩

@[simp] private theorem dual3_zero_a0 {L : Type*} [Zero L] : (0 : Dual3 L).a0 = 0 := rfl
@[simp] private theorem dual3_zero_a1 {L : Type*} [Zero L] : (0 : Dual3 L).a1 = 0 := rfl
@[simp] private theorem dual3_zero_a2 {L : Type*} [Zero L] : (0 : Dual3 L).a2 = 0 := rfl
@[simp] private theorem dual3_one_a0 {L : Type*} [Zero L] [One L] : (1 : Dual3 L).a0 = 1 := rfl
@[simp] private theorem dual3_one_a1 {L : Type*} [Zero L] [One L] : (1 : Dual3 L).a1 = 0 := rfl
@[simp] private theorem dual3_one_a2 {L : Type*} [Zero L] [One L] : (1 : Dual3 L).a2 = 0 := rfl
@[simp] private theorem dual3_add_a0 {L : Type*} [Add L] (x y : Dual3 L) : (x + y).a0 = x.a0 + y.a0 := rfl
@[simp] private theorem dual3_add_a1 {L : Type*} [Add L] (x y : Dual3 L) : (x + y).a1 = x.a1 + y.a1 := rfl
@[simp] private theorem dual3_add_a2 {L : Type*} [Add L] (x y : Dual3 L) : (x + y).a2 = x.a2 + y.a2 := rfl
@[simp] private theorem dual3_neg_a0 {L : Type*} [Neg L] (x : Dual3 L) : (-x).a0 = -x.a0 := rfl
@[simp] private theorem dual3_neg_a1 {L : Type*} [Neg L] (x : Dual3 L) : (-x).a1 = -x.a1 := rfl
@[simp] private theorem dual3_neg_a2 {L : Type*} [Neg L] (x : Dual3 L) : (-x).a2 = -x.a2 := rfl
@[simp] private theorem dual3_sub_a0 {L : Type*} [Sub L] (x y : Dual3 L) : (x - y).a0 = x.a0 - y.a0 := rfl
@[simp] private theorem dual3_sub_a1 {L : Type*} [Sub L] (x y : Dual3 L) : (x - y).a1 = x.a1 - y.a1 := rfl
@[simp] private theorem dual3_sub_a2 {L : Type*} [Sub L] (x y : Dual3 L) : (x - y).a2 = x.a2 - y.a2 := rfl
@[simp] private theorem dual3_mul_a0 {L : Type*} [Add L] [Mul L] (x y : Dual3 L) :
    (x * y).a0 = x.a0 * y.a0 := rfl
@[simp] private theorem dual3_mul_a1 {L : Type*} [Add L] [Mul L] (x y : Dual3 L) :
    (x * y).a1 = x.a0 * y.a1 + x.a1 * y.a0 := rfl
@[simp] private theorem dual3_mul_a2 {L : Type*} [Add L] [Mul L] (x y : Dual3 L) :
    (x * y).a2 = x.a0 * y.a2 + x.a2 * y.a0 := rfl

private instance instNatCastDual3 {L : Type*} [NatCast L] [Zero L] : NatCast (Dual3 L) :=
  ⟨fun n ↦ ⟨n, 0, 0⟩⟩
private instance instIntCastDual3 {L : Type*} [IntCast L] [Zero L] : IntCast (Dual3 L) :=
  ⟨fun n ↦ ⟨n, 0, 0⟩⟩

@[simp] private theorem dual3_natCast_a0 {L : Type*} [NatCast L] [Zero L] (n : ℕ) :
    (n : Dual3 L).a0 = (n : L) := rfl
@[simp] private theorem dual3_natCast_a1 {L : Type*} [NatCast L] [Zero L] (n : ℕ) :
    (n : Dual3 L).a1 = 0 := rfl
@[simp] private theorem dual3_natCast_a2 {L : Type*} [NatCast L] [Zero L] (n : ℕ) :
    (n : Dual3 L).a2 = 0 := rfl
@[simp] private theorem dual3_intCast_a0 {L : Type*} [IntCast L] [Zero L] (n : ℤ) :
    (n : Dual3 L).a0 = (n : L) := rfl
@[simp] private theorem dual3_intCast_a1 {L : Type*} [IntCast L] [Zero L] (n : ℤ) :
    (n : Dual3 L).a1 = 0 := rfl
@[simp] private theorem dual3_intCast_a2 {L : Type*} [IntCast L] [Zero L] (n : ℤ) :
    (n : Dual3 L).a2 = 0 := rfl

private instance instCommRingDual3 {L : Type*} [CommRing L] : CommRing (Dual3 L) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  mul_comm a b := by ext <;> simp <;> ring
  npow := npowRec
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

private instance instSMulDual3 {k L : Type*} [CommRing k] [CommRing L] [Algebra k L] :
    SMul k (Dual3 L) :=
  ⟨fun c x ↦ ⟨algebraMap k L c * x.a0, algebraMap k L c * x.a1, algebraMap k L c * x.a2⟩⟩

@[simp] private theorem dual3_smul_a0 {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    (c : k) (x : Dual3 L) : (c • x).a0 = algebraMap k L c * x.a0 := rfl
@[simp] private theorem dual3_smul_a1 {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    (c : k) (x : Dual3 L) : (c • x).a1 = algebraMap k L c * x.a1 := rfl
@[simp] private theorem dual3_smul_a2 {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    (c : k) (x : Dual3 L) : (c • x).a2 = algebraMap k L c * x.a2 := rfl

private instance instAlgebraDual3 {k L : Type*} [CommRing k] [CommRing L] [Algebra k L] :
    Algebra k (Dual3 L) where
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap k L c, 0, 0⟩
      map_one' := by ext <;> simp
      map_mul' := fun a b ↦ by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun a b ↦ by ext <;> simp }
  commutes' c x := mul_comm _ x
  smul_def' c x := by ext <;> simp

@[simp] private theorem dual3_algebraMap_a0 {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    (c : k) : (algebraMap k (Dual3 L) c).a0 = algebraMap k L c := rfl
@[simp] private theorem dual3_algebraMap_a1 {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    (c : k) : (algebraMap k (Dual3 L) c).a1 = 0 := rfl
@[simp] private theorem dual3_algebraMap_a2 {k L : Type*} [CommRing k] [CommRing L] [Algebra k L]
    (c : k) : (algebraMap k (Dual3 L) c).a2 = 0 := rfl

private theorem dual3_nilp_mul {L : Type*} [CommRing L] (u₁ v₁ u₂ v₂ : L) :
    (⟨0, u₁, v₁⟩ : Dual3 L) * ⟨0, u₂, v₂⟩ = 0 := by
  ext <;> simp

private theorem dual3_unit_of_a0_ne_zero {L : Type*} [Field L] (x : Dual3 L) (hx : x.a0 ≠ 0) :
    IsUnit x := by
  refine isUnit_iff_exists_inv.mpr
    ⟨⟨x.a0⁻¹, -x.a1 * x.a0⁻¹ * x.a0⁻¹, -x.a2 * x.a0⁻¹ * x.a0⁻¹⟩, ?_⟩
  ext
  · simp [mul_inv_cancel₀ hx]
  · simp only [dual3_mul_a1, dual3_one_a1]
    have h1 : x.a0 * (-x.a1 * x.a0⁻¹ * x.a0⁻¹) = -(x.a0 * x.a0⁻¹) * (x.a1 * x.a0⁻¹) := by ring
    rw [h1, mul_inv_cancel₀ hx]; ring
  · simp only [dual3_mul_a2, dual3_one_a2]
    have h1 : x.a0 * (-x.a2 * x.a0⁻¹ * x.a0⁻¹) = -(x.a0 * x.a0⁻¹) * (x.a2 * x.a0⁻¹) := by ring
    rw [h1, mul_inv_cancel₀ hx]; ring

private theorem dual3_aeval_poly2 {k L : Type*} [Field k] [CommRing L] [Algebra k L]
    (γ δ : k) (Q : Poly2 k) :
    MvPolynomial.aeval
        ![(⟨0, 0, algebraMap k L γ⟩ : Dual3 L), (⟨0, 0, algebraMap k L δ⟩ : Dual3 L)] Q =
      ⟨algebraMap k L (Q.coeff 0), 0,
        algebraMap k L (Q.coeff (Finsupp.single 0 1) * γ + Q.coeff (Finsupp.single 1 1) * δ)⟩ := by
  let z : Dual3 L := ⟨0, 0, algebraMap k L γ⟩
  let t : Dual3 L := ⟨0, 0, algebraMap k L δ⟩
  have hzz : z * z = 0 := dual3_nilp_mul _ _ _ _
  have htt : t * t = 0 := dual3_nilp_mul _ _ _ _
  have hzt : z * t = 0 := dual3_nilp_mul _ _ _ _
  have hzpow : ∀ n : ℕ, 2 ≤ n → z ^ n = 0 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, pow_two, hzz, zero_mul]
  have htpow : ∀ n : ℕ, 2 ≤ n → t ^ n = 0 := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, pow_two, htt, zero_mul]
  induction Q using MvPolynomial.induction_on' with
  | add u v hu hv =>
    rw [map_add, hu, hv]
    ext
    · change algebraMap k L (u.coeff 0) + algebraMap k L (v.coeff 0) = _
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
    · change (0 : L) + 0 = 0; ring
    · change algebraMap k L _ + algebraMap k L _ = algebraMap k L _
      rw [← map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply]
      congr 1; ring
  | monomial e c =>
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    change algebraMap k (Dual3 L) c * (z ^ e 0 * t ^ e 1) = _
    rcases he0 : e 0 with _ | _ | n0
    · rcases he1 : e 1 with _ | _ | n1
      · have he : e = 0 := by ext i; fin_cases i <;> simp [he0, he1]
        have hne01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
          intro h; have := congrArg (fun f ↦ f 0) h; simp at this
        have hne11 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
          intro h; have := congrArg (fun f ↦ f 1) h; simp at this
        rw [he, pow_zero, pow_zero, mul_one, mul_one]
        simp only [MvPolynomial.coeff_monomial, ↓reduceIte, hne01, hne11, zero_mul, add_zero, map_zero]
        rfl
      · have he : e = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [he0, he1]
        have hne0 : Finsupp.single (1 : Fin 2) 1 ≠ 0 := by
          intro h; have := congrArg (fun f ↦ f 1) h; simp at this
        have hne01 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
          intro h; have := congrArg (fun f ↦ f 1) h; simp at this
        rw [he, pow_zero, pow_one, one_mul]
        simp only [MvPolynomial.coeff_monomial, ↓reduceIte, hne0, hne01, zero_mul, zero_add, map_zero]
        ext <;> simp [t]
      · rw [htpow (n1 + 2) (by omega), mul_zero, mul_zero]
        have hne0 : e ≠ 0 := fun h ↦ by have := congrArg (fun f ↦ f 1) h; simp [he1] at this
        have hne01 : e ≠ Finsupp.single 0 1 := fun h ↦ by
          have := congrArg (fun f ↦ f 1) h; simp [he1] at this
        have hne11 : e ≠ Finsupp.single 1 1 := fun h ↦ by
          have := congrArg (fun f ↦ f 1) h; simp [he1] at this
        simp only [MvPolynomial.coeff_monomial, hne0, hne01, hne11, ↓reduceIte, zero_mul, add_zero,
          map_zero]
        rfl
    · rcases he1 : e 1 with _ | n1
      · have he : e = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [he0, he1]
        have hne0 : Finsupp.single (0 : Fin 2) 1 ≠ 0 := by
          intro h; have := congrArg (fun f ↦ f 0) h; simp at this
        have hne11 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
          intro h; have := congrArg (fun f ↦ f 0) h; simp at this
        rw [he, pow_one, pow_zero, mul_one]
        simp only [MvPolynomial.coeff_monomial, ↓reduceIte, hne0, hne11, zero_mul, add_zero, map_zero]
        ext <;> simp [z]
      · rw [pow_one, pow_succ', show algebraMap k (Dual3 L) c * (z * (t * t ^ n1)) =
          algebraMap k (Dual3 L) c * ((z * t) * t ^ n1) by ring, hzt, zero_mul, mul_zero]
        have hne0 : e ≠ 0 := fun h ↦ by have := congrArg (fun f ↦ f 0) h; simp [he0] at this
        have hne01 : e ≠ Finsupp.single 0 1 := fun h ↦ by
          have := congrArg (fun f ↦ f 1) h; simp [he1] at this
        have hne11 : e ≠ Finsupp.single 1 1 := fun h ↦ by
          have := congrArg (fun f ↦ f 0) h; simp [he0] at this
        simp only [MvPolynomial.coeff_monomial, hne0, hne01, hne11, ↓reduceIte, zero_mul, add_zero,
          map_zero]
        rfl
    · rw [hzpow (n0 + 2) (by omega), zero_mul, mul_zero]
      have hne0 : e ≠ 0 := fun h ↦ by have := congrArg (fun f ↦ f 0) h; simp [he0] at this
      have hne01 : e ≠ Finsupp.single 0 1 := fun h ↦ by
        have := congrArg (fun f ↦ f 0) h; simp [he0] at this
      have hne11 : e ≠ Finsupp.single 1 1 := fun h ↦ by
        have := congrArg (fun f ↦ f 0) h; simp [he0] at this
      simp only [MvPolynomial.coeff_monomial, hne0, hne01, hne11, ↓reduceIte, zero_mul, add_zero,
        map_zero]
      rfl

private theorem not_isPrincipalIdealRing_of_surjective_dual3 {A L : Type*}
    [CommRing A] [IsPrincipalIdealRing A] [Field L]
    (π : A →+* Dual3 L) (hsurj : Function.Surjective π) : False := by
  let proj0 : Dual3 L →+* L :=
    { toFun := fun x ↦ x.a0
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let I : Ideal A := RingHom.ker (proj0.comp π)
  have hI_princ : I.IsPrincipal := IsPrincipalIdealRing.principal I
  set g : A := Submodule.IsPrincipal.generator I
  have hg_mem : g ∈ I := Submodule.IsPrincipal.generator_mem I
  have hg0 : (π g).a0 = 0 := hg_mem
  obtain ⟨a₁, ha₁⟩ := hsurj ⟨0, 1, 0⟩
  obtain ⟨a₂, ha₂⟩ := hsurj ⟨0, 0, 1⟩
  have ha₁_mem : a₁ ∈ I := by change (π a₁).a0 = 0; rw [ha₁]
  have ha₂_mem : a₂ ∈ I := by change (π a₂).a0 = 0; rw [ha₂]
  rw [← Submodule.IsPrincipal.span_singleton_generator I] at ha₁_mem ha₂_mem
  obtain ⟨r₁, hr₁⟩ := Submodule.mem_span_singleton.mp ha₁_mem
  obtain ⟨r₂, hr₂⟩ := Submodule.mem_span_singleton.mp ha₂_mem
  have h1 := congrArg π hr₁
  have h2 := congrArg π hr₂
  rw [smul_eq_mul, map_mul, ha₁] at h1
  rw [smul_eq_mul, map_mul, ha₂] at h2
  have h1_a1 := congrArg Dual3.a1 h1
  have h1_a2 := congrArg Dual3.a2 h1
  have h2_a2 := congrArg Dual3.a2 h2
  change (π r₁).a0 * (π g).a1 + (π r₁).a1 * (π g).a0 = 1 at h1_a1
  change (π r₁).a0 * (π g).a2 + (π r₁).a2 * (π g).a0 = 0 at h1_a2
  change (π r₂).a0 * (π g).a2 + (π r₂).a2 * (π g).a0 = 1 at h2_a2
  rw [hg0, mul_zero, add_zero] at h1_a1 h1_a2 h2_a2
  have hr1_ne : (π r₁).a0 ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← h1_a1, h0, zero_mul])
  have hg2_zero : (π g).a2 = 0 := (mul_eq_zero.mp h1_a2).resolve_left hr1_ne
  rw [hg2_zero, mul_zero] at h2_a2
  exact zero_ne_one h2_a2

/-! #### Part 7b: Prime ideal `(cf)` in `C`, `f`-adic valuation, and `f`-adic initial form -/

private theorem cf_dvd_iff {k : Type*} [Field k] {G0 f : Poly2 k}
    (hf : Prime f) (hndvd : ¬ f ∣ G0) (c : AsanumaSubalg k G0) :
    (⟨LaurentPolynomial.C f, mem_asanuma_C k G0 f⟩ : AsanumaSubalg k G0) ∣ c ↔
      ∀ n : ℤ, f ∣ c.1.coeff n := by
  classical
  let C := AsanumaSubalg k G0
  let cf : C := ⟨LaurentPolynomial.C f, mem_asanuma_C k G0 f⟩
  constructor
  · rintro ⟨d, rfl⟩ n
    refine ⟨d.1.coeff n, ?_⟩
    change (LaurentPolynomial.C f * d.1).coeff n = f * d.1.coeff n
    exact coeff_C_mul_ambL f d.1 n
  · intro hdvd
    let q_of (n : ℤ) : Poly2 k := Classical.choose (hdvd n)
    have hq_spec : ∀ n : ℤ, c.1.coeff n = f * q_of n := fun n ↦ Classical.choose_spec (hdvd n)
    have hq_zero : ∀ n : ℤ, n ∉ c.1.coeff.support → q_of n = 0 := fun n hn ↦ by
      have h0 := hq_spec n
      rw [Finsupp.notMem_support_iff.mp hn] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left hf.ne_zero
    let d_raw : AmbL k := AddMonoidAlgebra.ofCoeff
      (Finsupp.onFinset c.1.coeff.support q_of
        (fun n hn ↦ by by_contra hnot; exact hn (hq_zero n hnot)))
    have hd_mem : d_raw ∈ C := by
      rw [mem_asanuma_iff]; intro n
      change G0 ^ negHalfCeil n ∣ q_of n
      obtain ⟨r, hr⟩ := (mem_asanuma_iff k G0 c.1).mp c.2 n
      rw [hq_spec n] at hr
      have hfdvd : f ∣ G0 ^ negHalfCeil n * r := ⟨q_of n, hr.symm⟩
      rcases hf.dvd_or_dvd hfdvd with hfG | hfr
      · exact absurd (hf.dvd_of_dvd_pow hfG) hndvd
      · obtain ⟨r', rfl⟩ := hfr
        refine ⟨r', ?_⟩
        apply mul_left_cancel₀ hf.ne_zero
        rw [hr]; ring
    refine ⟨⟨d_raw, hd_mem⟩, ?_⟩
    apply Subtype.ext; apply LaurentPolynomial.ext; intro n
    change c.1.coeff n = (LaurentPolynomial.C f * d_raw).coeff n
    rw [coeff_C_mul_ambL]
    exact hq_spec n

private theorem cf_prime {k : Type*} [Field k] {G0 f : Poly2 k}
    (hf : Prime f) (hndvd : ¬ f ∣ G0) :
    Prime (⟨LaurentPolynomial.C f, mem_asanuma_C k G0 f⟩ : AsanumaSubalg k G0) := by
  classical
  let C := AsanumaSubalg k G0
  let cf : C := ⟨LaurentPolynomial.C f, mem_asanuma_C k G0 f⟩
  have hcf_ne : cf ≠ 0 := by
    intro h0
    have h := congrArg (fun u : C ↦ u.1.coeff 0) h0
    change (LaurentPolynomial.C f).coeff 0 = 0 at h
    rw [LaurentPolynomial.C_apply] at h
    exact hf.ne_zero (by simpa using h)
  have hcf_not_unit : ¬ IsUnit cf := by
    rintro ⟨u, hu⟩
    have hmul : cf * (u⁻¹ : Cˣ).1 = 1 := by rw [← hu]; exact u.mul_inv
    have h0 := congrArg (fun w : C ↦ w.1.coeff 0) hmul
    change (LaurentPolynomial.C f * (u⁻¹ : Cˣ).1.1).coeff 0 = (LaurentPolynomial.C (1 : Poly2 k)).coeff 0 at h0
    rw [coeff_C_mul_ambL, LaurentPolynomial.C_apply] at h0
    simp only [↓reduceIte] at h0
    exact hf.not_isUnit (isUnit_iff_exists_inv.mpr ⟨_, h0⟩)
  refine ⟨hcf_ne, hcf_not_unit, fun a b hab ↦ ?_⟩
  by_contra hnor
  push Not at hnor
  obtain ⟨hna, hnb⟩ := hnor
  rw [cf_dvd_iff hf hndvd] at hna hnb
  push Not at hna hnb
  obtain ⟨na, hna'⟩ := hna
  obtain ⟨nb, hnb'⟩ := hnb
  have hSa_ne : (a.1.coeff.support.filter fun n ↦ ¬ f ∣ a.1.coeff n).Nonempty :=
    ⟨na, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr fun h0 ↦ hna' (h0 ▸ dvd_zero f), hna'⟩⟩
  have hSb_ne : (b.1.coeff.support.filter fun n ↦ ¬ f ∣ b.1.coeff n).Nonempty :=
    ⟨nb, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr fun h0 ↦ hnb' (h0 ▸ dvd_zero f), hnb'⟩⟩
  set n₁ := (a.1.coeff.support.filter fun n ↦ ¬ f ∣ a.1.coeff n).min' hSa_ne
  set n₂ := (b.1.coeff.support.filter fun n ↦ ¬ f ∣ b.1.coeff n).min' hSb_ne
  have hn₁_nd : ¬ f ∣ a.1.coeff n₁ := (Finset.mem_filter.mp (Finset.min'_mem _ hSa_ne)).2
  have hn₂_nd : ¬ f ∣ b.1.coeff n₂ := (Finset.mem_filter.mp (Finset.min'_mem _ hSb_ne)).2
  have hn₁_lt : ∀ m : ℤ, m < n₁ → f ∣ a.1.coeff m := fun m hm ↦ by
    by_contra hnd
    have hmem : m ∈ a.1.coeff.support.filter fun n ↦ ¬ f ∣ a.1.coeff n :=
      Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr fun h0 ↦ hnd (h0 ▸ dvd_zero f), hnd⟩
    have := Finset.min'_le _ m hmem; omega
  have hn₂_lt : ∀ m : ℤ, m < n₂ → f ∣ b.1.coeff m := fun m hm ↦ by
    by_contra hnd
    have hmem : m ∈ b.1.coeff.support.filter fun n ↦ ¬ f ∣ b.1.coeff n :=
      Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr fun h0 ↦ hnd (h0 ▸ dvd_zero f), hnd⟩
    have := Finset.min'_le _ m hmem; omega
  have hab_n : f ∣ (a * b).1.coeff (n₁ + n₂) := (cf_dvd_iff hf hndvd (a * b)).mp hab (n₁ + n₂)
  change f ∣ (a.1 * b.1).coeff (n₁ + n₂) at hab_n
  rw [coeff_mul_ambL] at hab_n
  have hn₁_sup : n₁ ∈ a.1.coeff.support := (Finset.mem_filter.mp (Finset.min'_mem _ hSa_ne)).1
  have hn₂_sup : n₂ ∈ b.1.coeff.support := (Finset.mem_filter.mp (Finset.min'_mem _ hSb_ne)).1
  have hsplit : (∑ m₁ ∈ a.1.coeff.support, ∑ m₂ ∈ b.1.coeff.support,
      if m₁ + m₂ = n₁ + n₂ then a.1.coeff m₁ * b.1.coeff m₂ else 0) =
      a.1.coeff n₁ * b.1.coeff n₂ +
        ((∑ m₂ ∈ b.1.coeff.support.erase n₂,
            if n₁ + m₂ = n₁ + n₂ then a.1.coeff n₁ * b.1.coeff m₂ else 0) +
         ∑ m₁ ∈ a.1.coeff.support.erase n₁, ∑ m₂ ∈ b.1.coeff.support,
            if m₁ + m₂ = n₁ + n₂ then a.1.coeff m₁ * b.1.coeff m₂ else 0) := by
    rw [← Finset.add_sum_erase _ _ hn₁_sup, ← Finset.add_sum_erase _ _ hn₂_sup]
    simp only [↓reduceIte, add_assoc]
  rw [hsplit] at hab_n
  have hrest_dvd : f ∣
      ((∑ m₂ ∈ b.1.coeff.support.erase n₂,
          if n₁ + m₂ = n₁ + n₂ then a.1.coeff n₁ * b.1.coeff m₂ else 0) +
       ∑ m₁ ∈ a.1.coeff.support.erase n₁, ∑ m₂ ∈ b.1.coeff.support,
          if m₁ + m₂ = n₁ + n₂ then a.1.coeff m₁ * b.1.coeff m₂ else 0) := by
    refine dvd_add (Finset.dvd_sum fun m₂ hm₂ ↦ ?_)
      (Finset.dvd_sum fun m₁ hm₁ ↦ Finset.dvd_sum fun m₂ _ ↦ ?_)
    · have hne : n₁ + m₂ ≠ n₁ + n₂ := fun h ↦ (Finset.mem_erase.mp hm₂).1 (by omega)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]; exact dvd_zero f
    · split_ifs with hadd
      · have hne : m₁ ≠ n₁ := (Finset.mem_erase.mp hm₁).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact dvd_mul_of_dvd_left (hn₁_lt m₁ hlt) _
        · exact dvd_mul_of_dvd_right (hn₂_lt m₂ (by omega)) _
      · exact dvd_zero f
  have hprod_dvd : f ∣ a.1.coeff n₁ * b.1.coeff n₂ := (dvd_add_left hrest_dvd).mp hab_n
  rcases hf.dvd_or_dvd hprod_dvd with h1 | h2
  · exact hn₁_nd h1
  · exact hn₂_nd h2

private theorem exists_vf_bound {k : Type*} [Field k] {p : ℕ} [hp : Fact p.Prime]
    {G0 f : Poly2 k} (hf : Prime f) (c : AsanumaSubalg k G0) (hc : c ≠ 0) :
    ∃ M : ℕ, ∀ m : ℕ,
      (⟨LaurentPolynomial.C f, mem_asanuma_C k G0 f⟩ : AsanumaSubalg k G0) ^ m ∣ c → m ≤ M := by
  classical
  -- Use `monoWt p` maximal weight on `Poly2 k`: `maxWt (u * v) = maxWt u + maxWt v` and `maxWt f ≥ 1`.
  have hmaxWt_mul : ∀ (u v : Poly2 k) (hu : u ≠ 0) (hv : v ≠ 0),
      ((u * v).support.image (monoWt p)).max' ((MvPolynomial.support_nonempty.mpr (mul_ne_zero hu hv)).image _) =
        (u.support.image (monoWt p)).max' ((MvPolynomial.support_nonempty.mpr hu).image _) +
        (v.support.image (monoWt p)).max' ((MvPolynomial.support_nonempty.mpr hv).image _) := by
    intro u v hu hv
    set wu := (u.support.image (monoWt p)).max' ((MvPolynomial.support_nonempty.mpr hu).image _)
    set wv := (v.support.image (monoWt p)).max' ((MvPolynomial.support_nonempty.mpr hv).image _)
    have hbu : HasPolyWtBound p u wu := fun e he ↦ by
      exact_mod_cast Finset.le_max' _ _ (Finset.mem_image_of_mem _ he)
    have hbv : HasPolyWtBound p v wv := fun e he ↦ by
      exact_mod_cast Finset.le_max' _ _ (Finset.mem_image_of_mem _ he)
    have htop_u : polyHomog p wu u ≠ 0 := by
      obtain ⟨e, he, hwe⟩ := Finset.mem_image.mp (Finset.max'_mem _ ((MvPolynomial.support_nonempty.mpr hu).image (monoWt p)))
      intro h0; have h := congrArg (fun Q : Poly2 k ↦ Q.coeff e) h0
      rw [polyHomog_coeff, ite_eq_left_iff.mpr fun h' ↦ absurd hwe h'] at h
      exact Finsupp.mem_support_iff.mp he (by simpa using h)
    have htop_v : polyHomog p wv v ≠ 0 := by
      obtain ⟨e, he, hwe⟩ := Finset.mem_image.mp (Finset.max'_mem _ ((MvPolynomial.support_nonempty.mpr hv).image (monoWt p)))
      intro h0; have h := congrArg (fun Q : Poly2 k ↦ Q.coeff e) h0
      rw [polyHomog_coeff, ite_eq_left_iff.mpr fun h' ↦ absurd hwe h'] at h
      exact Finsupp.mem_support_iff.mp he (by simpa using h)
    have htop_uv : polyHomog p (wu + wv) (u * v) ≠ 0 := by
      rw [polyHomog_mul_of_bound hbu hbv]; exact mul_ne_zero htop_u htop_v
    have hle : ((u * v).support.image (monoWt p)).max'
        ((MvPolynomial.support_nonempty.mpr (mul_ne_zero hu hv)).image _) ≤ wu + wv := by
      refine Finset.max'_le _ _ _ fun w hw ↦ ?_
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
      have hbd := hasPolyWtBound_mul hbu hbv e he
      exact_mod_cast hbd
    have hge : wu + wv ≤ ((u * v).support.image (monoWt p)).max'
        ((MvPolynomial.support_nonempty.mpr (mul_ne_zero hu hv)).image _) := by
      obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr htop_uv
      have hce := Finsupp.mem_support_iff.mp he
      rw [polyHomog_coeff] at hce
      have hw : monoWt p e = wu + wv := by
        by_contra h; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at hce; exact hce rfl
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd hw h'] at hce
      rw [← hw]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hce))
    omega
  have hwf_pos : 1 ≤ (f.support.image (monoWt p)).max' ((MvPolynomial.support_nonempty.mpr hf.ne_zero).image _) := by
    by_contra hlt
    have h0 : (f.support.image (monoWt p)).max' ((MvPolynomial.support_nonempty.mpr hf.ne_zero).image _) = 0 := by omega
    have hfeq : f = MvPolynomial.C (f.coeff 0) := by
      ext e; rw [MvPolynomial.coeff_C]
      by_cases he0 : e = 0
      · subst he0; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm he0]
        by_contra hne
        have hle := Finset.le_max' _ _ (Finset.mem_image_of_mem (monoWt p) (MvPolynomial.mem_support_iff.mpr hne))
        rw [h0] at hle
        have hwe : monoWt p e = 0 := by omega
        have hp_pos : 0 < p := hp.out.pos
        simp only [monoWt] at hwe
        apply he0; ext i; fin_cases i <;> simp <;> nlinarith
    have hc0 : f.coeff 0 ≠ 0 := fun h ↦ hf.ne_zero (by rw [hfeq, h, map_zero])
    exact hf.not_isUnit (by rw [hfeq]; exact (IsUnit.mk0 (f.coeff 0) hc0).map MvPolynomial.C)
  have hcn : ∃ n : ℤ, c.1.coeff n ≠ 0 := by
    by_contra hall; push Not at hall
    exact hc (Subtype.ext (LaurentPolynomial.ext hall))
  obtain ⟨n₀, hn₀⟩ := hcn
  refine ⟨((c.1.coeff n₀).support.image (monoWt p)).max' ((MvPolynomial.support_nonempty.mpr hn₀).image _),
    fun m ⟨d, hd⟩ ↦ ?_⟩
  have hpow : ∀ r : ℕ, (⟨LaurentPolynomial.C f, mem_asanuma_C k G0 f⟩ ^ r : AsanumaSubalg k G0).1 =
      LaurentPolynomial.C (f ^ r) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, Subalgebra.coe_mul, ih, pow_succ, map_mul]
  have hmul_n : c.1.coeff n₀ = f ^ m * d.1.coeff n₀ := by
    have h1 := congrArg (fun u : AsanumaSubalg k G0 ↦ u.1.coeff n₀) hd
    change c.1.coeff n₀ = ((⟨LaurentPolynomial.C f, mem_asanuma_C k G0 f⟩ ^ m : AsanumaSubalg k G0).1 * d.1).coeff n₀ at h1
    rw [hpow m, coeff_C_mul_ambL] at h1
    exact h1
  have hdn_ne : d.1.coeff n₀ ≠ 0 := fun h0 ↦ hn₀ (by rw [hmul_n, h0, mul_zero])
  have hwf_pow : ∀ r : ℕ,
      ((f ^ r).support.image (monoWt p)).max' ((MvPolynomial.support_nonempty.mpr (pow_ne_zero r hf.ne_zero)).image _) =
        r * (f.support.image (monoWt p)).max' ((MvPolynomial.support_nonempty.mpr hf.ne_zero).image _) := by
    intro r
    induction r with
    | zero =>
      have h1 : (1 : Poly2 k).support = {0} := by
        ext e; rw [Finset.mem_singleton, MvPolynomial.mem_support_iff]
        change (MvPolynomial.C (1 : k)).coeff e ≠ 0 ↔ e = 0
        rw [MvPolynomial.coeff_C]
        by_cases h : (0 : Fin 2 →₀ ℕ) = e
        · subst h; simp
        · simp [h, Ne.symm h]
      simp [h1, monoWt]
    | succ r ih =>
      have hmul_r := hmaxWt_mul (f ^ r) f (pow_ne_zero r hf.ne_zero) hf.ne_zero
      rw [ih] at hmul_r
      have hsucc : ((f ^ (r + 1)).support.image (monoWt p)).max'
          ((MvPolynomial.support_nonempty.mpr (pow_ne_zero (r + 1) hf.ne_zero)).image _) =
          ((f ^ r * f).support.image (monoWt p)).max'
          ((MvPolynomial.support_nonempty.mpr (mul_ne_zero (pow_ne_zero r hf.ne_zero) hf.ne_zero)).image _) := by
        simp only [pow_succ]
      rw [hsucc, hmul_r]; ring
  have hwt_eq : ((c.1.coeff n₀).support.image (monoWt p)).max' ((MvPolynomial.support_nonempty.mpr hn₀).image _) =
      ((f ^ m).support.image (monoWt p)).max' ((MvPolynomial.support_nonempty.mpr (pow_ne_zero m hf.ne_zero)).image _) +
      ((d.1.coeff n₀).support.image (monoWt p)).max' ((MvPolynomial.support_nonempty.mpr hdn_ne).image _) := by
    have := hmaxWt_mul (f ^ m) (d.1.coeff n₀) (pow_ne_zero m hf.ne_zero) hdn_ne
    simpa [← hmul_n] using this
  rw [hwf_pow m] at hwt_eq
  nlinarith

/-- **`f`-adic initial exponential map on `D = R ⧸ (cf)`**: given a nontrivial exponential map `φ`
on a 4-generated `k`-algebra domain `R` fixing both `ry` and a prime element `cf` with bounded
`cf`-adic valuation, there exists a nontrivial exponential map `ψ` on the integral domain
`D = R ⧸ (cf)` fixing `qD ry`. -/
private theorem f_adic_initial_expMap {k R : Type*} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] {rx ry rz rt cf : R}
    (hgen : Algebra.adjoin k ({rx, ry, rz, rt} : Set R) = ⊤)
    (hcf_prime : Prime cf)
    (hvf_bnd : ∀ c : R, c ≠ 0 → ∃ M : ℕ, ∀ m : ℕ, cf ^ m ∣ c → m ≤ M)
    {φ : R →ₐ[k] R[X]} (hφ : IsExpMap k R φ) (hnt : IsNontrivialExpMap φ)
    (hry : ry ∈ expInvariants φ) (hcf : cf ∈ expInvariants φ) :
    let D := R ⧸ Ideal.span ({cf} : Set R)
    let qD : R →ₐ[k] D := Ideal.Quotient.mkₐ k (Ideal.span ({cf} : Set R))
    IsDomain D ∧
    ∃ ψ : D →ₐ[k] D[X], IsExpMap k D ψ ∧ IsNontrivialExpMap ψ ∧ qD ry ∈ expInvariants ψ := by
  classical
  have hI_prime : (Ideal.span ({cf} : Set R)).IsPrime :=
    (Ideal.span_singleton_prime hcf_prime.ne_zero).mpr hcf_prime
  let D := R ⧸ Ideal.span ({cf} : Set R)
  have hD_dom : IsDomain D := Ideal.Quotient.isDomain (Ideal.span ({cf} : Set R))
  let qD : R →ₐ[k] D := Ideal.Quotient.mkₐ k (Ideal.span ({cf} : Set R))
  have hqD_zero_iff : ∀ c : R, qD c = 0 ↔ cf ∣ c := fun c ↦ by
    change Ideal.Quotient.mk (Ideal.span ({cf} : Set R)) c = 0 ↔ cf ∣ c
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  -- `cf`-adic valuation `vf : R → ℕ`
  let vf (c : R) : ℕ :=
    if hc : c ≠ 0 then
      Nat.findGreatest (fun m ↦ cf ^ m ∣ c) (Classical.choose (hvf_bnd c hc))
    else 0
  have hvf_dvd : ∀ (c : R), c ≠ 0 → cf ^ vf c ∣ c := fun c hc ↦ by
    dsimp only [vf]
    split_ifs
    exact Nat.findGreatest_spec (P := fun m ↦ cf ^ m ∣ c) (Nat.zero_le _) (by rw [pow_zero]; exact one_dvd c)
  have hvf_le : ∀ (c : R) (hc : c ≠ 0) (m : ℕ), cf ^ m ∣ c → m ≤ vf c := fun c hc m hm ↦ by
    dsimp only [vf]
    split_ifs
    exact Nat.le_findGreatest (Classical.choose_spec (hvf_bnd c hc) m hm) hm
  have hvf_not_succ : ∀ (c : R), c ≠ 0 → ¬ cf ^ (vf c + 1) ∣ c := fun c hc h ↦ by
    have := hvf_le c hc (vf c + 1) h; omega
  have hvf_mul : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → vf (a * b) = vf a + vf b := by
    intro a b ha hb
    set va := vf a
    set vb := vf b
    have hge : va + vb ≤ vf (a * b) := by
      apply hvf_le (a * b) (mul_ne_zero ha hb)
      obtain ⟨a', ha'⟩ := hvf_dvd a ha
      obtain ⟨b', hb'⟩ := hvf_dvd b hb
      refine ⟨a' * b', ?_⟩
      change a * b = cf ^ (va + vb) * (a' * b')
      rw [ha', hb', pow_add]; ring
    have hle : vf (a * b) ≤ va + vb := by
      by_contra hgt
      have hlt : va + vb + 1 ≤ vf (a * b) := Nat.succ_le_of_lt (Nat.lt_of_not_le hgt)
      have h1 : cf ^ (va + vb + 1) ∣ a * b :=
        (pow_dvd_pow cf hlt).trans (hvf_dvd (a * b) (mul_ne_zero ha hb))
      obtain ⟨a', ha'⟩ := hvf_dvd a ha
      obtain ⟨b', hb'⟩ := hvf_dvd b hb
      obtain ⟨u, hu⟩ := h1
      have hna : ¬ cf ∣ a' := fun ⟨r, hr⟩ ↦ hvf_not_succ a ha ⟨r, by
        change a = cf ^ (va + 1) * r; rw [ha', hr, pow_succ]; ring⟩
      have hnb : ¬ cf ∣ b' := fun ⟨r, hr⟩ ↦ hvf_not_succ b hb ⟨r, by
        change b = cf ^ (vb + 1) * r; rw [hb', hr, pow_succ]; ring⟩
      have heq : cf ^ (va + vb) * (a' * b') = cf ^ (va + vb) * (cf * u) := by
        calc cf ^ (va + vb) * (a' * b') = a * b := by rw [ha', hb', pow_add]; ring
          _ = cf ^ (va + vb + 1) * u := hu
          _ = cf ^ (va + vb) * (cf * u) := by rw [pow_succ]; ring
      have hdvd : cf ∣ a' * b' := ⟨u, mul_left_cancel₀ (pow_ne_zero _ hcf_prime.ne_zero) heq⟩
      rcases hcf_prime.dvd_or_dvd hdvd with h | h
      · exact hna h
      · exact hnb h
    omega
  -- `HasVfBound c L`: `c = 0 ∨ L ≤ vf c`
  let HasVfBound (c : R) (L : ℚ) : Prop := c = 0 ∨ L ≤ (vf c : ℚ)
  have hvb_zero : ∀ L : ℚ, HasVfBound 0 L := fun _ ↦ Or.inl rfl
  have hvb_nonneg : ∀ c : R, HasVfBound c 0 := fun c ↦ Or.inr (by positivity)
  have hvb_add : ∀ {a b : R} {L : ℚ}, HasVfBound a L → HasVfBound b L → HasVfBound (a + b) L := by
    intro a b L ha hb
    by_cases hab : a + b = 0
    · exact Or.inl hab
    · rcases ha with rfl | ha
      · simpa using hb
      · rcases hb with rfl | hb
        · simpa using Or.inr ha
        · by_cases ha0 : a = 0
          · subst ha0; simpa using Or.inr hb
          · by_cases hb0 : b = 0
            · subst hb0; simpa using Or.inr ha
            · right
              set m := min (vf a) (vf b)
              have hm_dvd : cf ^ m ∣ a + b := by
                have hd1 : cf ^ m ∣ a := (pow_dvd_pow cf (min_le_left _ _)).trans (hvf_dvd a ha0)
                have hd2 : cf ^ m ∣ b := (pow_dvd_pow cf (min_le_right _ _)).trans (hvf_dvd b hb0)
                exact dvd_add hd1 hd2
              have hle : (m : ℚ) ≤ (vf (a + b) : ℚ) := by exact_mod_cast hvf_le (a + b) hab m hm_dvd
              have hLm : L ≤ (m : ℚ) := by
                simp only [m, Nat.cast_min, le_min_iff]; exact ⟨ha, hb⟩
              linarith
  have hvb_mul : ∀ {a b : R} {L₁ L₂ : ℚ}, HasVfBound a L₁ → HasVfBound b L₂ →
      HasVfBound (a * b) (L₁ + L₂) := by
    intro a b L₁ L₂ ha hb
    rcases ha with rfl | ha
    · left; rw [zero_mul]
    · rcases hb with rfl | hb
      · left; rw [mul_zero]
      · by_cases ha0 : a = 0
        · left; rw [ha0, zero_mul]
        · by_cases hb0 : b = 0
          · left; rw [hb0, mul_zero]
          · right; rw [hvf_mul ha0 hb0, Nat.cast_add]; linarith
  have hvb_sum : ∀ (S : Finset (ℕ × ℕ)) (F : ℕ × ℕ → R) (L : ℚ),
      (∀ x ∈ S, HasVfBound (F x) L) → HasVfBound (∑ x ∈ S, F x) L := by
    intro S F L hF
    induction S using Finset.induction with
    | empty => simpa using hvb_zero L
    | @insert x t hx ih =>
      rw [Finset.sum_insert hx]
      exact hvb_add (hF x (Finset.mem_insert_self x t))
        (ih fun y hy ↦ hF y (Finset.mem_insert_of_mem hy))
  have hvb_dvd : ∀ {c : R} {m : ℕ}, HasVfBound c (m : ℚ) → cf ^ m ∣ c := by
    intro c m hc
    rcases hc with rfl | hc
    · exact dvd_zero _
    · by_cases hc0 : c = 0
      · rw [hc0]; exact dvd_zero _
      · have hm : m ≤ vf c := by exact_mod_cast hc
        exact (pow_dvd_pow cf hm).trans (hvf_dvd c hc0)
  -- Minimum `cf`-adic slope `μ` over generators `rx, ry, rz, rt`
  let slopesOf (g : R) : Finset ℚ :=
    ((φ g).support.filter fun j ↦ 0 < j).image fun j ↦ (vf ((φ g).coeff j) : ℚ) / (j : ℚ)
  let S_sl : Finset ℚ := slopesOf rx ∪ slopesOf ry ∪ slopesOf rz ∪ slopesOf rt
  have hS_ne : S_sl.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have htriv_of : ∀ g : R, slopesOf g ⊆ S_sl → φ g = Polynomial.C g := by
      intro g hsub
      apply Polynomial.ext; intro j
      cases j with
      | zero => rw [hφ.coeff_zero, Polynomial.coeff_C_zero]
      | succ j =>
        rw [Polynomial.coeff_C_succ]
        by_contra hne
        have hmem : (vf ((φ g).coeff (j + 1)) : ℚ) / ((j + 1 : ℕ) : ℚ) ∈ S_sl :=
          hsub (Finset.mem_image.mpr ⟨j + 1, Finset.mem_filter.mpr
            ⟨Polynomial.mem_support_iff.mpr hne, Nat.succ_pos j⟩, rfl⟩)
        rw [hempty] at hmem; simp at hmem
    have htriv_all : ∀ a : R, φ a = Polynomial.C a := fun a ↦ by
      have ha : a ∈ Algebra.adjoin k ({rx, ry, rz, rt} : Set R) := hgen.symm ▸ Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem u hu =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with h | h | h | h
        · rw [h]; exact htriv_of rx (by intro x hx; simp [S_sl, hx])
        · rw [h]; exact htriv_of ry (by intro x hx; simp [S_sl, hx])
        · rw [h]; exact htriv_of rz (by intro x hx; simp [S_sl, hx])
        · rw [h]; exact htriv_of rt (by intro x hx; simp [S_sl, hx])
      | algebraMap c => exact φ.commutes c
      | add u v _ _ ihu ihv => rw [map_add, ihu, ihv, map_add]
      | mul u v _ _ ihu ihv => rw [map_mul, ihu, ihv, map_mul]
    obtain ⟨a, ha⟩ := hnt
    exact ha (htriv_all a)
  set μ : ℚ := S_sl.min' hS_ne
  have hμ_mem : μ ∈ S_sl := Finset.min'_mem S_sl hS_ne
  have hμ0 : 0 ≤ μ := by
    have hmem := hμ_mem
    simp only [S_sl, slopesOf, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hmem
    rcases hmem with (((⟨j', _, hj'⟩ | ⟨j', _, hj'⟩) | ⟨j', _, hj'⟩) | ⟨j', _, hj'⟩) <;>
      (rw [← hj']; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hgen_bnd : ∀ g : R, slopesOf g ⊆ S_sl → ∀ j : ℕ, HasVfBound ((φ g).coeff j) (μ * (j : ℚ)) := by
    intro g hsub j
    cases j with
    | zero => simpa using hvb_nonneg ((φ g).coeff 0)
    | succ j =>
      by_cases h0 : (φ g).coeff (j + 1) = 0
      · exact Or.inl h0
      · right
        have hmem : (vf ((φ g).coeff (j + 1)) : ℚ) / ((j + 1 : ℕ) : ℚ) ∈ S_sl :=
          hsub (Finset.mem_image.mpr ⟨j + 1, Finset.mem_filter.mpr
            ⟨Polynomial.mem_support_iff.mpr h0, Nat.succ_pos j⟩, rfl⟩)
        have hle : μ ≤ (vf ((φ g).coeff (j + 1)) : ℚ) / ((j + 1 : ℕ) : ℚ) :=
          Finset.min'_le S_sl _ hmem
        have hjpos : (0 : ℚ) < ((j + 1 : ℕ) : ℚ) := by positivity
        exact (le_div_iff₀ hjpos).mp hle
  -- Extend `HasVfBound ((φ c).coeff j) (μ * j)` to ALL `c : R` by `Algebra.adjoin_induction`
  have hall_bnd : ∀ (c : R) (j : ℕ), HasVfBound ((φ c).coeff j) (μ * (j : ℚ)) := by
    intro c
    have hc : c ∈ Algebra.adjoin k ({rx, ry, rz, rt} : Set R) := hgen.symm ▸ Algebra.mem_top
    induction hc using Algebra.adjoin_induction with
    | mem u hu =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with h | h | h | h
      · rw [h]; exact hgen_bnd rx (by intro q hq; simp [S_sl, hq])
      · rw [h]; exact hgen_bnd ry (by intro q hq; simp [S_sl, hq])
      · rw [h]; exact hgen_bnd rz (by intro q hq; simp [S_sl, hq])
      · rw [h]; exact hgen_bnd rt (by intro q hq; simp [S_sl, hq])
    | algebraMap a =>
      intro j
      rw [φ.commutes a, Polynomial.algebraMap_apply]
      cases j with
      | zero => simpa using hvb_nonneg _
      | succ j => rw [Polynomial.coeff_C_succ]; exact hvb_zero _
    | add u v _ _ ihu ihv =>
      intro j
      rw [map_add, Polynomial.coeff_add]
      exact hvb_add (ihu j) (ihv j)
    | mul u v _ _ ihu ihv =>
      intro j
      rw [map_mul, Polynomial.coeff_mul]
      refine hvb_sum (Finset.antidiagonal j) _ _ fun q hq ↦ ?_
      have hqadd : q.1 + q.2 = j := Finset.mem_antidiagonal.mp hq
      have hprod := hvb_mul (ihu q.1) (ihv q.2)
      have hqeq : μ * (q.1 : ℚ) + μ * (q.2 : ℚ) = μ * (j : ℚ) := by
        rw [← hqadd, Nat.cast_add]; ring
      rwa [hqeq] at hprod
  -- Define `ψ_raw : R → ℕ → D`
  let ψ_raw (c : R) (j : ℕ) : D :=
    if hm : ∃ m : ℕ, (m : ℚ) = μ * (j : ℚ) then
      let m := Classical.choose hm
      have hdvd : cf ^ m ∣ (φ c).coeff j :=
        hvb_dvd (by rw [Classical.choose_spec hm]; exact hall_bnd c j)
      qD (Classical.choose hdvd)
    else 0
  have hψ_raw_eq : ∀ (c : R) (j m : ℕ) (u : R),
      (m : ℚ) = μ * (j : ℚ) → (φ c).coeff j = cf ^ m * u → ψ_raw c j = qD u := by
    intro c j m u hm hu
    dsimp only [ψ_raw]
    split_ifs with hex
    · have hm_eq : Classical.choose hex = m := by
        exact_mod_cast (Classical.choose_spec hex).trans hm.symm
      have hspec : (φ c).coeff j = cf ^ m * Classical.choose (hvb_dvd (by
          rw [Classical.choose_spec hex]; exact hall_bnd c j)) := by
        have h1 := Classical.choose_spec (hvb_dvd (by
          rw [Classical.choose_spec hex]; exact hall_bnd c j))
        simpa [hm_eq] using h1
      have hu_eq : Classical.choose (hvb_dvd (by
          rw [Classical.choose_spec hex]; exact hall_bnd c j)) = u :=
        mul_left_cancel₀ (pow_ne_zero m hcf_prime.ne_zero) (hspec.symm.trans hu)
      rw [hu_eq]
    · exact absurd ⟨m, hm⟩ hex
  have hψ_raw_not : ∀ (c : R) (j : ℕ), (¬ ∃ m : ℕ, (m : ℚ) = μ * (j : ℚ)) → ψ_raw c j = 0 := by
    intro c j h; dsimp only [ψ_raw]; exact dite_eq_right_iff.mpr fun hx ↦ absurd hx h
  have hψ_raw_fin : ∀ c : R, ∀ j : ℕ, (φ c).natDegree < j → ψ_raw c j = 0 := by
    intro c j hj
    by_cases hex : ∃ m : ℕ, (m : ℚ) = μ * (j : ℚ)
    · obtain ⟨m, hm⟩ := hex
      rw [hψ_raw_eq c j m 0 hm (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, mul_zero]),
        map_zero]
    · exact hψ_raw_not c j hex
  let ψ_R_fun (c : R) : D[X] :=
    Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff
      (Finsupp.onFinset (Finset.range ((φ c).natDegree + 1)) (ψ_raw c) (fun j hj ↦ by
        rw [Finset.mem_range]; by_contra hge; exact hj (hψ_raw_fin c j (by omega)))))
  have hψ_R_coeff : ∀ (c : R) (j : ℕ), (ψ_R_fun c).coeff j = ψ_raw c j := fun _ _ ↦ rfl
  let ψ_R : R →ₐ[k] D[X] :=
    { toFun := ψ_R_fun
      map_one' := by
        apply Polynomial.ext; intro j
        rw [hψ_R_coeff]
        cases j with
        | zero =>
          rw [Polynomial.coeff_one_zero, hψ_raw_eq 1 0 0 1 (by simp) (by simp), map_one]
        | succ j =>
          rw [Polynomial.coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero j)]
          by_cases hex : ∃ m : ℕ, (m : ℚ) = μ * ((j + 1 : ℕ) : ℚ)
          · obtain ⟨m, hm⟩ := hex
            rw [hψ_raw_eq 1 (j + 1) m 0 hm (by simp [Polynomial.coeff_one]), map_zero]
          · exact hψ_raw_not 1 (j + 1) hex
      map_zero' := by
        apply Polynomial.ext; intro j
        rw [hψ_R_coeff, Polynomial.coeff_zero]
        by_cases hex : ∃ m : ℕ, (m : ℚ) = μ * (j : ℚ)
        · obtain ⟨m, hm⟩ := hex
          rw [hψ_raw_eq 0 j m 0 hm (by simp), map_zero]
        · exact hψ_raw_not 0 j hex
      map_add' := fun a b ↦ by
        apply Polynomial.ext; intro j
        rw [Polynomial.coeff_add, hψ_R_coeff, hψ_R_coeff, hψ_R_coeff]
        by_cases hex : ∃ m : ℕ, (m : ℚ) = μ * (j : ℚ)
        · obtain ⟨m, hm⟩ := hex
          obtain ⟨ua, hua⟩ := hvb_dvd (by rw [hm]; exact hall_bnd a j)
          obtain ⟨ub, hub⟩ := hvb_dvd (by rw [hm]; exact hall_bnd b j)
          rw [hψ_raw_eq a j m ua hm hua, hψ_raw_eq b j m ub hm hub,
            hψ_raw_eq (a + b) j m (ua + ub) hm (by rw [map_add, Polynomial.coeff_add, hua, hub, mul_add]),
            map_add]
        · rw [hψ_raw_not _ _ hex, hψ_raw_not _ _ hex, hψ_raw_not _ _ hex, add_zero]
      map_mul' := fun a b ↦ by
        apply Polynomial.ext; intro j
        rw [Polynomial.coeff_mul, hψ_R_coeff]
        simp_rw [hψ_R_coeff]
        by_cases hex : ∃ m : ℕ, (m : ℚ) = μ * (j : ℚ)
        · obtain ⟨m, hm⟩ := hex
          have hterm : ∀ q ∈ Finset.antidiagonal j,
              ∃ w : R, (φ a).coeff q.1 * (φ b).coeff q.2 = cf ^ m * w ∧
                qD w = ψ_raw a q.1 * ψ_raw b q.2 := by
            intro q hq
            have hadd : q.1 + q.2 = j := Finset.mem_antidiagonal.mp hq
            by_cases h1 : ∃ m₁ : ℕ, (m₁ : ℚ) = μ * (q.1 : ℚ)
            · obtain ⟨m₁, hm₁⟩ := h1
              have hle1 : m₁ ≤ m := by
                have : (m₁ : ℚ) ≤ (m : ℚ) := by
                  rw [hm₁, hm, ← hadd, Nat.cast_add]; nlinarith
                exact_mod_cast this
              set m₂ := m - m₁
              have hm₂ : (m₂ : ℚ) = μ * (q.2 : ℚ) := by
                have : (m₁ : ℚ) + (m₂ : ℚ) = (m : ℚ) := by exact_mod_cast Nat.add_sub_of_le hle1
                have hmq : (m : ℚ) = μ * (q.1 : ℚ) + μ * (q.2 : ℚ) := by
                  rw [hm, ← hadd, Nat.cast_add]; ring
                linarith
              obtain ⟨ua, hua⟩ := hvb_dvd (by rw [hm₁]; exact hall_bnd a q.1)
              obtain ⟨ub, hub⟩ := hvb_dvd (by rw [hm₂]; exact hall_bnd b q.2)
              refine ⟨ua * ub, ?_, ?_⟩
              · rw [hua, hub, show cf ^ m₁ * ua * (cf ^ m₂ * ub) = cf ^ (m₁ + m₂) * (ua * ub) by ring,
                  Nat.add_sub_of_le hle1]
              · rw [hψ_raw_eq a q.1 m₁ ua hm₁ hua, hψ_raw_eq b q.2 m₂ ub hm₂ hub, map_mul]
            · have hstrict : cf ^ (m + 1) ∣ (φ a).coeff q.1 * (φ b).coeff q.2 := by
                rcases hall_bnd a q.1 with ha0 | hba
                · rw [ha0, zero_mul]; exact dvd_zero _
                · rcases hall_bnd b q.2 with hb0 | hbb
                  · rw [hb0, mul_zero]; exact dvd_zero _
                  · by_cases ha0 : (φ a).coeff q.1 = 0
                    · rw [ha0, zero_mul]; exact dvd_zero _
                    · by_cases hb0 : (φ b).coeff q.2 = 0
                      · rw [hb0, mul_zero]; exact dvd_zero _
                      · have hlt : μ * (q.1 : ℚ) < (vf ((φ a).coeff q.1) : ℚ) :=
                          lt_of_le_of_ne hba fun heq ↦ h1 ⟨vf ((φ a).coeff q.1), heq.symm⟩
                        have hsum_gt : (m : ℚ) < (vf ((φ a).coeff q.1 * (φ b).coeff q.2) : ℚ) := by
                          rw [hvf_mul ha0 hb0, Nat.cast_add, hm, ← hadd, Nat.cast_add]; linarith
                        have hge : m + 1 ≤ vf ((φ a).coeff q.1 * (φ b).coeff q.2) := by
                          have : m < vf ((φ a).coeff q.1 * (φ b).coeff q.2) := by exact_mod_cast hsum_gt
                          omega
                        exact (pow_dvd_pow cf hge).trans (hvf_dvd _ (mul_ne_zero ha0 hb0))
              obtain ⟨r, hr⟩ := hstrict
              refine ⟨cf * r, ?_, ?_⟩
              · rw [hr, pow_succ]; ring
              · rw [hψ_raw_not a q.1 h1, zero_mul, (hqD_zero_iff _).mpr ⟨r, rfl⟩]
          choose w hw_eq hw_qD using hterm
          have hsum_eq : (φ (a * b)).coeff j = cf ^ m * ∑ q ∈ Finset.antidiagonal j,
              if hq : q ∈ Finset.antidiagonal j then w q hq else 0 := by
            rw [map_mul, Polynomial.coeff_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            split_ifs
            exact hw_eq q hq
          rw [hψ_raw_eq (a * b) j m _ hm hsum_eq, map_sum]
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          split_ifs
          exact hw_qD q hq
        · rw [hψ_raw_not (a * b) j hex]
          symm; refine Finset.sum_eq_zero fun q hq ↦ ?_
          have hadd : q.1 + q.2 = j := Finset.mem_antidiagonal.mp hq
          by_cases h1 : ∃ m₁ : ℕ, (m₁ : ℚ) = μ * (q.1 : ℚ)
          · obtain ⟨m₁, hm₁⟩ := h1
            have h2 : ¬ ∃ m₂ : ℕ, (m₂ : ℚ) = μ * (q.2 : ℚ) := fun ⟨m₂, hm₂⟩ ↦
              hex ⟨m₁ + m₂, by rw [Nat.cast_add, hm₁, hm₂, ← hadd, Nat.cast_add]; ring⟩
            rw [hψ_raw_not b q.2 h2, mul_zero]
          · rw [hψ_raw_not a q.1 h1, zero_mul]
      commutes' := fun r ↦ by
        apply Polynomial.ext; intro j
        rw [hψ_R_coeff, Polynomial.algebraMap_apply]
        cases j with
        | zero =>
          rw [Polynomial.coeff_C_zero, hψ_raw_eq _ 0 0 (algebraMap k R r) (by simp)
            (by rw [φ.commutes, Polynomial.algebraMap_apply, Polynomial.coeff_C_zero, pow_zero, one_mul])]
          rfl
        | succ j =>
          rw [Polynomial.coeff_C_succ]
          by_cases hex : ∃ m : ℕ, (m : ℚ) = μ * ((j + 1 : ℕ) : ℚ)
          · obtain ⟨m, hm⟩ := hex
            rw [hψ_raw_eq _ (j + 1) m 0 hm
              (by rw [φ.commutes, Polynomial.algebraMap_apply, Polynomial.coeff_C_succ, mul_zero]),
              map_zero]
          · exact hψ_raw_not _ (j + 1) hex }
  have hψR_cf : ψ_R cf = 0 := by
    apply Polynomial.ext; intro j
    rw [show (ψ_R cf).coeff j = ψ_raw cf j from rfl, Polynomial.coeff_zero]
    cases j with
    | zero =>
      rw [hψ_raw_eq cf 0 0 cf (by simp) (by rw [hφ.coeff_zero, pow_zero, one_mul]),
        (hqD_zero_iff cf).mpr dvd_rfl]
    | succ j =>
      by_cases hex : ∃ m : ℕ, (m : ℚ) = μ * ((j + 1 : ℕ) : ℚ)
      · obtain ⟨m, hm⟩ := hex
        have hcf' : φ cf = Polynomial.C cf := hcf
        rw [hψ_raw_eq cf (j + 1) m 0 hm (by rw [hcf', Polynomial.coeff_C_succ, mul_zero]), map_zero]
      · exact hψ_raw_not cf (j + 1) hex
  let ψ : D →ₐ[k] D[X] := Ideal.Quotient.liftₐ (Ideal.span ({cf} : Set R)) ψ_R (fun c hc ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hc
    rw [map_mul, hψR_cf, zero_mul])
  have hψ_qD : ∀ c : R, ψ (qD c) = ψ_R c := fun _ ↦ rfl
  -- Verify `IsExpMap k D ψ`
  have hψ_exp : IsExpMap k D ψ := by
    refine ⟨fun d ↦ ?_, fun d j l ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective d
      change (ψ (qD c)).coeff 0 = qD c
      rw [hψ_qD, show (ψ_R c).coeff 0 = ψ_raw c 0 from rfl,
        hψ_raw_eq c 0 0 c (by simp) (by rw [hφ.coeff_zero, pow_zero, one_mul])]
    · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective d
      change (ψ ((ψ (qD c)).coeff j)).coeff l = ((j + l).choose j : D) * (ψ (qD c)).coeff (j + l)
      rw [hψ_qD, show (ψ_R c).coeff j = ψ_raw c j from rfl,
        show (ψ_R c).coeff (j + l) = ψ_raw c (j + l) from rfl]
      by_cases h1 : ∃ m₁ : ℕ, (m₁ : ℚ) = μ * (j : ℚ)
      · obtain ⟨m₁, hm₁⟩ := h1
        obtain ⟨u, hu⟩ := hvb_dvd (by rw [hm₁]; exact hall_bnd c j)
        rw [hψ_raw_eq c j m₁ u hm₁ hu, hψ_qD, show (ψ_R u).coeff l = ψ_raw u l from rfl]
        by_cases h2 : ∃ m₂ : ℕ, (m₂ : ℚ) = μ * (l : ℚ)
        · obtain ⟨m₂, hm₂⟩ := h2
          obtain ⟨v, hv⟩ := hvb_dvd (by rw [hm₂]; exact hall_bnd u l)
          have h12 : ((m₁ + m₂ : ℕ) : ℚ) = μ * ((j + l : ℕ) : ℚ) := by
            rw [Nat.cast_add, hm₁, hm₂, Nat.cast_add]; ring
          obtain ⟨w, hw⟩ := hvb_dvd (by rw [h12]; exact hall_bnd c (j + l))
          rw [hψ_raw_eq u l m₂ v hm₂ hv, hψ_raw_eq c (j + l) (m₁ + m₂) w h12 hw]
          have hcf_pow_inv : φ (cf ^ m₁) = Polynomial.C (cf ^ m₁) := by
            have hcf' : φ cf = Polynomial.C cf := hcf
            rw [map_pow, hcf', Polynomial.C_pow]
          have hcomp : cf ^ (m₁ + m₂) * v = cf ^ (m₁ + m₂) * (((j + l).choose j : R) * w) := by
            calc cf ^ (m₁ + m₂) * v = cf ^ m₁ * (cf ^ m₂ * v) := by rw [pow_add, mul_assoc]
              _ = cf ^ m₁ * (φ u).coeff l := by rw [← hv]
              _ = (φ (cf ^ m₁ * u)).coeff l := by
                rw [map_mul, hcf_pow_inv, Polynomial.coeff_C_mul]
              _ = (φ ((φ c).coeff j)).coeff l := by rw [← hu]
              _ = ((j + l).choose j : R) * (φ c).coeff (j + l) := hφ.coeff_comp c j l
              _ = cf ^ (m₁ + m₂) * (((j + l).choose j : R) * w) := by rw [hw]; ring
          have hv_eq : v = ((j + l).choose j : R) * w :=
            mul_left_cancel₀ (pow_ne_zero _ hcf_prime.ne_zero) hcomp
          rw [hv_eq, map_mul, map_natCast]
        · have h12 : ¬ ∃ m : ℕ, (m : ℚ) = μ * ((j + l : ℕ) : ℚ) := fun ⟨m, hm⟩ ↦ by
            have hle : m₁ ≤ m := by
              have : (m₁ : ℚ) ≤ (m : ℚ) := by rw [hm₁, hm, Nat.cast_add]; nlinarith
              exact_mod_cast this
            apply h2; refine ⟨m - m₁, ?_⟩
            have : (m₁ : ℚ) + ((m - m₁ : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast Nat.add_sub_of_le hle
            rw [hm, Nat.cast_add] at this; linarith
          rw [hψ_raw_not u l h2, hψ_raw_not c (j + l) h12, mul_zero]
      · rw [hψ_raw_not c j h1, map_zero, Polynomial.coeff_zero]
        by_cases h12 : ∃ m : ℕ, (m : ℚ) = μ * ((j + l : ℕ) : ℚ)
        · obtain ⟨m, hm⟩ := h12
          obtain ⟨w, hw⟩ := hvb_dvd (by rw [hm]; exact hall_bnd c (j + l))
          rw [hψ_raw_eq c (j + l) m w hm hw]
          symm
          rw [← map_natCast qD, ← map_mul, hqD_zero_iff]
          by_cases hcj0 : (φ c).coeff j = 0
          · have h0 : cf ^ m * (((j + l).choose j : R) * w) = 0 := by
              calc cf ^ m * (((j + l).choose j : R) * w) =
                  ((j + l).choose j : R) * (φ c).coeff (j + l) := by rw [hw]; ring
                _ = (φ ((φ c).coeff j)).coeff l := (hφ.coeff_comp c j l).symm
                _ = 0 := by rw [hcj0, map_zero, Polynomial.coeff_zero]
            have hcw0 : ((j + l).choose j : R) * w = 0 :=
              (mul_eq_zero.mp h0).resolve_left (pow_ne_zero m hcf_prime.ne_zero)
            rw [hcw0]; exact dvd_zero cf
          · set m₁ := vf ((φ c).coeff j)
            have hm₁_gt : μ * (j : ℚ) < (m₁ : ℚ) := by
              rcases hall_bnd c j with h0 | hle
              · exact absurd h0 hcj0
              · exact lt_of_le_of_ne hle fun heq ↦ h1 ⟨m₁, heq.symm⟩
            obtain ⟨u, hu⟩ := hvf_dvd ((φ c).coeff j) hcj0
            have hcf_pow_inv : φ (cf ^ m₁) = Polynomial.C (cf ^ m₁) := by
              have hcf' : φ cf = Polynomial.C cf := hcf
              rw [map_pow, hcf', Polynomial.C_pow]
            have hcomp : cf ^ m * (((j + l).choose j : R) * w) = cf ^ m₁ * (φ u).coeff l := by
              calc cf ^ m * (((j + l).choose j : R) * w) =
                  ((j + l).choose j : R) * (φ c).coeff (j + l) := by rw [hw]; ring
                _ = (φ ((φ c).coeff j)).coeff l := (hφ.coeff_comp c j l).symm
                _ = (φ (cf ^ m₁ * u)).coeff l := by rw [hu]
                _ = cf ^ m₁ * (φ u).coeff l := by rw [map_mul, hcf_pow_inv, Polynomial.coeff_C_mul]
            by_cases hul0 : (φ u).coeff l = 0
            · rw [hul0, mul_zero] at hcomp
              have hcw0 := (mul_eq_zero.mp hcomp).resolve_left (pow_ne_zero m hcf_prime.ne_zero)
              rw [hcw0]; exact dvd_zero cf
            · have hle_ul : μ * (l : ℚ) ≤ (vf ((φ u).coeff l) : ℚ) :=
                (hall_bnd u l).resolve_left hul0
              have htot_gt : (m : ℚ) < ((m₁ + vf ((φ u).coeff l) : ℕ) : ℚ) := by
                rw [hm, Nat.cast_add, Nat.cast_add]; linarith
              have htot_ge : m + 1 ≤ m₁ + vf ((φ u).coeff l) := by
                have : m < m₁ + vf ((φ u).coeff l) := by exact_mod_cast htot_gt
                omega
              obtain ⟨r, hr⟩ := hvf_dvd ((φ u).coeff l) hul0
              have hdvd1 : cf ^ (m + 1) ∣ cf ^ m * (((j + l).choose j : R) * w) := by
                rw [hcomp, hr, ← mul_assoc, ← pow_add]
                exact dvd_mul_of_dvd_left (pow_dvd_pow cf htot_ge) r
              obtain ⟨s, hs⟩ := hdvd1
              refine ⟨s, mul_left_cancel₀ (pow_ne_zero m hcf_prime.ne_zero) ?_⟩
              rw [hs, pow_succ]; ring
        · rw [hψ_raw_not c (j + l) h12, mul_zero]
  -- Verify `IsNontrivialExpMap ψ`
  have hψ_nt : IsNontrivialExpMap ψ := by
    have hnt_of : ∀ g : R, μ ∈ slopesOf g → IsNontrivialExpMap ψ := by
      intro g hmem
      simp only [slopesOf, Finset.mem_image, Finset.mem_filter, Polynomial.mem_support_iff] at hmem
      obtain ⟨j, ⟨hj_ne, hj_pos⟩, hμeq⟩ := hmem
      have hj_q : (j : ℚ) ≠ 0 := by positivity
      set m := vf ((φ g).coeff j)
      have hm : (m : ℚ) = μ * (j : ℚ) := by rw [← hμeq, div_mul_cancel₀ _ hj_q]
      obtain ⟨u, hu⟩ := hvf_dvd ((φ g).coeff j) hj_ne
      have hnu : ¬ cf ∣ u := fun ⟨r, hr⟩ ↦
        hvf_not_succ _ hj_ne ⟨r, by change (φ g).coeff j = cf ^ (m + 1) * r; rw [hu, hr, pow_succ]; ring⟩
      refine ⟨qD g, fun h ↦ hnu ?_⟩
      have hj := congrArg (fun P : D[X] ↦ P.coeff j) h
      rw [hψ_qD, show (ψ_R g).coeff j = ψ_raw g j from rfl, hψ_raw_eq g j m u hm hu,
        Polynomial.coeff_C, ite_eq_right_iff.mpr fun h' ↦ absurd h' (Nat.ne_of_gt hj_pos)] at hj
      exact (hqD_zero_iff u).mp hj
    simp only [S_sl, Finset.mem_union] at hμ_mem
    rcases hμ_mem with ((h | h) | h) | h
    · exact hnt_of rx h
    · exact hnt_of ry h
    · exact hnt_of rz h
    · exact hnt_of rt h
  -- Verify `qD ry ∈ expInvariants ψ`
  have hqry_inv : qD ry ∈ expInvariants ψ := by
    change ψ (qD ry) = Polynomial.C (qD ry)
    apply Polynomial.ext; intro j
    cases j with
    | zero => rw [hψ_exp.coeff_zero, Polynomial.coeff_C_zero]
    | succ j =>
      rw [hψ_qD, show (ψ_R ry).coeff (j + 1) = ψ_raw ry (j + 1) from rfl, Polynomial.coeff_C_succ]
      by_cases hex : ∃ m : ℕ, (m : ℚ) = μ * ((j + 1 : ℕ) : ℚ)
      · obtain ⟨m, hm⟩ := hex
        have hry' : φ ry = Polynomial.C ry := hry
        rw [hψ_raw_eq ry (j + 1) m 0 hm (by rw [hry', Polynomial.coeff_C_succ, mul_zero]), map_zero]
      · exact hψ_raw_not ry (j + 1) hex
  exact ⟨hD_dom, ψ, hψ_exp, hψ_nt, hqry_inv⟩

/-! #### Part 7c: Algebraic dependence over `k[ȳ]`, `D_S` as a PID, and Subcase IIa contradiction -/

/-- Any non-unit nonzero polynomial `f ∈ k[Z, T]` has positive degree `d₀ ≥ 1` in some variable
`X i₀`, and its leading `X i₀`-coefficient (in `k[X i₁]`) is nonzero and not divisible by `f`. -/
private theorem poly2_leading_in_var {k : Type*} [Field k] {f : Poly2 k}
    (hf0 : f ≠ 0) (hf_nu : ¬ IsUnit f) :
    ∃ (i₀ i₁ : Fin 2) (d₀ : ℕ) (g : ℕ → k[X]),
      i₀ ≠ i₁ ∧ 1 ≤ d₀ ∧ g d₀ ≠ 0 ∧
      f = ∑ r ∈ Finset.range (d₀ + 1),
        Polynomial.aeval (MvPolynomial.X i₁) (g r) * MvPolynomial.X i₀ ^ r ∧
      ¬ f ∣ Polynomial.aeval (MvPolynomial.X i₁) (g d₀) := by
  classical
  have hex_pos : ∃ (i₀ : Fin 2) (e : Fin 2 →₀ ℕ), e ∈ f.support ∧ 0 < e i₀ := by
    by_contra hall; push Not at hall
    have hfeq : f = MvPolynomial.C (f.coeff 0) := by
      ext e; rw [MvPolynomial.coeff_C]
      by_cases he0 : e = 0
      · subst he0; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm he0]
        by_contra hne
        have hmem := MvPolynomial.mem_support_iff.mpr hne
        have h0 := Nat.eq_zero_of_le_zero (hall 0 e hmem)
        have h1 := Nat.eq_zero_of_le_zero (hall 1 e hmem)
        apply he0; ext i; fin_cases i <;> simp [h0, h1]
    have hc0 : f.coeff 0 ≠ 0 := fun h ↦ hf0 (by rw [hfeq, h, map_zero])
    exact hf_nu (by rw [hfeq]; exact (IsUnit.mk0 (f.coeff 0) hc0).map MvPolynomial.C)
  obtain ⟨i₀, e₀, he₀_sup, he₀_pos⟩ := hex_pos
  let i₁ : Fin 2 := if i₀ = 0 then 1 else 0
  have hi_ne : i₀ ≠ i₁ := by fin_cases i₀ <;> decide
  have hi_dich : ∀ i : Fin 2, i = i₀ ∨ i = i₁ := by
    intro i; fin_cases i₀ <;> fin_cases i <;> simp [i₁]
  let Θ : Poly2 k →ₐ[k] (k[X])[X] :=
    MvPolynomial.aeval fun i ↦ if i = i₀ then Polynomial.X else Polynomial.C Polynomial.X
  let Θ_inv : (k[X])[X] →ₐ[k] Poly2 k :=
    Polynomial.eval₂AlgHom (Polynomial.aeval (MvPolynomial.X i₁)) (MvPolynomial.X i₀)
      (fun _ ↦ Commute.all _ _)
  have hΘ_inv_Θ : ∀ Q : Poly2 k, Θ_inv (Θ Q) = Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      simp only [Θ, Θ_inv, MvPolynomial.aeval_C, Polynomial.eval₂AlgHom_apply]
      change Polynomial.eval₂ (Polynomial.aeval (MvPolynomial.X i₁)).toRingHom (MvPolynomial.X i₀)
        (Polynomial.C (Polynomial.C c)) = MvPolynomial.C c
      rw [Polynomial.eval₂_C]
      simp
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | mul_X u i hu =>
      rw [map_mul, map_mul, hu]; congr 1
      rcases hi_dich i with rfl | rfl
      · simp [Θ, Θ_inv]
      · simp [Θ, Θ_inv, hi_ne.symm]
  have hΘ_aeval : ∀ q : k[X], Θ (Polynomial.aeval (MvPolynomial.X i₁) q) = Polynomial.C q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, map_mul, map_pow, map_mul, map_pow]
      have hC : Θ (algebraMap k (Poly2 k) a) = Polynomial.C (Polynomial.C a) := by
        rw [Θ.commutes]; rfl
      have hX : Θ (MvPolynomial.X i₁) = Polynomial.C Polynomial.X := by
        simp [Θ, hi_ne.symm]
      rw [hC, hX, ← Polynomial.C_pow]
  set P : (k[X])[X] := Θ f
  have hP_ne : P ≠ 0 := fun h0 ↦ hf0 (by rw [← hΘ_inv_Θ f, show Θ f = P from rfl, h0, map_zero])
  set d₀ : ℕ := P.natDegree
  have hd₀_pos : 1 ≤ d₀ := by
    by_contra hlt
    have hd0 : P.natDegree = 0 := by omega
    have hPC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hf_eq : f = Polynomial.aeval (MvPolynomial.X i₁) (P.coeff 0) := by
      rw [← hΘ_inv_Θ f, show Θ f = P from rfl, hPC]
      simp [Θ_inv]
    have hzero_i0 : ∀ q : k[X], ∀ e ∈ (Polynomial.aeval (MvPolynomial.X i₁) q : Poly2 k).support,
        e i₀ = 0 := by
      intro q
      induction q using Polynomial.induction_on' with
      | add u v hu hv =>
        intro e he
        have hne := MvPolynomial.mem_support_iff.mp he
        rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hne
        by_cases h1 : (Polynomial.aeval (MvPolynomial.X i₁) u : Poly2 k).coeff e = 0
        · rw [h1, zero_add] at hne; exact hv e (MvPolynomial.mem_support_iff.mpr hne)
        · exact hu e (MvPolynomial.mem_support_iff.mpr h1)
      | monomial n a =>
        intro e he
        have hne := MvPolynomial.mem_support_iff.mp he
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, MvPolynomial.X_pow_eq_monomial, MvPolynomial.algebraMap_eq,
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial] at hne
        have heq : e = Finsupp.single i₁ n := by
          by_contra h; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h'.symm h] at hne; exact hne rfl
        rw [heq, Finsupp.single_eq_of_ne hi_ne]
    rw [hf_eq] at he₀_sup
    have := hzero_i0 (P.coeff 0) e₀ he₀_sup
    omega
  have hgd₀_ne : P.coeff d₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  refine ⟨i₀, i₁, d₀, fun r ↦ P.coeff r, hi_ne, hd₀_pos, hgd₀_ne, ?_, ?_⟩
  · have hPsum : P = ∑ r ∈ Finset.range (d₀ + 1), Polynomial.C (P.coeff r) * Polynomial.X ^ r := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    have h1 := congrArg Θ_inv hPsum
    rw [show Θ_inv P = f from hΘ_inv_Θ f, map_sum] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Θ_inv]
  · rintro ⟨h, hh⟩
    have h1 := congrArg Θ hh
    rw [hΘ_aeval, map_mul] at h1
    have hΘh_ne : Θ h ≠ 0 := fun h0 ↦
      Polynomial.C_ne_zero.mpr hgd₀_ne (by rw [h1, h0, mul_zero])
    have hdeg := congrArg Polynomial.natDegree h1
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hP_ne hΘh_ne] at hdeg
    omega

/-- Strong-induction reduction: if `∑_{r ≤ d₀} g_r(w₁) * w₀^r = 0` in `D` with `L_f = g_{d₀}(w₁)`
and `E_f = max_r deg(g_r)`, then for all `a ≤ N`, `L_f^N * w₀^a` lies in the `k`-span of
`{ w₀^r * w₁^b | r < d₀, b ≤ N * E_f }`. -/
private theorem quot_w0_power_span {k D : Type*} [Field k] [CommRing D] [Algebra k D]
    (w₀ w₁ : D) {d₀ : ℕ} (hd₀ : 1 ≤ d₀) (g : ℕ → k[X])
    (hrel : ∑ r ∈ Finset.range (d₀ + 1), Polynomial.aeval w₁ (g r) * w₀ ^ r = 0) :
    let Lf := Polynomial.aeval w₁ (g d₀)
    let Ef := (Finset.range (d₀ + 1)).sup fun r ↦ (g r).natDegree
    ∀ (N a : ℕ), a ≤ N →
      Lf ^ N * w₀ ^ a ∈ Submodule.span k
        { x : D | ∃ r b : ℕ, r < d₀ ∧ b ≤ N * Ef ∧ x = w₀ ^ r * w₁ ^ b } := by
  classical
  let Lf := Polynomial.aeval w₁ (g d₀)
  let Ef := (Finset.range (d₀ + 1)).sup fun r ↦ (g r).natDegree
  have hdeg_le : ∀ r ≤ d₀, (g r).natDegree ≤ Ef := fun r hr ↦
    Finset.le_sup (f := fun j ↦ (g j).natDegree) (Finset.mem_range.mpr (by omega))
  -- Helper: multiplying any element of `span {w₀^r * w₁^b | r < d₀, b ≤ B}` by `aeval w₁ q`
  -- (`q.natDegree ≤ K`) lands in `span {w₀^r * w₁^b | r < d₀, b ≤ B + K}`.
  have hmul_poly : ∀ (q : k[X]) (B K : ℕ) (x : D), q.natDegree ≤ K →
      x ∈ Submodule.span k { y : D | ∃ r b : ℕ, r < d₀ ∧ b ≤ B ∧ y = w₀ ^ r * w₁ ^ b } →
      Polynomial.aeval w₁ q * x ∈ Submodule.span k
        { y : D | ∃ r b : ℕ, r < d₀ ∧ b ≤ B + K ∧ y = w₀ ^ r * w₁ ^ b } := by
    intro q B K x hqK hx
    have hq_sum : Polynomial.aeval w₁ q =
        ∑ u ∈ Finset.range (K + 1), (q.coeff u) • w₁ ^ u := by
      have h1 : q = ∑ u ∈ Finset.range (K + 1), Polynomial.C (q.coeff u) * Polynomial.X ^ u := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow q]
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun u _ hu ↦ ?_
        rw [Finset.mem_range] at hu
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
      conv_lhs => rw [h1, map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]
    rw [hq_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun u hu ↦ ?_
    have huK : u ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [smul_mul_assoc]
    refine Submodule.smul_mem _ _ ?_
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro y ⟨r, b, hr, hb, rfl⟩
      refine Submodule.subset_span ⟨r, b + u, hr, by omega, ?_⟩
      rw [pow_add]; ring
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro y₁ y₂ _ _ ih₁ ih₂; rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    · intro c y _ ih; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih
  -- Step 1: `a = N` by strong induction on `a`
  have hdiag : ∀ a : ℕ, Lf ^ a * w₀ ^ a ∈ Submodule.span k
      { y : D | ∃ r b : ℕ, r < d₀ ∧ b ≤ a * Ef ∧ y = w₀ ^ r * w₁ ^ b } := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a ih =>
      by_cases ha : a < d₀
      · have h1 : Lf ^ a * w₀ ^ a = Polynomial.aeval w₁ ((g d₀) ^ a) * (w₀ ^ a * w₁ ^ 0) := by
          simp [Lf]
        rw [h1]
        have hdeg : ((g d₀) ^ a).natDegree ≤ a * Ef :=
          (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left a (hdeg_le d₀ le_rfl))
        have hbase : w₀ ^ a * w₁ ^ 0 ∈ Submodule.span k
            { y : D | ∃ r b : ℕ, r < d₀ ∧ b ≤ 0 ∧ y = w₀ ^ r * w₁ ^ b } :=
          Submodule.subset_span ⟨a, 0, ha, le_rfl, rfl⟩
        simpa [zero_add] using hmul_poly ((g d₀) ^ a) 0 (a * Ef) _ hdeg hbase
      · have hdle : d₀ ≤ a := Nat.le_of_not_lt ha
        set m := a - d₀
        have hm_add : m + d₀ = a := Nat.sub_add_cancel hdle
        have hrel' : Lf * w₀ ^ d₀ = - ∑ r ∈ Finset.range d₀, Polynomial.aeval w₁ (g r) * w₀ ^ r := by
          rw [Finset.sum_range_succ] at hrel
          exact eq_neg_of_add_eq_zero_right hrel
        have hsplit : Lf ^ a * w₀ ^ a =
            - ∑ r ∈ Finset.range d₀,
              Polynomial.aeval w₁ (g r * (g d₀) ^ (d₀ - 1 - r)) * (Lf ^ (m + r) * w₀ ^ (m + r)) := by
          have ha_pos : 1 ≤ a := le_trans hd₀ hdle
          have h1 : Lf ^ a * w₀ ^ a = Lf ^ (a - 1) * w₀ ^ m * (Lf * w₀ ^ d₀) := by
            have hL : Lf ^ a = Lf ^ (a - 1) * Lf := by
              conv_lhs => rw [← Nat.sub_add_cancel ha_pos, pow_succ]
            have hw : w₀ ^ a = w₀ ^ m * w₀ ^ d₀ := by rw [← pow_add, hm_add]
            rw [hL, hw]; ring
          rw [h1, hrel', mul_neg, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr_lt : r < d₀ := Finset.mem_range.mp hr
          have hexp : (d₀ - 1 - r) + (m + r) = a - 1 := by omega
          rw [map_mul, map_pow]
          change Lf ^ (a - 1) * w₀ ^ m * (Polynomial.aeval w₁ (g r) * w₀ ^ r) =
            Polynomial.aeval w₁ (g r) * Lf ^ (d₀ - 1 - r) * (Lf ^ (m + r) * w₀ ^ (m + r))
          have hL2 : Lf ^ (a - 1) = Lf ^ (d₀ - 1 - r) * Lf ^ (m + r) := by
            rw [← pow_add, hexp]
          have hw2 : w₀ ^ (m + r) = w₀ ^ m * w₀ ^ r := pow_add w₀ m r
          rw [hL2, hw2]; ring
        rw [hsplit]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun r hr ↦ ?_)
        have hr_lt : r < d₀ := Finset.mem_range.mp hr
        have hmr_lt : m + r < a := by omega
        have hdeg_q : (g r * (g d₀) ^ (d₀ - 1 - r)).natDegree ≤ (d₀ - r) * Ef := by
          calc (g r * (g d₀) ^ (d₀ - 1 - r)).natDegree
              ≤ (g r).natDegree + ((g d₀) ^ (d₀ - 1 - r)).natDegree := Polynomial.natDegree_mul_le
            _ ≤ Ef + (d₀ - 1 - r) * (g d₀).natDegree :=
                Nat.add_le_add (hdeg_le r (by omega)) Polynomial.natDegree_pow_le
            _ ≤ Ef + (d₀ - 1 - r) * Ef := Nat.add_le_add_left (Nat.mul_le_mul_left _ (hdeg_le d₀ le_rfl)) _
            _ = (d₀ - r) * Ef := by
                have : 1 + (d₀ - 1 - r) = d₀ - r := by omega
                calc Ef + (d₀ - 1 - r) * Ef = (1 + (d₀ - 1 - r)) * Ef := by ring
                  _ = (d₀ - r) * Ef := by rw [this]
        have hstep := hmul_poly (g r * (g d₀) ^ (d₀ - 1 - r)) ((m + r) * Ef) ((d₀ - r) * Ef) _
          hdeg_q (ih (m + r) hmr_lt)
        have heq_bd : (m + r) * Ef + (d₀ - r) * Ef = a * Ef := by
          have : (m + r) + (d₀ - r) = a := by omega
          rw [← add_mul, this]
        rwa [heq_bd] at hstep
  -- Step 2: General `a ≤ N`
  dsimp only
  intro N a haN
  have hsplit : Lf ^ N * w₀ ^ a = Polynomial.aeval w₁ ((g d₀) ^ (N - a)) * (Lf ^ a * w₀ ^ a) := by
    rw [map_pow]
    change Lf ^ N * w₀ ^ a = Lf ^ (N - a) * (Lf ^ a * w₀ ^ a)
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel haN]
  rw [hsplit]
  have hdeg : ((g d₀) ^ (N - a)).natDegree ≤ (N - a) * Ef :=
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left (N - a) (hdeg_le d₀ le_rfl))
  have hstep := hmul_poly ((g d₀) ^ (N - a)) (a * Ef) ((N - a) * Ef) _ hdeg (hdiag a)
  have heq_bd : a * Ef + (N - a) * Ef = N * Ef := by
    rw [← add_mul, Nat.add_sub_of_le haN]
  rwa [heq_bd] at hstep

/-- Every nonzero invariant `s ∈ D^ψ` of a nontrivial exponential map `ψ` on `D = R ⧸ (cf)`
fixing `qD ry` is algebraically dependent on `qD ry` over `k` (with nonzero `s^0` coefficient). -/
private theorem quot_invariants_alg_over_y {k R : Type*} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    {rx ry rz rt cf : R} {G0 f : Poly2 k}
    (hgen : Algebra.adjoin k ({rx, ry, rz, rt} : Set R) = ⊤)
    (hrel : rx ^ 2 * ry = MvPolynomial.aeval ![rz, rt] G0)
    (hf_prime : Prime f)
    (hcf_eq : cf = MvPolynomial.aeval ![rz, rt] f)
    (hf_inj : ∀ q : Poly2 k, cf ∣ MvPolynomial.aeval ![rz, rt] q → f ∣ q)
    (hqx_ne : ¬ cf ∣ rx)
    (hD_dom : IsDomain (R ⧸ Ideal.span ({cf} : Set R)))
    {ψ : (R ⧸ Ideal.span ({cf} : Set R)) →ₐ[k] (R ⧸ Ideal.span ({cf} : Set R))[X]}
    (hψ : IsExpMap k (R ⧸ Ideal.span ({cf} : Set R)) ψ)
    (hψ_nt : IsNontrivialExpMap ψ)
    (hqy_inv : Ideal.Quotient.mkₐ k (Ideal.span ({cf} : Set R)) ry ∈ expInvariants ψ)
    {s : R ⧸ Ideal.span ({cf} : Set R)} (hs_inv : s ∈ expInvariants ψ) (hs_ne : s ≠ 0) :
    ∃ (m : ℕ) (c : Fin (m + 1) → k[X]), c 0 ≠ 0 ∧
      ∑ i : Fin (m + 1),
        Polynomial.aeval (Ideal.Quotient.mkₐ k (Ideal.span ({cf} : Set R)) ry) (c i) * s ^ i.1 = 0 := by
  classical
  let D := R ⧸ Ideal.span ({cf} : Set R)
  have : IsDomain D := hD_dom
  let qD : R →ₐ[k] D := Ideal.Quotient.mkₐ k (Ideal.span ({cf} : Set R))
  have hqD_zero_iff : ∀ c : R, qD c = 0 ↔ cf ∣ c := fun c ↦ by
    change Ideal.Quotient.mk (Ideal.span ({cf} : Set R)) c = 0 ↔ cf ∣ c
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  let F := FractionRing D
  let ι : D →+* F := algebraMap D F
  have hι_inj : Function.Injective ι := IsFractionRing.injective D F
  have hι_ne : ∀ {d : D}, d ≠ 0 → ι d ≠ 0 := fun hd h ↦ hd (hι_inj (by simpa using h))
  -- Apply Miyanishi localization to `ψ` on `D`
  obtain ⟨K_D, D_S, hK_mem, hD_mem, ⟨e⟩⟩ := expMap_localize_miyanishi (R := D) (p := p) hψ hψ_nt
  let aF : F := (e Polynomial.X).1
  obtain ⟨a_num, a_den, _, ha_den_ne, haF_eq⟩ := (hD_mem aF).mp (e Polynomial.X).2
  -- Extract variable `i₀` in which `f` has degree `d₀ ≥ 1`
  obtain ⟨i₀, i₁, d₀, g, hi_ne, hd₀_pos, hgd₀_ne, hf_sum, hf_ndvd⟩ :=
    poly2_leading_in_var hf_prime.ne_zero hf_prime.not_isUnit
  let dx : D := qD rx
  let dy : D := qD ry
  let dz : D := qD rz
  let dt : D := qD rt
  let w₀ : D := if i₀ = 0 then dz else dt
  let w₁ : D := if i₁ = 0 then dz else dt
  have hdx_ne : dx ≠ 0 := fun h0 ↦ hqx_ne ((hqD_zero_iff rx).mp h0)
  have hq_aeval : ∀ Q : Poly2 k, qD (MvPolynomial.aeval ![rz, rt] Q) = MvPolynomial.aeval ![dz, dt] Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [dz, dt]
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | mul_X u i hu =>
      rw [map_mul, map_mul, map_mul, hu]; congr 1
      fin_cases i <;> simp [dz, dt]
  have hXw0 : MvPolynomial.aeval (R := k) ![dz, dt] (MvPolynomial.X i₀) = w₀ := by
    fin_cases i₀ <;> simp [w₀]
  have hXw1 : MvPolynomial.aeval (R := k) ![dz, dt] (MvPolynomial.X i₁) = w₁ := by
    fin_cases i₁ <;> simp [w₁]
  have haeval_w1 : ∀ q : k[X],
      MvPolynomial.aeval (R := k) ![dz, dt] (Polynomial.aeval (R := k) (MvPolynomial.X i₁) q) =
        Polynomial.aeval w₁ q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, map_mul, map_pow, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, (MvPolynomial.aeval ![dz, dt]).commutes, hXw1]
  let Lf : D := Polynomial.aeval w₁ (g d₀)
  let Ef : ℕ := (Finset.range (d₀ + 1)).sup fun r ↦ (g r).natDegree
  have hLf_ne : Lf ≠ 0 := by
    intro h0
    have h1 : qD (MvPolynomial.aeval ![rz, rt] (Polynomial.aeval (R := k) (MvPolynomial.X i₁ : Poly2 k) (g d₀))) = 0 := by
      rw [hq_aeval, haeval_w1]; exact h0
    exact hf_ndvd (hf_inj _ ((hqD_zero_iff _).mp h1))
  have hrel_w : ∑ r ∈ Finset.range (d₀ + 1), Polynomial.aeval w₁ (g r) * w₀ ^ r = 0 := by
    have h0 : qD (MvPolynomial.aeval ![rz, rt] f) = 0 :=
      (hqD_zero_iff _).mpr (by rw [← hcf_eq])
    rw [hq_aeval, hf_sum, map_sum] at h0
    convert h0 using 2 with r
    rw [map_mul, map_pow, haeval_w1, hXw0]
  -- Every `d ∈ D` can be cleared by some power `dx ^ K` into a finite `k`-span of `dx^α * w₀^β * w₁^γ`
  have hclear_D : ∀ d : D, ∃ (K B : ℕ),
      dx ^ K * d ∈ Submodule.span k
        { x : D | ∃ α β γ : ℕ, α ≤ B ∧ β ≤ B ∧ γ ≤ B ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } := by
    have hspan_mul : ∀ (B₁ B₂ : ℕ) (x₁ x₂ : D),
        x₁ ∈ Submodule.span k { x : D | ∃ α β γ : ℕ, α ≤ B₁ ∧ β ≤ B₁ ∧ γ ≤ B₁ ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } →
        x₂ ∈ Submodule.span k { x : D | ∃ α β γ : ℕ, α ≤ B₂ ∧ β ≤ B₂ ∧ γ ≤ B₂ ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } →
        x₁ * x₂ ∈ Submodule.span k
          { x : D | ∃ α β γ : ℕ, α ≤ B₁ + B₂ ∧ β ≤ B₁ + B₂ ∧ γ ≤ B₁ + B₂ ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } := by
      intro B₁ B₂ x₁ x₂ hx₁ hx₂
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx₁
      · rintro y₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, rfl⟩
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx₂
        · rintro y₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, rfl⟩
          refine Submodule.subset_span ⟨α₁ + α₂, β₁ + β₂, γ₁ + γ₂, by omega, by omega, by omega, ?_⟩
          rw [pow_add, pow_add, pow_add]; ring
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro u v _ _ ihu ihv; rw [mul_add]; exact Submodule.add_mem _ ihu ihv
        · intro c u _ ihu; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ihu
      · rw [zero_mul]; exact Submodule.zero_mem _
      · intro u v _ _ ihu ihv; rw [add_mul]; exact Submodule.add_mem _ ihu ihv
      · intro c u _ ihu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ihu
    have hspan_mono : ∀ {B₁ B₂ : ℕ}, B₁ ≤ B₂ →
        Submodule.span k { x : D | ∃ α β γ : ℕ, α ≤ B₁ ∧ β ≤ B₁ ∧ γ ≤ B₁ ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } ≤
        Submodule.span k { x : D | ∃ α β γ : ℕ, α ≤ B₂ ∧ β ≤ B₂ ∧ γ ≤ B₂ ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } := by
      intro B₁ B₂ hle
      refine Submodule.span_mono ?_
      rintro x ⟨α, β, γ, hα, hβ, hγ, rfl⟩
      exact ⟨α, β, γ, le_trans hα hle, le_trans hβ hle, le_trans hγ hle, rfl⟩
    have hdz_mem : dz ∈ Submodule.span k
        { x : D | ∃ α β γ : ℕ, α ≤ 1 ∧ β ≤ 1 ∧ γ ≤ 1 ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } := by
      fin_cases i₀ <;> fin_cases i₁
      · exact absurd rfl hi_ne
      · refine Submodule.subset_span ⟨0, 1, 0, by omega, by omega, by omega, ?_⟩; simp [w₀]
      · refine Submodule.subset_span ⟨0, 0, 1, by omega, by omega, by omega, ?_⟩; simp [w₁]
      · exact absurd rfl hi_ne
    have hdt_mem : dt ∈ Submodule.span k
        { x : D | ∃ α β γ : ℕ, α ≤ 1 ∧ β ≤ 1 ∧ γ ≤ 1 ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } := by
      fin_cases i₀ <;> fin_cases i₁
      · exact absurd rfl hi_ne
      · refine Submodule.subset_span ⟨0, 0, 1, by omega, by omega, by omega, ?_⟩; simp [w₁]
      · refine Submodule.subset_span ⟨0, 1, 0, by omega, by omega, by omega, ?_⟩; simp [w₀]
      · exact absurd rfl hi_ne
    have hG0_mem : ∃ BG : ℕ, MvPolynomial.aeval ![dz, dt] G0 ∈ Submodule.span k
        { x : D | ∃ α β γ : ℕ, α ≤ BG ∧ β ≤ BG ∧ γ ≤ BG ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } := by
      have hind : ∀ Q : Poly2 k, ∃ BQ : ℕ, MvPolynomial.aeval ![dz, dt] Q ∈ Submodule.span k
          { x : D | ∃ α β γ : ℕ, α ≤ BQ ∧ β ≤ BQ ∧ γ ≤ BQ ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C c =>
          refine ⟨0, ?_⟩
          rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, by simp⟩)
        | add u v hu hv =>
          obtain ⟨B₁, hB₁⟩ := hu; obtain ⟨B₂, hB₂⟩ := hv
          refine ⟨max B₁ B₂, ?_⟩
          rw [map_add]
          exact Submodule.add_mem _ (hspan_mono (le_max_left _ _) hB₁)
            (hspan_mono (le_max_right _ _) hB₂)
        | mul_X u i hu =>
          obtain ⟨B₁, hB₁⟩ := hu
          refine ⟨B₁ + 1, ?_⟩
          rw [map_mul, MvPolynomial.aeval_X]
          fin_cases i
          · exact hspan_mul B₁ 1 _ dz hB₁ hdz_mem
          · exact hspan_mul B₁ 1 _ dt hB₁ hdt_mem
      exact hind G0
    obtain ⟨BG, hBG⟩ := hG0_mem
    intro d
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
    change ∃ K B, dx ^ K * qD r ∈ _
    have hr : r ∈ Algebra.adjoin k ({rx, ry, rz, rt} : Set R) := hgen.symm ▸ Algebra.mem_top
    induction hr using Algebra.adjoin_induction with
    | mem u hu =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with h | h | h | h
      · rw [h]; exact ⟨0, 1, Submodule.subset_span ⟨1, 0, 0, by omega, by omega, by omega, by simp [dx]⟩⟩
      · rw [h]; refine ⟨2, BG, ?_⟩
        have hrelD : dx ^ 2 * dy = MvPolynomial.aeval ![dz, dt] G0 := by
          have := congrArg qD hrel
          rw [map_mul, map_pow, hq_aeval] at this
          exact this
        rw [show qD ry = dy from rfl, hrelD]
        exact hBG
      · rw [h]; exact ⟨0, 1, by simpa [dz] using hdz_mem⟩
      · rw [h]; exact ⟨0, 1, by simpa [dt] using hdt_mem⟩
    | algebraMap c =>
      refine ⟨0, 0, ?_⟩
      rw [pow_zero, one_mul, qD.commutes, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, by simp⟩)
    | add u v _ _ ihu ihv =>
      obtain ⟨K₁, B₁, h₁⟩ := ihu; obtain ⟨K₂, B₂, h₂⟩ := ihv
      refine ⟨max K₁ K₂, max B₁ B₂ + max K₁ K₂, ?_⟩
      rw [map_add, mul_add]
      have hxpow : ∀ n : ℕ, dx ^ n ∈ Submodule.span k
          { x : D | ∃ α β γ : ℕ, α ≤ n ∧ β ≤ n ∧ γ ≤ n ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } :=
        fun n ↦ Submodule.subset_span ⟨n, 0, 0, le_rfl, Nat.zero_le n, Nat.zero_le n, by simp⟩
      have h1' : dx ^ max K₁ K₂ * qD u ∈ Submodule.span k
          { x : D | ∃ α β γ : ℕ, α ≤ max B₁ B₂ + max K₁ K₂ ∧ β ≤ max B₁ B₂ + max K₁ K₂ ∧
            γ ≤ max B₁ B₂ + max K₁ K₂ ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } := by
        have : dx ^ max K₁ K₂ * qD u = dx ^ (max K₁ K₂ - K₁) * (dx ^ K₁ * qD u) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_left _ _)]
        rw [this]
        have hm := hspan_mul (max K₁ K₂ - K₁) B₁ _ _ (hxpow _) h₁
        exact hspan_mono (by omega) hm
      have h2' : dx ^ max K₁ K₂ * qD v ∈ Submodule.span k
          { x : D | ∃ α β γ : ℕ, α ≤ max B₁ B₂ + max K₁ K₂ ∧ β ≤ max B₁ B₂ + max K₁ K₂ ∧
            γ ≤ max B₁ B₂ + max K₁ K₂ ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } := by
        have : dx ^ max K₁ K₂ * qD v = dx ^ (max K₁ K₂ - K₂) * (dx ^ K₂ * qD v) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_right _ _)]
        rw [this]
        have hm := hspan_mul (max K₁ K₂ - K₂) B₂ _ _ (hxpow _) h₂
        exact hspan_mono (by omega) hm
      exact Submodule.add_mem _ h1' h2'
    | mul u v _ _ ihu ihv =>
      obtain ⟨K₁, B₁, h₁⟩ := ihu; obtain ⟨K₂, B₂, h₂⟩ := ihv
      refine ⟨K₁ + K₂, B₁ + B₂, ?_⟩
      rw [map_mul, show dx ^ (K₁ + K₂) * (qD u * qD v) = (dx ^ K₁ * qD u) * (dx ^ K₂ * qD v) by
        rw [pow_add]; ring]
      exact hspan_mul B₁ B₂ _ _ h₁ h₂
  -- Clear `dy`, `s`, `a_num`, `a_den` simultaneously with a single `K₀` and `B₀`
  obtain ⟨Ky, By, hKy⟩ := hclear_D dy
  obtain ⟨Ks, Bs, hKs⟩ := hclear_D s
  obtain ⟨Kn, Bn, hKn⟩ := hclear_D a_num
  obtain ⟨Kd, Bd, hKd⟩ := hclear_D a_den
  set K₀ := max (max Ky Ks) (max Kn Kd)
  set B₀ := max (max By Bs) (max Bn Bd) + K₀
  have hspan_mul_gen : ∀ (B₁ B₂ : ℕ) (x₁ x₂ : D),
      x₁ ∈ Submodule.span k { x : D | ∃ α β γ : ℕ, α ≤ B₁ ∧ β ≤ B₁ ∧ γ ≤ B₁ ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } →
      x₂ ∈ Submodule.span k { x : D | ∃ α β γ : ℕ, α ≤ B₂ ∧ β ≤ B₂ ∧ γ ≤ B₂ ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } →
      x₁ * x₂ ∈ Submodule.span k
        { x : D | ∃ α β γ : ℕ, α ≤ B₁ + B₂ ∧ β ≤ B₁ + B₂ ∧ γ ≤ B₁ + B₂ ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } := by
    intro B₁ B₂ x₁ x₂ hx₁ hx₂
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx₁
    · rintro y₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx₂
      · rintro y₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, rfl⟩
        refine Submodule.subset_span ⟨α₁ + α₂, β₁ + β₂, γ₁ + γ₂, by omega, by omega, by omega, ?_⟩
        rw [pow_add, pow_add, pow_add]; ring
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro u v _ _ ihu ihv; rw [mul_add]; exact Submodule.add_mem _ ihu ihv
      · intro c u _ ihu; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ihu
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro u v _ _ ihu ihv; rw [add_mul]; exact Submodule.add_mem _ ihu ihv
    · intro c u _ ihu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ihu
  have hlift : ∀ (d : D) (Kd' Bd' : ℕ), Kd' ≤ K₀ → Bd' + K₀ ≤ B₀ →
      dx ^ Kd' * d ∈ Submodule.span k
        { x : D | ∃ α β γ : ℕ, α ≤ Bd' ∧ β ≤ Bd' ∧ γ ≤ Bd' ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } →
      dx ^ K₀ * d ∈ Submodule.span k
        { x : D | ∃ α β γ : ℕ, α ≤ B₀ ∧ β ≤ B₀ ∧ γ ≤ B₀ ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } := by
    intro d Kd' Bd' hK hB hd
    have heq : dx ^ K₀ * d = dx ^ (K₀ - Kd') * (dx ^ Kd' * d) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hK]
    rw [heq]
    have hx : dx ^ (K₀ - Kd') ∈ Submodule.span k
        { x : D | ∃ α β γ : ℕ, α ≤ K₀ - Kd' ∧ β ≤ K₀ - Kd' ∧ γ ≤ K₀ - Kd' ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } :=
      Submodule.subset_span ⟨K₀ - Kd', 0, 0, le_rfl, Nat.zero_le _, Nat.zero_le _, by simp⟩
    have hm := hspan_mul_gen (K₀ - Kd') Bd' _ _ hx hd
    refine Submodule.span_mono ?_ hm
    rintro x ⟨α, β, γ, hα, hβ, hγ, rfl⟩
    exact ⟨α, β, γ, by omega, by omega, by omega, rfl⟩
  have hdy_B0 : dx ^ K₀ * dy ∈ Submodule.span k
      { x : D | ∃ α β γ : ℕ, α ≤ B₀ ∧ β ≤ B₀ ∧ γ ≤ B₀ ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } :=
    hlift dy Ky By (le_trans (le_max_left _ _) (le_max_left _ _)) (by omega) hKy
  have hs_B0 : dx ^ K₀ * s ∈ Submodule.span k
      { x : D | ∃ α β γ : ℕ, α ≤ B₀ ∧ β ≤ B₀ ∧ γ ≤ B₀ ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } :=
    hlift s Ks Bs (le_trans (le_max_right _ _) (le_max_left _ _)) (by omega) hKs
  have han_B0 : dx ^ K₀ * a_num ∈ Submodule.span k
      { x : D | ∃ α β γ : ℕ, α ≤ B₀ ∧ β ≤ B₀ ∧ γ ≤ B₀ ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } :=
    hlift a_num Kn Bn (le_trans (le_max_left _ _) (le_max_right _ _)) (by omega) hKn
  have had_B0 : dx ^ K₀ * a_den ∈ Submodule.span k
      { x : D | ∃ α β γ : ℕ, α ≤ B₀ ∧ β ≤ B₀ ∧ γ ≤ B₀ ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } :=
    hlift a_den Kd Bd (le_trans (le_max_right _ _) (le_max_right _ _)) (by omega) hKd
  have hpow_B0 : ∀ (u : D),
      u ∈ Submodule.span k { x : D | ∃ α β γ : ℕ, α ≤ B₀ ∧ β ≤ B₀ ∧ γ ≤ B₀ ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } →
      ∀ m : ℕ, u ^ m ∈ Submodule.span k
        { x : D | ∃ α β γ : ℕ, α ≤ m * B₀ ∧ β ≤ m * B₀ ∧ γ ≤ m * B₀ ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } := by
    intro u hu m
    induction m with
    | zero => exact Submodule.subset_span ⟨0, 0, 0, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by simp⟩
    | succ m ih =>
      rw [pow_succ]
      have hm := hspan_mul_gen (m * B₀) B₀ _ _ ih hu
      have heq : m * B₀ + B₀ = (m + 1) * B₀ := by ring
      rwa [heq] at hm
  -- Use `not_algIndep_three_of_subspace_bound` on `ι dy, ι s, aF` in `F = FractionRing D`!
  have hι_smul : ∀ (c : k) (d : D), ι (c • d) = c • ι d := fun c d ↦ by
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply k D F]
  let D0 : ℕ := 4 * B₀ + 2 * K₀ + 1
  let C₁ : ℕ := d₀ * (D0 + 1) * (D0 * (Ef + 1) + 1)
  have halg_dep : ∃ P : MvPolynomial (Fin 3) k, P ≠ 0 ∧ MvPolynomial.aeval ![ι dy, ι s, aF] P = 0 := by
    refine not_algIndep_three_of_subspace_bound (k := k) (E := F) (ι dy) (ι s) aF C₁ C₁ fun M ↦ ?_
    set N := 3 * M * B₀ + M * (2 * B₀ + K₀)
    -- Wait: let's compute the exact `B` bound cleanly!
    -- For `i, j, l < M`: multiply `(ι dy)^i * (ι s)^j * aF^l` by `ι (Lf ^ (4 * M * B₀) * (dx ^ K₀) ^ (3 * M) * a_den ^ M)`!
    -- Wait: `(dx^K₀)^(3M) * a_den^M * (dy^i * s^j * (a_num/a_den)^l)`:
    -- `= (dx^K₀ * dy)^i * (dx^K₀ * s)^j * (dx^K₀ * a_num)^l * (dx^K₀ * a_den)^(M - l) * (dx^K₀)^(2*M - i - j)`!
    set S_exp : ℕ := 3 * M * B₀ + 2 * M * K₀
    let den : D := Lf ^ S_exp * (dx ^ K₀) ^ (3 * M) * a_den ^ M
    have hden_ne : ι den ≠ 0 :=
      hι_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hLf_ne) (pow_ne_zero _ (pow_ne_zero _ hdx_ne)))
        (pow_ne_zero _ ha_den_ne))
    let A1 := S_exp + 1
    let A2 := d₀
    let A3 := S_exp * (Ef + 1) + 1
    let idx := Fin A1 × Fin A2 × Fin A3
    let v : Fin (Fintype.card idx) → F := fun t ↦
      let q := (Fintype.equivFin idx).symm t
      (ι den)⁻¹ * ι (dx ^ q.1.1 * w₀ ^ q.2.1.1 * w₁ ^ q.2.2.1)
    refine ⟨Fintype.card idx, v, ?_, fun i j l ↦ ?_⟩
    · have hcard : Fintype.card idx = A1 * (A2 * A3) := by
        simp [idx, Fintype.card_prod]
      rw [hcard]
      have hS_le : S_exp ≤ D0 * M := by
        simp only [S_exp, D0]; nlinarith
      have hA1 : A1 ≤ (D0 + 1) * (M + 1) := by
        simp only [A1]; nlinarith
      have hA3 : A3 ≤ (D0 * (Ef + 1) + 1) * (M + 1) := by
        simp only [A3]; nlinarith
      by_cases hM : M = 0
      · subst hM
        simp only [S_exp, A1, A2, A3, C₁, D0, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul,
          add_zero, zero_add, one_mul, mul_one]
        calc d₀ = d₀ * 1 := (mul_one d₀).symm
          _ ≤ d₀ * ((4 * B₀ + 2 * K₀ + 1 + 1) * ((4 * B₀ + 2 * K₀ + 1) * (Ef + 1) + 1)) :=
              Nat.mul_le_mul_left d₀ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
          _ = d₀ * (4 * B₀ + 2 * K₀ + 1 + 1) * ((4 * B₀ + 2 * K₀ + 1) * (Ef + 1) + 1) := by ring
      · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
        have hA1' : A1 ≤ (D0 + 1) * M := by simp only [A1]; nlinarith
        have hA3' : A3 ≤ (D0 * (Ef + 1) + 1) * M := by simp only [A3]; nlinarith
        have hprod : A1 * (A2 * A3) ≤ (D0 + 1) * M * (d₀ * ((D0 * (Ef + 1) + 1) * M)) :=
          Nat.mul_le_mul hA1' (Nat.mul_le_mul_left d₀ hA3')
        have heq : (D0 + 1) * M * (d₀ * ((D0 * (Ef + 1) + 1) * M)) = C₁ * M ^ 2 := by
          simp only [C₁]; ring
        linarith
    · -- Show `ι dy ^ i * ι s ^ j * aF ^ l ∈ Submodule.span k (Set.range v)`
      have hnum_eq : ι den * (ι dy ^ i.1 * ι s ^ j.1 * aF ^ l.1) =
          ι (Lf ^ S_exp *
            ((dx ^ K₀ * dy) ^ i.1 * (dx ^ K₀ * s) ^ j.1 * (dx ^ K₀ * a_num) ^ l.1 *
              (dx ^ K₀ * a_den) ^ (M - l.1) * dx ^ (K₀ * (2 * M - i.1 - j.1)))) := by
        have hil : i.1 < M := i.2; have hjl : j.1 < M := j.2; have hll : l.1 < M := l.2
        have hsum_K : K₀ * i.1 + K₀ * j.1 + K₀ * l.1 + K₀ * (M - l.1) + K₀ * (2 * M - i.1 - j.1) =
            K₀ * (3 * M) := by
          have : i.1 + j.1 + l.1 + (M - l.1) + (2 * M - i.1 - j.1) = 3 * M := by omega
          calc K₀ * i.1 + K₀ * j.1 + K₀ * l.1 + K₀ * (M - l.1) + K₀ * (2 * M - i.1 - j.1)
              = K₀ * (i.1 + j.1 + l.1 + (M - l.1) + (2 * M - i.1 - j.1)) := by ring
            _ = K₀ * (3 * M) := by rw [this]
        rw [haF_eq, div_pow]
        simp only [den, map_mul, map_pow]
        have had_ne : ι a_den ^ l.1 ≠ 0 := pow_ne_zero _ (hι_ne ha_den_ne)
        have had_split : ι a_den ^ M = ι a_den ^ (M - l.1) * ι a_den ^ l.1 := by
          rw [← pow_add, Nat.sub_add_cancel (le_of_lt hll)]
        have hdx_split : (ι dx ^ K₀) ^ (3 * M) =
            (ι dx ^ K₀) ^ i.1 * (ι dx ^ K₀) ^ j.1 * (ι dx ^ K₀) ^ l.1 *
            (ι dx ^ K₀) ^ (M - l.1) * ι dx ^ (K₀ * (2 * M - i.1 - j.1)) := by
          simp only [← pow_mul, ← pow_add]
          rw [hsum_K]
        rw [had_split, hdx_split]
        have hcancel : ι a_den ^ (M - l.1) * ι a_den ^ l.1 * (ι a_num ^ l.1 / ι a_den ^ l.1) =
            ι a_den ^ (M - l.1) * ι a_num ^ l.1 := by
          rw [mul_assoc, mul_div_cancel₀ _ had_ne]
        calc ι Lf ^ S_exp *
              ((ι dx ^ K₀) ^ i.1 * (ι dx ^ K₀) ^ j.1 * (ι dx ^ K₀) ^ l.1 *
                (ι dx ^ K₀) ^ (M - l.1) * ι dx ^ (K₀ * (2 * M - i.1 - j.1))) *
              (ι a_den ^ (M - l.1) * ι a_den ^ l.1) *
              (ι dy ^ i.1 * ι s ^ j.1 * (ι a_num ^ l.1 / ι a_den ^ l.1))
            = ι Lf ^ S_exp *
              ((ι dx ^ K₀) ^ i.1 * (ι dx ^ K₀) ^ j.1 * (ι dx ^ K₀) ^ l.1 *
                (ι dx ^ K₀) ^ (M - l.1) * ι dx ^ (K₀ * (2 * M - i.1 - j.1))) *
              (ι dy ^ i.1 * ι s ^ j.1) *
              (ι a_den ^ (M - l.1) * ι a_den ^ l.1 * (ι a_num ^ l.1 / ι a_den ^ l.1)) := by ring
          _ = ι Lf ^ S_exp *
              ((ι dx ^ K₀) ^ i.1 * (ι dx ^ K₀) ^ j.1 * (ι dx ^ K₀) ^ l.1 *
                (ι dx ^ K₀) ^ (M - l.1) * ι dx ^ (K₀ * (2 * M - i.1 - j.1))) *
              (ι dy ^ i.1 * ι s ^ j.1) *
              (ι a_den ^ (M - l.1) * ι a_num ^ l.1) := by rw [hcancel]
          _ = ι Lf ^ S_exp *
              ((ι dx ^ K₀ * ι dy) ^ i.1 * (ι dx ^ K₀ * ι s) ^ j.1 *
                (ι dx ^ K₀ * ι a_num) ^ l.1 * (ι dx ^ K₀ * ι a_den) ^ (M - l.1) *
                ι dx ^ (K₀ * (2 * M - i.1 - j.1))) := by
              simp only [mul_pow]; ring
      -- Show the inner `D`-element lies in `span { dx^α * w₀^β * w₁^γ | α, β, γ ≤ S_exp }`
      have hinner : (dx ^ K₀ * dy) ^ i.1 * (dx ^ K₀ * s) ^ j.1 * (dx ^ K₀ * a_num) ^ l.1 *
          (dx ^ K₀ * a_den) ^ (M - l.1) * dx ^ (K₀ * (2 * M - i.1 - j.1)) ∈
          Submodule.span k
            { x : D | ∃ α β γ : ℕ, α ≤ S_exp ∧ β ≤ S_exp ∧ γ ≤ S_exp ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } := by
        have h1 := hpow_B0 _ hdy_B0 i.1
        have h2 := hpow_B0 _ hs_B0 j.1
        have h3 := hpow_B0 _ han_B0 l.1
        have h4 := hpow_B0 _ had_B0 (M - l.1)
        have h5 : dx ^ (K₀ * (2 * M - i.1 - j.1)) ∈ Submodule.span k
            { x : D | ∃ α β γ : ℕ, α ≤ K₀ * (2 * M - i.1 - j.1) ∧ β ≤ K₀ * (2 * M - i.1 - j.1) ∧
              γ ≤ K₀ * (2 * M - i.1 - j.1) ∧ x = dx ^ α * w₀ ^ β * w₁ ^ γ } :=
          Submodule.subset_span ⟨K₀ * (2 * M - i.1 - j.1), 0, 0, le_rfl, Nat.zero_le _, Nat.zero_le _, by simp⟩
        have h12 := hspan_mul_gen _ _ _ _ h1 h2
        have h123 := hspan_mul_gen _ _ _ _ h12 h3
        have h1234 := hspan_mul_gen _ _ _ _ h123 h4
        have h12345 := hspan_mul_gen _ _ _ _ h1234 h5
        refine Submodule.span_mono ?_ h12345
        rintro x ⟨α, β, γ, hα, hβ, hγ, rfl⟩
        have hle_sum : i.1 * B₀ + j.1 * B₀ + l.1 * B₀ + (M - l.1) * B₀ + K₀ * (2 * M - i.1 - j.1) ≤ S_exp := by
          have hil : i.1 < M := i.2; have hjl : j.1 < M := j.2; have hll : l.1 < M := l.2
          have h1' : l.1 * B₀ + (M - l.1) * B₀ = M * B₀ := by
            rw [← add_mul, Nat.add_sub_of_le (le_of_lt hll)]
          have h2' : i.1 * B₀ ≤ M * B₀ := Nat.mul_le_mul_right B₀ (le_of_lt hil)
          have h3' : j.1 * B₀ ≤ M * B₀ := Nat.mul_le_mul_right B₀ (le_of_lt hjl)
          have h4' : K₀ * (2 * M - i.1 - j.1) ≤ 2 * M * K₀ := by
            calc K₀ * (2 * M - i.1 - j.1) ≤ K₀ * (2 * M) := Nat.mul_le_mul_left K₀ (by omega)
              _ = 2 * M * K₀ := by ring
          simp only [S_exp]
          have h3M : 3 * M * B₀ = M * B₀ + M * B₀ + M * B₀ := by ring
          omega
        exact ⟨α, β, γ, le_trans hα hle_sum, le_trans hβ hle_sum, le_trans hγ hle_sum, rfl⟩
      -- Multiply by `Lf ^ S_exp` and reduce `w₀^β` via `quot_w0_power_span`!
      have hreduced : Lf ^ S_exp *
          ((dx ^ K₀ * dy) ^ i.1 * (dx ^ K₀ * s) ^ j.1 * (dx ^ K₀ * a_num) ^ l.1 *
            (dx ^ K₀ * a_den) ^ (M - l.1) * dx ^ (K₀ * (2 * M - i.1 - j.1))) ∈
          Submodule.span k
            { x : D | ∃ α r γ : ℕ, α < A1 ∧ r < A2 ∧ γ < A3 ∧ x = dx ^ α * w₀ ^ r * w₁ ^ γ } := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hinner
        · rintro x ⟨α, β, γ, hα, hβ, hγ, rfl⟩
          have hred := quot_w0_power_span w₀ w₁ hd₀_pos g hrel_w S_exp β hβ
          have heq_mul : Lf ^ S_exp * (dx ^ α * w₀ ^ β * w₁ ^ γ) =
              (dx ^ α * w₁ ^ γ) * (Lf ^ S_exp * w₀ ^ β) := by ring
          rw [heq_mul]
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hred
          · rintro y ⟨r, b, hr, hb, rfl⟩
            refine Submodule.subset_span ⟨α, r, γ + b, by omega, hr, ?_, by rw [pow_add]; ring⟩
            simp only [A3]; nlinarith
          · rw [mul_zero]; exact Submodule.zero_mem _
          · intro u v _ _ ihu ihv; rw [mul_add]; exact Submodule.add_mem _ ihu ihv
          · intro c u _ ihu; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ihu
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro u v _ _ ihu ihv; rw [mul_add]; exact Submodule.add_mem _ ihu ihv
        · intro c u _ ihu; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ihu
      -- Map to `F` and multiply by `(ι den)⁻¹`!
      have hfin : ι dy ^ i.1 * ι s ^ j.1 * aF ^ l.1 =
          (ι den)⁻¹ * ι (Lf ^ S_exp *
            ((dx ^ K₀ * dy) ^ i.1 * (dx ^ K₀ * s) ^ j.1 * (dx ^ K₀ * a_num) ^ l.1 *
              (dx ^ K₀ * a_den) ^ (M - l.1) * dx ^ (K₀ * (2 * M - i.1 - j.1)))) := by
        rw [← hnum_eq, ← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
      rw [hfin]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hreduced
      · rintro x ⟨α, r, γ, hα, hr, hγ, rfl⟩
        refine Submodule.subset_span ⟨Fintype.equivFin idx (⟨α, hα⟩, ⟨r, hr⟩, ⟨γ, hγ⟩), ?_⟩
        simp [v]
      · rw [map_zero, mul_zero]; exact Submodule.zero_mem _
      · intro u v _ _ ihu ihv; rw [map_add, mul_add]; exact Submodule.add_mem _ ihu ihv
      · intro c u _ ihu; rw [hι_smul, mul_smul_comm]; exact Submodule.smul_mem _ _ ihu
  -- Extract a nonzero `R ∈ Poly2 k` with `aeval ![dy, s] R = 0` by slicing `P` in variable `2`!
  obtain ⟨P, hP_ne, hP_zero⟩ := halg_dep
  let slice2 (m : ℕ) : Poly2 k :=
    ∑ e ∈ P.support.filter fun e ↦ e 2 = m,
      MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) (P.coeff e)
  have hP_eval_split : MvPolynomial.aeval ![ι dy, ι s, aF] P =
      ∑ m ∈ Finset.range (P.totalDegree + 1),
        MvPolynomial.aeval ![ι dy, ι s] (slice2 m) * aF ^ m := by
    have hP_sum : P = ∑ e ∈ P.support, MvPolynomial.monomial e (P.coeff e) :=
      MvPolynomial.as_sum P
    conv_lhs => rw [hP_sum, map_sum]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := P.support)
      (t := Finset.range (P.totalDegree + 1)) (g := fun e : Fin 3 →₀ ℕ ↦ e 2)
      (f := fun e ↦ MvPolynomial.aeval ![ι dy, ι s, aF] (MvPolynomial.monomial e (P.coeff e)))
      (fun e he ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        have h1 : e 2 ≤ ∑ i : Fin 3, e i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 2)
        have h2 : ∑ i : Fin 3, e i ≤ P.totalDegree := by
          simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree he
        exact le_trans h1 h2)))
    rw [← hfib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [slice2]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he2 : e 2 = m := (Finset.mem_filter.mp he).2
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_three, Fin.prod_univ_two]
    have hm0 : ![ι dy, ι s, aF] 0 = ι dy := rfl
    have hm1 : ![ι dy, ι s, aF] 1 = ι s := rfl
    have hm2 : ![ι dy, ι s, aF] 2 = aF := rfl
    have hn0 : ![ι dy, ι s] 0 = ι dy := rfl
    have hn1 : ![ι dy, ι s] 1 = ι s := rfl
    rw [hm0, hm1, hm2, hn0, hn1, he2]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add]
    ring
  -- Show each `MvPolynomial.aeval ![ι dy, ι s] (slice2 m)` lies in `K_D`
  have hmem_KD : ∀ Q : Poly2 k, MvPolynomial.aeval ![ι dy, ι s] Q ∈ K_D := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C]
      refine (hK_mem _).mpr ⟨algebraMap k D c, 1,
        by change ψ (algebraMap k D c) = Polynomial.C (algebraMap k D c); exact ψ.commutes c,
        (expInvariants ψ).one_mem, one_ne_zero,
        by rw [map_one, div_one, ← IsScalarTower.algebraMap_apply k D F]⟩
    | add u v hu hv => rw [map_add]; exact K_D.add_mem hu hv
    | mul_X u i hu =>
      rw [map_mul, MvPolynomial.aeval_X]
      refine K_D.mul_mem hu ?_
      fin_cases i
      · exact (hK_mem _).mpr ⟨dy, 1, hqy_inv, (expInvariants ψ).one_mem, one_ne_zero, by simp [ι, F]⟩
      · exact (hK_mem _).mpr ⟨s, 1, hs_inv, (expInvariants ψ).one_mem, one_ne_zero, by simp [ι, F]⟩
  let Qpoly : K_D[X] := ∑ m ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C ⟨MvPolynomial.aeval ![ι dy, ι s] (slice2 m), hmem_KD (slice2 m)⟩ * Polynomial.X ^ m
  have heQ : e Qpoly = 0 := by
    apply Subtype.ext
    change (D_S.val (e Qpoly)) = 0
    simp only [Qpoly, map_sum, map_mul, map_pow, ← Polynomial.algebraMap_eq, e.commutes]
    exact hP_eval_split.symm.trans hP_zero
  have hQpoly0 : Qpoly = 0 := e.injective (by rw [heQ, map_zero])
  obtain ⟨e₀, he₀_sup⟩ := MvPolynomial.support_nonempty.mpr hP_ne
  set m₀ := e₀ 2
  have hm₀_lt : m₀ < P.totalDegree + 1 := Nat.lt_succ_of_le (by
    have h1 : e₀ 2 ≤ ∑ i : Fin 3, e₀ i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 2)
    have h2 : ∑ i : Fin 3, e₀ i ≤ P.totalDegree := by
      simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree he₀_sup
    exact le_trans h1 h2)
  have hslice_ne : slice2 m₀ ≠ 0 := by
    intro h0
    set f₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (e₀ 0) + Finsupp.single 1 (e₀ 1)
    have hc := congrArg (fun Q : Poly2 k ↦ Q.coeff f₀) h0
    simp only [slice2, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    rw [Finset.sum_eq_single e₀] at hc
    · simp only [f₀, ↓reduceIte] at hc
      exact MvPolynomial.mem_support_iff.mp he₀_sup hc
    · intro e he hee₀
      have he2 : e 2 = m₀ := (Finset.mem_filter.mp he).2
      refine ite_eq_right_iff.mpr fun heq ↦ absurd ?_ hee₀
      ext i; fin_cases i
      · have := congrArg (fun u ↦ u 0) heq; simpa [f₀] using this
      · have := congrArg (fun u ↦ u 1) heq; simpa [f₀] using this
      · exact he2
    · intro h; exact absurd ((Finset.mem_filter (p := fun e ↦ e 2 = m₀)).mpr ⟨he₀_sup, rfl⟩) h
  have hslice_zero : MvPolynomial.aeval ![dy, s] (slice2 m₀) = 0 := by
    have hc := congrArg (fun Q : K_D[X] ↦ (Q.coeff m₀).1) hQpoly0
    simp only [Qpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single m₀] at hc
    · simp only [↓reduceIte] at hc
      have hι_eval : ∀ Q : Poly2 k, ι (MvPolynomial.aeval ![dy, s] Q) = MvPolynomial.aeval ![ι dy, ι s] Q := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C c => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply k D F]
        | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
        | mul_X u i hu => rw [map_mul, map_mul, map_mul, hu]; fin_cases i <;> simp
      exact hι_inj (by rw [hι_eval, map_zero]; exact hc)
    · intro m _ hmm₀; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hmm₀
    · intro h; exact absurd (Finset.mem_range.mpr hm₀_lt) h
  -- Now slice `R := slice2 m₀ ∈ Poly2 k` by variable `1` and cancel `s ^ m_min`!
  set R2 : Poly2 k := slice2 m₀
  have hR2_sup : R2.support.Nonempty := MvPolynomial.support_nonempty.mpr hslice_ne
  set m_min := (R2.support.image fun e ↦ e 1).min' (hR2_sup.image _)
  set m_max := (R2.support.image fun e ↦ e 1).max' (hR2_sup.image _)
  have hm_le : m_min ≤ m_max := Finset.min'_le _ _ (Finset.max'_mem _ (hR2_sup.image _))
  let slice1 (n : ℕ) : k[X] :=
    ∑ e ∈ R2.support.filter fun e ↦ e 1 = n, Polynomial.monomial (e 0) (R2.coeff e)
  have hR2_split : MvPolynomial.aeval ![dy, s] R2 =
      s ^ m_min * ∑ i : Fin (m_max - m_min + 1),
        Polynomial.aeval dy (slice1 (m_min + i.1)) * s ^ i.1 := by
    have hR2_sum : R2 = ∑ e ∈ R2.support, MvPolynomial.monomial e (R2.coeff e) :=
      MvPolynomial.as_sum R2
    conv_lhs => rw [hR2_sum, map_sum]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := R2.support)
      (t := Finset.image (fun i : Fin (m_max - m_min + 1) ↦ m_min + i.1) Finset.univ)
      (g := fun e : Fin 2 →₀ ℕ ↦ e 1)
      (f := fun e ↦ MvPolynomial.aeval ![dy, s] (MvPolynomial.monomial e (R2.coeff e)))
      (fun e he ↦ by
        have hlo : m_min ≤ e 1 := Finset.min'_le _ _ (Finset.mem_image_of_mem (fun e : Fin 2 →₀ ℕ ↦ e 1) he)
        have hhi : e 1 ≤ m_max := Finset.le_max' _ _ (Finset.mem_image_of_mem (fun e : Fin 2 →₀ ℕ ↦ e 1) he)
        exact Finset.mem_image.mpr ⟨⟨e 1 - m_min, by omega⟩, Finset.mem_univ _, Nat.add_sub_of_le hlo⟩)
    rw [← hfib, Finset.sum_image (fun a _ b _ h ↦ Fin.ext (by omega)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [slice1]
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he1 : e 1 = m_min + i.1 := (Finset.mem_filter.mp he).2
    rw [MvPolynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    have h0 : ![dy, s] 0 = dy := rfl
    have h1 : ![dy, s] 1 = s := rfl
    rw [h0, h1, he1, pow_add]
    ring
  rw [hR2_split] at hslice_zero
  have hsum_zero : ∑ i : Fin (m_max - m_min + 1),
      Polynomial.aeval dy (slice1 (m_min + i.1)) * s ^ i.1 = 0 :=
    (mul_eq_zero.mp hslice_zero).resolve_left (pow_ne_zero m_min hs_ne)
  have hc0_ne : slice1 (m_min + (0 : Fin (m_max - m_min + 1)).1) ≠ 0 := by
    obtain ⟨e₁, he₁_sup, he₁_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hR2_sup.image fun e ↦ e 1))
    intro h0
    have hc := congrArg (fun P : k[X] ↦ P.coeff (e₁ 0)) h0
    simp only [slice1, Fin.val_zero, add_zero, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single e₁] at hc
    · simp only [↓reduceIte] at hc
      exact MvPolynomial.mem_support_iff.mp he₁_sup hc
    · intro e he hee₁
      have he1 : e 1 = m_min := (Finset.mem_filter.mp he).2
      refine ite_eq_right_iff.mpr fun heq ↦ absurd ?_ hee₁
      ext j; fin_cases j
      · exact heq
      · exact he1.trans he₁_eq.symm
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨he₁_sup, he₁_eq⟩) h
  exact ⟨m_max - m_min, fun i ↦ slice1 (m_min + i.1), hc0_ne, hsum_zero⟩

/-- **Subcase IIa Contradiction**: On a 4-generated domain `R` with prime `cf = f(rz, rt)` and
transcendental `ry` mod `cf`, if `R` admits a surjective `Dual3`-quotient killing `cf`, then there
is NO nontrivial exponential map on `R` fixing both `ry` and `cf`. -/
private theorem subcase_IIa_contradiction {k R : Type*} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    {rx ry rz rt cf : R} {G0 f : Poly2 k}
    (hgen : Algebra.adjoin k ({rx, ry, rz, rt} : Set R) = ⊤)
    (hrel : rx ^ 2 * ry = MvPolynomial.aeval ![rz, rt] G0)
    (hf_prime : Prime f)
    (hcf_eq : cf = MvPolynomial.aeval ![rz, rt] f)
    (hcf_prime : Prime cf)
    (hvf_bnd : ∀ c : R, c ≠ 0 → ∃ M : ℕ, ∀ m : ℕ, cf ^ m ∣ c → m ≤ M)
    (hf_inj : ∀ q : Poly2 k, cf ∣ MvPolynomial.aeval ![rz, rt] q → f ∣ q)
    (hqx_ne : ¬ cf ∣ rx)
    (hy_trans : ∀ q : k[X], cf ∣ Polynomial.aeval ry q → q = 0)
    (γ δ : k) (hγδ : γ ≠ 0 ∨ δ ≠ 0)
    (πR : R →ₐ[k] Dual3 (FractionRing k[X]))
    (hπx : πR rx = ⟨0, 1, 0⟩)
    (hπy : πR ry = ⟨algebraMap k[X] (FractionRing k[X]) Polynomial.X, 0, 0⟩)
    (hπz : πR rz = ⟨0, 0, algebraMap k (FractionRing k[X]) γ⟩)
    (hπt : πR rt = ⟨0, 0, algebraMap k (FractionRing k[X]) δ⟩)
    (hπcf : πR cf = 0)
    {φ : R →ₐ[k] R[X]} (hφ : IsExpMap k R φ) (hnt : IsNontrivialExpMap φ)
    (hry : ry ∈ expInvariants φ) (hcf : cf ∈ expInvariants φ) :
    False := by
  classical
  let D := R ⧸ Ideal.span ({cf} : Set R)
  let qD : R →ₐ[k] D := Ideal.Quotient.mkₐ k (Ideal.span ({cf} : Set R))
  obtain ⟨hD_dom, ψ, hψ_exp, hψ_nt, hqy_inv⟩ :=
    f_adic_initial_expMap hgen hcf_prime hvf_bnd hφ hnt hry hcf
  have : IsDomain D := hD_dom
  let F := FractionRing D
  let ι : D →+* F := algebraMap D F
  have hι_inj : Function.Injective ι := IsFractionRing.injective D F
  have hι_ne : ∀ {d : D}, d ≠ 0 → ι d ≠ 0 := fun hd h ↦ hd (hι_inj (by simpa using h))
  obtain ⟨K_D, D_S, hK_mem, hD_mem, ⟨e⟩⟩ := expMap_localize_miyanishi (R := D) (p := p) hψ_exp hψ_nt
  let dy : D := qD ry
  have hqD_zero_iff : ∀ c : R, qD c = 0 ↔ cf ∣ c := fun c ↦ by
    change Ideal.Quotient.mk (Ideal.span ({cf} : Set R)) c = 0 ↔ cf ∣ c
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hdy_trans : ∀ q : k[X], Polynomial.aeval dy q = 0 → q = 0 := fun q hq ↦ by
    apply hy_trans q
    rw [← hqD_zero_iff]
    have hcomm : ∀ r : k[X], qD (Polynomial.aeval ry r) = Polynomial.aeval dy r := fun r ↦ by
      induction r using Polynomial.induction_on' with
      | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, map_mul, map_pow, qD.commutes, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X]
    rw [hcomm q]; exact hq
  -- Every `x ∈ D_S` can be written with denominator `Polynomial.aeval dy q` (`q ≠ 0`)!
  have hDS_denom : ∀ x : D_S, ∃ (r : D) (q : k[X]), q ≠ 0 ∧ x.1 = ι r / ι (Polynomial.aeval dy q) := by
    intro x
    obtain ⟨r, s, hs_inv, hs_ne, hx⟩ := (hD_mem x.1).mp x.2
    obtain ⟨m, c, hc0_ne, hsum⟩ :=
      quot_invariants_alg_over_y (p := p) hgen hrel hf_prime hcf_eq hf_inj hqx_ne hD_dom
        hψ_exp hψ_nt hqy_inv hs_inv hs_ne
    have hsplit : Polynomial.aeval dy (c 0) +
        s * ∑ i : Fin m, Polynomial.aeval dy (c i.succ) * s ^ i.1 = 0 := by
      rw [Fin.sum_univ_succ] at hsum
      rw [← hsum]
      congr 1
      · simp only [Fin.val_zero, pow_zero, mul_one]; rfl
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.val_succ, pow_succ']; simp only [dy, qD]; ring
    set t : D := - ∑ i : Fin m, Polynomial.aeval dy (c i.succ) * s ^ i.1
    have hst : s * t = Polynomial.aeval dy (c 0) := by
      have h1 : s * ∑ i : Fin m, Polynomial.aeval dy (c i.succ) * s ^ i.1 = -Polynomial.aeval dy (c 0) :=
        eq_neg_of_add_eq_zero_right hsplit
      change s * (- ∑ i : Fin m, Polynomial.aeval dy (c i.succ) * s ^ i.1) = Polynomial.aeval dy (c 0)
      rw [mul_neg, h1, neg_neg]
    have hc0D_ne : Polynomial.aeval dy (c 0) ≠ 0 := fun h0 ↦ hc0_ne (hdy_trans (c 0) h0)
    refine ⟨r * t, c 0, hc0_ne, ?_⟩
    rw [hx, ← hst, map_mul, map_mul, mul_div_mul_right _ _ (hι_ne (fun ht0 ↦ hc0D_ne (by rw [← hst, ht0, mul_zero])))]
  -- Lift `πR : R →ₐ[k] Dual3 L` to `πD : D →ₐ[k] Dual3 L`
  let L := FractionRing k[X]
  let πD : D →ₐ[k] Dual3 L := Ideal.Quotient.liftₐ (Ideal.span ({cf} : Set R)) πR (fun c hc ↦ by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hc
    rw [map_mul, hπcf, zero_mul])
  have hπD_qD : ∀ r : R, πD (qD r) = πR r := fun _ ↦ rfl
  have hπD_poly : ∀ q : k[X], πD (Polynomial.aeval dy q) = ⟨algebraMap k[X] L q, 0, 0⟩ := by
    intro q
    induction q using Polynomial.induction_on' with
    | add u v hu hv =>
      rw [map_add, map_add, hu, hv, map_add]
      ext <;> simp
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, map_mul, map_pow, πD.commutes, show πD dy = πR ry from rfl, hπy]
      have hpow : ∀ r : ℕ, (⟨algebraMap k[X] L Polynomial.X, 0, 0⟩ : Dual3 L) ^ r =
          ⟨algebraMap k[X] L (Polynomial.X ^ r), 0, 0⟩ := fun r ↦ by
        induction r with
        | zero => ext <;> simp
        | succ r ih =>
          rw [pow_succ, ih, pow_succ, map_mul]
          ext <;> simp
      rw [hpow n, map_mul]
      have hC : algebraMap k (Dual3 L) a = ⟨algebraMap k[X] L (Polynomial.C a), 0, 0⟩ := rfl
      rw [hC]; ext <;> simp
  have hπD_unit : ∀ q : k[X], q ≠ 0 → IsUnit (πD (Polynomial.aeval dy q)) := fun q hq ↦ by
    rw [hπD_poly q]
    apply dual3_unit_of_a0_ne_zero
    change algebraMap k[X] L q ≠ 0
    exact fun h0 ↦ hq (IsFractionRing.injective k[X] L (by simpa using h0))
  -- Extend `πD` to a ring hom `π : D_S →+* Dual3 L`
  let π_fun (x : D_S) : Dual3 L :=
    let r := Classical.choose (hDS_denom x)
    let q := Classical.choose (Classical.choose_spec (hDS_denom x))
    let hq := (Classical.choose_spec (Classical.choose_spec (hDS_denom x))).1
    πD r * (Classical.choose (isUnit_iff_exists_inv.mp (hπD_unit q hq)))
  have hπ_eq : ∀ (x : D_S) (r : D) (q : k[X]) (hq : q ≠ 0) (uinv : Dual3 L),
      x.1 = ι r / ι (Polynomial.aeval dy q) →
      πD (Polynomial.aeval dy q) * uinv = 1 →
      π_fun x = πD r * uinv := by
    intro x r q hq uinv hx huinv
    dsimp only [π_fun]
    set r' := Classical.choose (hDS_denom x)
    set q' := Classical.choose (Classical.choose_spec (hDS_denom x))
    have hspec := Classical.choose_spec (Classical.choose_spec (hDS_denom x))
    set uinv' := Classical.choose (isUnit_iff_exists_inv.mp (hπD_unit q' hspec.1))
    have huinv' : πD (Polynomial.aeval dy q') * uinv' = 1 :=
      Classical.choose_spec (isUnit_iff_exists_inv.mp (hπD_unit q' hspec.1))
    have hq_ne : Polynomial.aeval dy q ≠ 0 := fun h0 ↦ hq (hdy_trans q h0)
    have hq'_ne : Polynomial.aeval dy q' ≠ 0 := fun h0 ↦ hspec.1 (hdy_trans q' h0)
    have hcross_F : ι r' * ι (Polynomial.aeval dy q) = ι r * ι (Polynomial.aeval dy q') := by
      have hdiv : ι r' / ι (Polynomial.aeval dy q') = ι r / ι (Polynomial.aeval dy q) :=
        hspec.2.symm.trans hx
      exact (div_eq_div_iff (hι_ne hq'_ne) (hι_ne hq_ne)).mp hdiv
    have hcross_D : r' * Polynomial.aeval dy q = r * Polynomial.aeval dy q' :=
      hι_inj (by rw [map_mul, map_mul]; exact hcross_F)
    have hcross_π := congrArg πD hcross_D
    rw [map_mul, map_mul] at hcross_π
    calc πD r' * uinv' = πD r' * uinv' * (πD (Polynomial.aeval dy q) * uinv) := by rw [huinv, mul_one]
      _ = (πD r' * πD (Polynomial.aeval dy q)) * (uinv' * uinv) := by ring
      _ = (πD r * πD (Polynomial.aeval dy q')) * (uinv' * uinv) := by rw [hcross_π]
      _ = πD r * uinv * (πD (Polynomial.aeval dy q') * uinv') := by ring
      _ = πD r * uinv := by rw [huinv', mul_one]
  let π : D_S →+* Dual3 L :=
    { toFun := π_fun
      map_one' := by
        rw [hπ_eq 1 1 1 one_ne_zero 1 (by simp) (by simp), map_one, mul_one]
      map_zero' := by
        rw [hπ_eq 0 0 1 one_ne_zero 1 (by simp) (by simp), map_zero, zero_mul]
      map_mul' := fun x₁ x₂ ↦ by
        obtain ⟨r₁, q₁, hq₁, hx₁⟩ := hDS_denom x₁
        obtain ⟨r₂, q₂, hq₂, hx₂⟩ := hDS_denom x₂
        obtain ⟨u₁, hu₁⟩ := isUnit_iff_exists_inv.mp (hπD_unit q₁ hq₁)
        obtain ⟨u₂, hu₂⟩ := isUnit_iff_exists_inv.mp (hπD_unit q₂ hq₂)
        have h12 : (x₁ * x₂).1 = ι (r₁ * r₂) / ι (Polynomial.aeval dy (q₁ * q₂)) := by
          change x₁.1 * x₂.1 = _; rw [hx₁, hx₂, map_mul, map_mul, map_mul]; ring
        have hu12 : πD (Polynomial.aeval dy (q₁ * q₂)) * (u₁ * u₂) = 1 := by
          rw [map_mul, map_mul, show πD (Polynomial.aeval dy q₁) * πD (Polynomial.aeval dy q₂) * (u₁ * u₂) =
            (πD (Polynomial.aeval dy q₁) * u₁) * (πD (Polynomial.aeval dy q₂) * u₂) by ring,
            hu₁, hu₂, mul_one]
        rw [hπ_eq x₁ r₁ q₁ hq₁ u₁ hx₁ hu₁, hπ_eq x₂ r₂ q₂ hq₂ u₂ hx₂ hu₂,
          hπ_eq (x₁ * x₂) (r₁ * r₂) (q₁ * q₂) (mul_ne_zero hq₁ hq₂) (u₁ * u₂) h12 hu12, map_mul]
        ring
      map_add' := fun x₁ x₂ ↦ by
        obtain ⟨r₁, q₁, hq₁, hx₁⟩ := hDS_denom x₁
        obtain ⟨r₂, q₂, hq₂, hx₂⟩ := hDS_denom x₂
        obtain ⟨u₁, hu₁⟩ := isUnit_iff_exists_inv.mp (hπD_unit q₁ hq₁)
        obtain ⟨u₂, hu₂⟩ := isUnit_iff_exists_inv.mp (hπD_unit q₂ hq₂)
        have hq₁_ne : Polynomial.aeval dy q₁ ≠ 0 := fun h0 ↦ hq₁ (hdy_trans q₁ h0)
        have hq₂_ne : Polynomial.aeval dy q₂ ≠ 0 := fun h0 ↦ hq₂ (hdy_trans q₂ h0)
        have h12 : (x₁ + x₂).1 =
            ι (r₁ * Polynomial.aeval dy q₂ + r₂ * Polynomial.aeval dy q₁) /
              ι (Polynomial.aeval dy (q₁ * q₂)) := by
          change x₁.1 + x₂.1 = _
          rw [hx₁, hx₂, div_add_div _ _ (hι_ne hq₁_ne) (hι_ne hq₂_ne)]
          simp only [map_add, map_mul]; ring
        have hu12 : πD (Polynomial.aeval dy (q₁ * q₂)) * (u₁ * u₂) = 1 := by
          rw [map_mul, map_mul, show πD (Polynomial.aeval dy q₁) * πD (Polynomial.aeval dy q₂) * (u₁ * u₂) =
            (πD (Polynomial.aeval dy q₁) * u₁) * (πD (Polynomial.aeval dy q₂) * u₂) by ring,
            hu₁, hu₂, mul_one]
        rw [hπ_eq x₁ r₁ q₁ hq₁ u₁ hx₁ hu₁, hπ_eq x₂ r₂ q₂ hq₂ u₂ hx₂ hu₂,
          hπ_eq (x₁ + x₂) _ (q₁ * q₂) (mul_ne_zero hq₁ hq₂) (u₁ * u₂) h12 hu12,
          map_add, map_mul, map_mul]
        calc (πD r₁ * πD (Polynomial.aeval dy q₂) + πD r₂ * πD (Polynomial.aeval dy q₁)) * (u₁ * u₂)
            = πD r₁ * u₁ * (πD (Polynomial.aeval dy q₂) * u₂) +
              πD r₂ * u₂ * (πD (Polynomial.aeval dy q₁) * u₁) := by ring
          _ = πD r₁ * u₁ + πD r₂ * u₂ := by rw [hu₁, hu₂, mul_one, mul_one] }
  -- Verify `π` is surjective onto `Dual3 L`!
  have hπ_surj : Function.Surjective π := by
    have hL_hit : ∀ a : L, ∃ x : D_S, π x = ⟨a, 0, 0⟩ := by
      have hpoly_inv : ∀ q : k[X], Polynomial.aeval dy q ∈ expInvariants ψ := fun q ↦ by
        induction q using Polynomial.induction_on' with
        | add u v hu hv => rw [map_add]; exact (expInvariants ψ).add_mem hu hv
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X]
          exact (expInvariants ψ).mul_mem ((expInvariants ψ).algebraMap_mem c)
            ((expInvariants ψ).pow_mem hqy_inv n)
      intro a
      obtain ⟨⟨q₁, ⟨q₂, hq₂_mem⟩⟩, ha_eq⟩ := IsLocalization.surj (nonZeroDivisors k[X]) a
      have hq₂ : q₂ ≠ 0 := nonZeroDivisors.ne_zero hq₂_mem
      have hq₂D_ne : Polynomial.aeval dy q₂ ≠ 0 := fun h0 ↦ hq₂ (hdy_trans q₂ h0)
      have hq₂_inv : Polynomial.aeval dy q₂ ∈ expInvariants ψ := hpoly_inv q₂
      let x : D_S := ⟨ι (Polynomial.aeval dy q₁) / ι (Polynomial.aeval dy q₂),
        (hD_mem _).mpr ⟨Polynomial.aeval dy q₁, Polynomial.aeval dy q₂, hq₂_inv, hq₂D_ne, rfl⟩⟩
      refine ⟨x, ?_⟩
      obtain ⟨u₂, hu₂⟩ := isUnit_iff_exists_inv.mp (hπD_unit q₂ hq₂)
      change π_fun x = ⟨a, 0, 0⟩
      rw [hπ_eq x (Polynomial.aeval dy q₁) q₂ hq₂ u₂ rfl hu₂, hπD_poly q₁]
      have ha_div : a * algebraMap k[X] L q₂ = algebraMap k[X] L q₁ := ha_eq
      have hprod : ⟨a, 0, 0⟩ * πD (Polynomial.aeval dy q₂) = (⟨algebraMap k[X] L q₁, 0, 0⟩ : Dual3 L) := by
        rw [hπD_poly q₂]
        ext <;> simp [ha_div]
      calc (⟨algebraMap k[X] L q₁, 0, 0⟩ : Dual3 L) * u₂
          = ⟨a, 0, 0⟩ * (πD (Polynomial.aeval dy q₂) * u₂) := by rw [← mul_assoc, hprod]
        _ = ⟨a, 0, 0⟩ := by rw [hu₂, mul_one]
    have hx_hit : ∃ x : D_S, π x = ⟨0, 1, 0⟩ := by
      let x : D_S := ⟨ι (qD rx), (hD_mem _).mpr ⟨qD rx, 1, (expInvariants ψ).one_mem, one_ne_zero, by simp [ι, F]⟩⟩
      refine ⟨x, ?_⟩
      change π_fun x = ⟨0, 1, 0⟩
      rw [hπ_eq x (qD rx) 1 one_ne_zero 1 (by simp [x, ι, F]) (by simp), mul_one, hπD_qD, hπx]
    have hε2_hit : ∃ x : D_S, π x = ⟨0, 0, 1⟩ := by
      rcases hγδ with hγ | hδ
      · let x : D_S := ⟨ι (algebraMap k D γ⁻¹ * qD rz), (hD_mem _).mpr
          ⟨algebraMap k D γ⁻¹ * qD rz, 1, (expInvariants ψ).one_mem, one_ne_zero, by simp [ι, F]⟩⟩
        refine ⟨x, ?_⟩
        change π_fun x = ⟨0, 0, 1⟩
        rw [hπ_eq x (algebraMap k D γ⁻¹ * qD rz) 1 one_ne_zero 1 (by simp [x, ι, F]) (by simp),
          mul_one, map_mul, πD.commutes, hπD_qD, hπz]
        change (⟨algebraMap k L γ⁻¹, 0, 0⟩ : Dual3 L) * ⟨0, 0, algebraMap k L γ⟩ = ⟨0, 0, 1⟩
        ext <;> simp
        exact inv_mul_cancel₀ (by simpa using hγ)
      · let x : D_S := ⟨ι (algebraMap k D δ⁻¹ * qD rt), (hD_mem _).mpr
          ⟨algebraMap k D δ⁻¹ * qD rt, 1, (expInvariants ψ).one_mem, one_ne_zero, by simp [ι, F]⟩⟩
        refine ⟨x, ?_⟩
        change π_fun x = ⟨0, 0, 1⟩
        rw [hπ_eq x (algebraMap k D δ⁻¹ * qD rt) 1 one_ne_zero 1 (by simp [x, ι, F]) (by simp),
          mul_one, map_mul, πD.commutes, hπD_qD, hπt]
        change (⟨algebraMap k L δ⁻¹, 0, 0⟩ : Dual3 L) * ⟨0, 0, algebraMap k L δ⟩ = ⟨0, 0, 1⟩
        ext <;> simp
        exact inv_mul_cancel₀ (by simpa using hδ)
    obtain ⟨x₁, hx₁⟩ := hx_hit
    obtain ⟨x₂, hx₂⟩ := hε2_hit
    rintro ⟨a0, a1, a2⟩
    obtain ⟨y0, hy0⟩ := hL_hit a0
    obtain ⟨y1, hy1⟩ := hL_hit a1
    obtain ⟨y2, hy2⟩ := hL_hit a2
    refine ⟨y0 + y1 * x₁ + y2 * x₂, ?_⟩
    rw [map_add, map_add, map_mul, map_mul, hy0, hy1, hy2, hx₁, hx₂]
    ext <;> simp
  -- Compose with `e : K_D[X] ≃ₐ[K_D] D_S`: `K_D[X]` is a PID, contradicting `not_isPrincipalIdealRing_of_surjective_dual3`!
  exact not_isPrincipalIdealRing_of_surjective_dual3 (π.comp e.toRingHom)
    (hπ_surj.comp e.surjective)

/-! #### Part 7d: Lemma 3.5 (No nontrivial exponential map on `C` fixing `y`) and Main Theorem -/

/-- `lx, lz, lt` are algebraically independent over `k` inside `AmbL k`. -/
private theorem lx_lz_lt_algIndep {k : Type*} [CommRing k] (P : MvPolynomial (Fin 3) k)
    (hP : MvPolynomial.aeval ![lx k, lz k, lt k] P = 0) : P = 0 := by
  classical
  ext e
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have h1 := congrArg (fun a : AmbL k ↦ (a.coeff (e 0 : ℤ)).coeff
    (Finsupp.single 0 (e 1) + Finsupp.single 1 (e 2))) hP
  have hP_sum : P = ∑ f ∈ P.support, MvPolynomial.monomial f (P.coeff f) :=
    MvPolynomial.as_sum P
  conv_lhs at h1 => rw [hP_sum, map_sum]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MvPolynomial.coeff_sum] at h1
  have hterm : ∀ f ∈ P.support,
      (((MvPolynomial.aeval ![lx k, lz k, lt k]) (MvPolynomial.monomial f (P.coeff f))).coeff
        (e 0 : ℤ)).coeff (Finsupp.single 0 (e 1) + Finsupp.single 1 (e 2)) =
      if f = e then P.coeff e else 0 := by
    intro f _
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_three]
    have hval : algebraMap k (AmbL k) (P.coeff f) *
        (![lx k, lz k, lt k] 0 ^ f 0 * ![lx k, lz k, lt k] 1 ^ f 1 * ![lx k, lz k, lt k] 2 ^ f 2) =
        LaurentPolynomial.C (MvPolynomial.C (P.coeff f) *
          (MvPolynomial.X 0 ^ f 1 * MvPolynomial.X 1 ^ f 2)) *
        LaurentPolynomial.T (f 0 : ℤ) := by
      have h0 : ![lx k, lz k, lt k] 0 = LaurentPolynomial.T 1 := rfl
      have h1' : ![lx k, lz k, lt k] 1 = LaurentPolynomial.C (MvPolynomial.X 0) := rfl
      have h2' : ![lx k, lz k, lt k] 2 = LaurentPolynomial.C (MvPolynomial.X 1) := rfl
      rw [h0, h1', h2', algebraMap_ambL, LaurentPolynomial.T_pow, mul_one,
        ← map_pow, ← map_pow, map_mul, map_mul]
      ring
    rw [hval, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases h0 : (f 0 : ℤ) = (e 0 : ℤ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
      have hf0 : f 0 = e 0 := Int.ofNat.inj h0
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one,
        MvPolynomial.coeff_monomial]
      by_cases hfe : f = e
      · subst hfe; simp
      · have hne : Finsupp.single (0 : Fin 2) (f 1) + Finsupp.single (1 : Fin 2) (f 2) ≠
            Finsupp.single (0 : Fin 2) (e 1) + Finsupp.single (1 : Fin 2) (e 2) := by
          intro heq; apply hfe; ext i; fin_cases i
          · exact hf0
          · have := congrArg (fun u ↦ u 0) heq; simpa using this
          · have := congrArg (fun u ↦ u 1) heq; simpa using this
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_right_iff.mpr fun h ↦ absurd h hfe]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      have hfe : f ≠ e := fun h ↦ h0 (by rw [h])
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfe]
  rw [Finset.sum_congr rfl hterm] at h1
  by_cases he : e ∈ P.support
  · rw [Finset.sum_ite_eq' _ _ (fun _ ↦ P.coeff e), ite_eq_left_iff.mpr fun h ↦ absurd he h] at h1
    simpa using h1
  · exact MvPolynomial.notMem_support_iff.mp he

/-- Any nontrivial exponential map `ψ` on a domain `R` containing 3 algebraically independent
elements `rx, rz, rt` has an invariant outside `k[ry]`. -/
private theorem exists_invariant_not_in_poly_ry {k R : Type*} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] {p : ℕ} [hp : Fact p.Prime] [CharP k p] {rx ry rz rt : R}
    (halg_indep : ∀ P : MvPolynomial (Fin 3) k, MvPolynomial.aeval ![rx, rz, rt] P = 0 → P = 0)
    {ψ : R →ₐ[k] R[X]} (hψ : IsExpMap k R ψ) (hnt : IsNontrivialExpMap ψ) :
    ∃ h ∈ expInvariants ψ, h ∉ (Polynomial.aeval (R := k) ry).range := by
  classical
  by_contra hnot
  push Not at hnot
  let F := FractionRing R
  let ι : R →+* F := algebraMap R F
  have hι_inj : Function.Injective ι := IsFractionRing.injective R F
  have hι_ne : ∀ {c : R}, c ≠ 0 → ι c ≠ 0 := fun hc h ↦ hc (hι_inj (by simpa using h))
  obtain ⟨K, D_S, hK_mem, hD_mem, ⟨e⟩⟩ := expMap_localize_miyanishi (R := R) (p := p) hψ hnt
  let aF : F := (e Polynomial.X).1
  have hι_smul : ∀ (c : k) (u : R), ι (c • u) = c • ι u := fun c u ↦ by
    rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply k R F]
  have hclear_DS : ∀ d : D_S, ∃ (q : k[X]) (B : ℕ),
      Polynomial.aeval ry q ≠ 0 ∧
      ι (Polynomial.aeval ry q) * d.1 ∈ Submodule.span k
        { x : F | ∃ α β : ℕ, α ≤ B ∧ β ≤ B ∧ x = ι ry ^ α * aF ^ β } := by
    intro d
    set P : K[X] := e.symm d
    have hd_eq : d.1 = ∑ r ∈ Finset.range (P.natDegree + 1), (P.coeff r).1 * aF ^ r := by
      have h1 : P = ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff r) * Polynomial.X ^ r :=
        Polynomial.as_sum_range_C_mul_X_pow P
      have h2 := congrArg (fun Q : K[X] ↦ (e Q).1) h1
      rw [e.apply_symm_apply] at h2
      rw [h2]
      change (D_S.val (e (∑ r ∈ Finset.range (P.natDegree + 1),
        Polynomial.C (P.coeff r) * Polynomial.X ^ r))) = _
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, map_pow, ← Polynomial.algebraMap_eq, e.commutes]
      rfl
    have hcoeff_frac : ∀ r : ℕ, ∃ (pr qr : k[X]), Polynomial.aeval ry qr ≠ 0 ∧
        (P.coeff r).1 = ι (Polynomial.aeval ry pr) / ι (Polynomial.aeval ry qr) := by
      intro r
      obtain ⟨a, b, ha, hb, hb0, hab⟩ := (hK_mem (P.coeff r).1).mp (P.coeff r).2
      obtain ⟨pr, hpr⟩ := hnot a ha
      obtain ⟨qr, hqr⟩ := hnot b hb
      change Polynomial.aeval ry pr = a at hpr
      change Polynomial.aeval ry qr = b at hqr
      refine ⟨pr, qr, by rwa [hqr], by rw [hab, hpr, hqr]⟩
    choose pr qr hqr_ne hcoeff_eq using hcoeff_frac
    set Q : k[X] := ∏ r ∈ Finset.range (P.natDegree + 1), qr r
    have hQ_ne : Polynomial.aeval ry Q ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hqr_ne r
    set B := max P.natDegree
      ((Finset.range (P.natDegree + 1)).sup fun r ↦ (pr r).natDegree + Q.natDegree)
    refine ⟨Q, B, hQ_ne, ?_⟩
    rw [hd_eq, Finset.mul_sum]
    refine Submodule.sum_mem _ fun r hr ↦ ?_
    have hr_le : r ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    set Qr : k[X] := ∏ j ∈ (Finset.range (P.natDegree + 1)).erase r, qr j
    have hQ_split : Q = qr r * Qr := (Finset.mul_prod_erase _ qr hr).symm
    have hterm_eq : ι (Polynomial.aeval ry Q) * ((P.coeff r).1 * aF ^ r) =
        ι (Polynomial.aeval ry (pr r * Qr)) * aF ^ r := by
      rw [hcoeff_eq r, hQ_split, map_mul, map_mul, map_mul, map_mul]
      have hne := hι_ne (hqr_ne r)
      calc ι (Polynomial.aeval ry (qr r)) * ι (Polynomial.aeval ry Qr) *
            (ι (Polynomial.aeval ry (pr r)) / ι (Polynomial.aeval ry (qr r)) * aF ^ r)
          = ι (Polynomial.aeval ry Qr) *
            (ι (Polynomial.aeval ry (qr r)) * (ι (Polynomial.aeval ry (pr r)) / ι (Polynomial.aeval ry (qr r)))) *
            aF ^ r := by ring
        _ = ι (Polynomial.aeval ry Qr) * ι (Polynomial.aeval ry (pr r)) * aF ^ r := by
            rw [mul_div_cancel₀ _ hne]
        _ = ι (Polynomial.aeval ry (pr r)) * ι (Polynomial.aeval ry Qr) * aF ^ r := by ring
    rw [hterm_eq]
    have hQr_ne : Qr ≠ 0 := fun h0 ↦ hQ_ne (by rw [hQ_split, h0, mul_zero, map_zero])
    have hqr_ne' : qr r ≠ 0 := fun h0 ↦ hqr_ne r (by rw [h0, map_zero])
    have hdeg_Qr : Qr.natDegree ≤ Q.natDegree := by
      rw [hQ_split, Polynomial.natDegree_mul hqr_ne' hQr_ne]; omega
    have hdeg_prod : (pr r * Qr).natDegree ≤ B := by
      have h1 : (pr r * Qr).natDegree ≤ (pr r).natDegree + Qr.natDegree := Polynomial.natDegree_mul_le
      have h2 : (pr r).natDegree + Q.natDegree ≤ B :=
        le_trans (Finset.le_sup (f := fun j ↦ (pr j).natDegree + Q.natDegree) hr) (le_max_right _ _)
      omega
    have hpoly_sum : Polynomial.aeval ry (pr r * Qr) =
        ∑ α ∈ Finset.range (B + 1), ((pr r * Qr).coeff α) • ry ^ α := by
      have h1 : pr r * Qr = ∑ α ∈ Finset.range (B + 1),
          Polynomial.C ((pr r * Qr).coeff α) * Polynomial.X ^ α := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (pr r * Qr)]
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun α _ hα ↦ ?_
        rw [Finset.mem_range] at hα
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
      conv_lhs => rw [h1, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]
    rw [hpoly_sum, map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    rw [hι_smul, smul_mul_assoc, map_pow]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨α, r, Nat.lt_succ_iff.mp (Finset.mem_range.mp hα), le_trans hr_le (le_max_left _ _), rfl⟩)
  let dxD : D_S := ⟨ι rx, (hD_mem _).mpr ⟨rx, 1, (expInvariants ψ).one_mem, one_ne_zero, by simp [ι, F]⟩⟩
  let dzD : D_S := ⟨ι rz, (hD_mem _).mpr ⟨rz, 1, (expInvariants ψ).one_mem, one_ne_zero, by simp [ι, F]⟩⟩
  let dtD : D_S := ⟨ι rt, (hD_mem _).mpr ⟨rt, 1, (expInvariants ψ).one_mem, one_ne_zero, by simp [ι, F]⟩⟩
  obtain ⟨qx, Bx, hqx_ne, hqx_sp⟩ := hclear_DS dxD
  obtain ⟨qz, Bz, hqz_ne, hqz_sp⟩ := hclear_DS dzD
  obtain ⟨qt, Bt, hqt_ne, hqt_sp⟩ := hclear_DS dtD
  set Qall : k[X] := qx * qz * qt
  have hQall_ne : Polynomial.aeval ry Qall ≠ 0 := by
    simp only [Qall, map_mul]; exact mul_ne_zero (mul_ne_zero hqx_ne hqz_ne) hqt_ne
  set B0 : ℕ := max Bx (max Bz Bt) + qx.natDegree + qz.natDegree + qt.natDegree + 1
  have hspan_mul : ∀ (B₁ B₂ : ℕ) (x₁ x₂ : F),
      x₁ ∈ Submodule.span k { x : F | ∃ α β : ℕ, α ≤ B₁ ∧ β ≤ B₁ ∧ x = ι ry ^ α * aF ^ β } →
      x₂ ∈ Submodule.span k { x : F | ∃ α β : ℕ, α ≤ B₂ ∧ β ≤ B₂ ∧ x = ι ry ^ α * aF ^ β } →
      x₁ * x₂ ∈ Submodule.span k
        { x : F | ∃ α β : ℕ, α ≤ B₁ + B₂ ∧ β ≤ B₁ + B₂ ∧ x = ι ry ^ α * aF ^ β } := by
    intro B₁ B₂ x₁ x₂ hx₁ hx₂
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx₁
    · rintro y₁ ⟨α₁, β₁, hα₁, hβ₁, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx₂
      · rintro y₂ ⟨α₂, β₂, hα₂, hβ₂, rfl⟩
        refine Submodule.subset_span ⟨α₁ + α₂, β₁ + β₂, by omega, by omega, ?_⟩
        rw [pow_add, pow_add]; ring
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro u v _ _ ihu ihv; rw [mul_add]; exact Submodule.add_mem _ ihu ihv
      · intro c u _ ihu; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ihu
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro u v _ _ ihu ihv; rw [add_mul]; exact Submodule.add_mem _ ihu ihv
    · intro c u _ ihu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ihu
  have hpoly_sp : ∀ q : k[X], ι (Polynomial.aeval ry q) ∈ Submodule.span k
      { x : F | ∃ α β : ℕ, α ≤ q.natDegree ∧ β ≤ q.natDegree ∧ x = ι ry ^ α * aF ^ β } := by
    intro q
    have hq_eq : ι (Polynomial.aeval ry q) =
        ∑ α ∈ Finset.range (q.natDegree + 1),
          ι (Polynomial.aeval ry (Polynomial.C (q.coeff α) * Polynomial.X ^ α)) := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow q, map_sum, map_sum]
    rw [hq_eq]
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, ← Algebra.smul_def,
      hι_smul, map_pow]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨α, 0, Nat.lt_succ_iff.mp (Finset.mem_range.mp hα), Nat.zero_le _, by simp⟩)
  have hclear_B0 : ∀ (u : R) (q₁ q₂ : k[X]) (Bu : ℕ), Qall = q₁ * q₂ → Bu + q₂.natDegree ≤ B0 →
      ι (Polynomial.aeval ry q₁) * ι u ∈ Submodule.span k
        { x : F | ∃ α β : ℕ, α ≤ Bu ∧ β ≤ Bu ∧ x = ι ry ^ α * aF ^ β } →
      ι (Polynomial.aeval ry Qall) * ι u ∈ Submodule.span k
        { x : F | ∃ α β : ℕ, α ≤ B0 ∧ β ≤ B0 ∧ x = ι ry ^ α * aF ^ β } := by
    intro u q₁ q₂ Bu hQ hB hu
    rw [hQ, map_mul, map_mul, show ι (Polynomial.aeval ry q₁) * ι (Polynomial.aeval ry q₂) * ι u =
      ι (Polynomial.aeval ry q₂) * (ι (Polynomial.aeval ry q₁) * ι u) by ring]
    have hm := hspan_mul q₂.natDegree Bu _ _ (hpoly_sp q₂) hu
    refine Submodule.span_mono ?_ hm
    rintro x ⟨α, β, hα, hβ, rfl⟩
    exact ⟨α, β, by omega, by omega, rfl⟩
  have hx_B0 : ι (Polynomial.aeval ry Qall) * ι rx ∈ Submodule.span k
      { x : F | ∃ α β : ℕ, α ≤ B0 ∧ β ≤ B0 ∧ x = ι ry ^ α * aF ^ β } :=
    hclear_B0 rx qx (qz * qt) Bx (by simp [Qall, mul_assoc])
      (by have : (qz * qt).natDegree ≤ qz.natDegree + qt.natDegree := Polynomial.natDegree_mul_le
          have : Bx ≤ max Bx (max Bz Bt) := le_max_left _ _; omega) hqx_sp
  have hz_B0 : ι (Polynomial.aeval ry Qall) * ι rz ∈ Submodule.span k
      { x : F | ∃ α β : ℕ, α ≤ B0 ∧ β ≤ B0 ∧ x = ι ry ^ α * aF ^ β } :=
    hclear_B0 rz qz (qx * qt) Bz (by simp [Qall]; ring)
      (by have : (qx * qt).natDegree ≤ qx.natDegree + qt.natDegree := Polynomial.natDegree_mul_le
          have : Bz ≤ max Bx (max Bz Bt) := le_trans (le_max_left _ _) (le_max_right _ _); omega) hqz_sp
  have ht_B0 : ι (Polynomial.aeval ry Qall) * ι rt ∈ Submodule.span k
      { x : F | ∃ α β : ℕ, α ≤ B0 ∧ β ≤ B0 ∧ x = ι ry ^ α * aF ^ β } :=
    hclear_B0 rt qt (qx * qz) Bt (by simp [Qall]; ring)
      (by have : (qx * qz).natDegree ≤ qx.natDegree + qz.natDegree := Polynomial.natDegree_mul_le
          have : Bt ≤ max Bx (max Bz Bt) := le_trans (le_max_right _ _) (le_max_right _ _); omega) hqt_sp
  have hQall_B0 : ι (Polynomial.aeval ry Qall) ∈ Submodule.span k
      { x : F | ∃ α β : ℕ, α ≤ B0 ∧ β ≤ B0 ∧ x = ι ry ^ α * aF ^ β } := by
    refine Submodule.span_mono ?_ (hpoly_sp Qall)
    rintro x ⟨α, β, hα, hβ, rfl⟩
    have hdeg : Qall.natDegree ≤ qx.natDegree + qz.natDegree + qt.natDegree := by
      have h1 : (qx * qz * qt).natDegree ≤ (qx * qz).natDegree + qt.natDegree := Polynomial.natDegree_mul_le
      have h2 : (qx * qz).natDegree ≤ qx.natDegree + qz.natDegree := Polynomial.natDegree_mul_le
      dsimp only [Qall]; omega
    exact ⟨α, β, by omega, by omega, rfl⟩
  have hpow_B0 : ∀ (u : F),
      u ∈ Submodule.span k { x : F | ∃ α β : ℕ, α ≤ B0 ∧ β ≤ B0 ∧ x = ι ry ^ α * aF ^ β } →
      ∀ m : ℕ, u ^ m ∈ Submodule.span k
        { x : F | ∃ α β : ℕ, α ≤ m * B0 ∧ β ≤ m * B0 ∧ x = ι ry ^ α * aF ^ β } := by
    intro u hu m
    induction m with
    | zero => exact Submodule.subset_span ⟨0, 0, Nat.zero_le _, Nat.zero_le _, by simp⟩
    | succ m ih =>
      rw [pow_succ]
      have hm := hspan_mul (m * B0) B0 _ _ ih hu
      have heq : m * B0 + B0 = (m + 1) * B0 := by ring
      rwa [heq] at hm
  set C1 : ℕ := (3 * B0 + 1) ^ 2
  obtain ⟨P, hP_ne, hP_zero⟩ :=
    not_algIndep_three_of_subspace_bound (k := k) (E := F) (ι rx) (ι rz) (ι rt) C1 C1 fun M ↦ by
      set S := 3 * M * B0
      let idx := Fin (S + 1) × Fin (S + 1)
      let denF : F := ι (Polynomial.aeval ry Qall) ^ (3 * M)
      have hdenF_ne : denF ≠ 0 := pow_ne_zero _ (hι_ne hQall_ne)
      let v : Fin (Fintype.card idx) → F := fun t ↦
        let q := (Fintype.equivFin idx).symm t
        denF⁻¹ * (ι ry ^ q.1.1 * aF ^ q.2.1)
      refine ⟨Fintype.card idx, v, ?_, fun i j l ↦ ?_⟩
      · have hcard : Fintype.card idx = (S + 1) ^ 2 := by simp [idx, Fintype.card_prod, pow_two]
        rw [hcard]
        by_cases hM : M = 0
        · subst hM
          simp only [S, C1, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add, one_pow]
          exact Nat.one_le_pow 2 (3 * B0 + 1) (Nat.succ_pos _)
        · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM
          have hle : S + 1 ≤ (3 * B0 + 1) * M := by simp only [S]; nlinarith
          calc (S + 1) ^ 2 ≤ ((3 * B0 + 1) * M) ^ 2 := Nat.pow_le_pow_left hle 2
            _ = C1 * M ^ 2 := by simp only [C1]; ring
            _ ≤ C1 * M ^ 2 + C1 := Nat.le_add_right _ _
      · have hprod_eq : denF * (ι rx ^ i.1 * ι rz ^ j.1 * ι rt ^ l.1) =
            (ι (Polynomial.aeval ry Qall) * ι rx) ^ i.1 *
            (ι (Polynomial.aeval ry Qall) * ι rz) ^ j.1 *
            (ι (Polynomial.aeval ry Qall) * ι rt) ^ l.1 *
            ι (Polynomial.aeval ry Qall) ^ (3 * M - i.1 - j.1 - l.1) := by
          have hsum : i.1 + j.1 + l.1 + (3 * M - i.1 - j.1 - l.1) = 3 * M := by
            have := i.2; have := j.2; have := l.2; omega
          simp only [denF, mul_pow]
          have hqpow : ι (Polynomial.aeval ry Qall) ^ (3 * M) =
              ι (Polynomial.aeval ry Qall) ^ i.1 * ι (Polynomial.aeval ry Qall) ^ j.1 *
              ι (Polynomial.aeval ry Qall) ^ l.1 *
              ι (Polynomial.aeval ry Qall) ^ (3 * M - i.1 - j.1 - l.1) := by
            simp only [← pow_add, hsum]
          rw [hqpow]; ring
        have hmem_num : denF * (ι rx ^ i.1 * ι rz ^ j.1 * ι rt ^ l.1) ∈ Submodule.span k
            { x : F | ∃ α β : ℕ, α ≤ S ∧ β ≤ S ∧ x = ι ry ^ α * aF ^ β } := by
          rw [hprod_eq]
          have h12 := hspan_mul _ _ _ _ (hpow_B0 _ hx_B0 i.1) (hpow_B0 _ hz_B0 j.1)
          have h123 := hspan_mul _ _ _ _ h12 (hpow_B0 _ ht_B0 l.1)
          have h1234 := hspan_mul _ _ _ _ h123 (hpow_B0 _ hQall_B0 (3 * M - i.1 - j.1 - l.1))
          refine Submodule.span_mono ?_ h1234
          rintro x ⟨α, β, hα, hβ, rfl⟩
          have hsum_le : i.1 * B0 + j.1 * B0 + l.1 * B0 + (3 * M - i.1 - j.1 - l.1) * B0 = S := by
            have hsum : i.1 + j.1 + l.1 + (3 * M - i.1 - j.1 - l.1) = 3 * M := by
              have := i.2; have := j.2; have := l.2; omega
            calc i.1 * B0 + j.1 * B0 + l.1 * B0 + (3 * M - i.1 - j.1 - l.1) * B0
                = (i.1 + j.1 + l.1 + (3 * M - i.1 - j.1 - l.1)) * B0 := by ring
              _ = S := by rw [hsum]
          exact ⟨α, β, hsum_le ▸ hα, hsum_le ▸ hβ, rfl⟩
        have hfin : ι rx ^ i.1 * ι rz ^ j.1 * ι rt ^ l.1 =
            denF⁻¹ * (denF * (ι rx ^ i.1 * ι rz ^ j.1 * ι rt ^ l.1)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hdenF_ne, one_mul]
        rw [hfin]
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem_num
        · rintro x ⟨α, β, hα, hβ, rfl⟩
          refine Submodule.subset_span ⟨Fintype.equivFin idx (⟨α, by omega⟩, ⟨β, by omega⟩), ?_⟩
          simp [v]
        · rw [mul_zero]; exact Submodule.zero_mem _
        · intro u v _ _ ihu ihv; rw [mul_add]; exact Submodule.add_mem _ ihu ihv
        · intro c u _ ihu; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ihu
  have hP_R : MvPolynomial.aeval ![rx, rz, rt] P = 0 := by
    have hcomm : ∀ Q : MvPolynomial (Fin 3) k,
        ι (MvPolynomial.aeval ![rx, rz, rt] Q) = MvPolynomial.aeval ![ι rx, ι rz, ι rt] Q := fun Q ↦ by
      induction Q using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply k R F]
      | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
      | mul_X u i hu => rw [map_mul, map_mul, map_mul, hu]; fin_cases i <;> simp
    exact hι_inj (by rw [hcomm P, hP_zero, map_zero])
  exact hP_ne (halg_indep P hP_R)

private theorem asanuma_adjoin_top {k : Type*} [CommRing k] (G : Poly2 k) :
    let C := AsanumaSubalg k G
    Algebra.adjoin k ({(⟨lx k, Algebra.subset_adjoin (by simp)⟩ : C),
      ⟨ly k G, Algebra.subset_adjoin (by simp)⟩,
      ⟨lz k, Algebra.subset_adjoin (by simp)⟩,
      ⟨lt k, Algebra.subset_adjoin (by simp)⟩} : Set C) = ⊤ := by
  let C := AsanumaSubalg k G
  let cx : C := ⟨lx k, Algebra.subset_adjoin (by simp)⟩
  let cy : C := ⟨ly k G, Algebra.subset_adjoin (by simp)⟩
  let cz : C := ⟨lz k, Algebra.subset_adjoin (by simp)⟩
  let ct : C := ⟨lt k, Algebra.subset_adjoin (by simp)⟩
  rw [eq_top_iff]; intro c _
  have hind : ∀ (x : AmbL k) (hx : x ∈ C), (⟨x, hx⟩ : C) ∈ Algebra.adjoin k ({cx, cy, cz, ct} : Set C) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem u hu =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact Algebra.subset_adjoin (by simp [cx])
      · exact Algebra.subset_adjoin (by simp [cy])
      · exact Algebra.subset_adjoin (by simp [cz])
      · exact Algebra.subset_adjoin (by simp [ct])
    | algebraMap a => exact Subalgebra.algebraMap_mem _ a
    | add u v hu hv ihu ihv => exact Subalgebra.add_mem _ ihu ihv
    | mul u v hu hv ihu ihv => exact Subalgebra.mul_mem _ ihu ihv
  exact hind c.1 c.2

private theorem asanuma_aeval_C {k : Type*} [CommRing k] (G : Poly2 k) (Q : Poly2 k) :
    let C := AsanumaSubalg k G
    let cz : C := ⟨lz k, Algebra.subset_adjoin (by simp)⟩
    let ct : C := ⟨lt k, Algebra.subset_adjoin (by simp)⟩
    MvPolynomial.aeval ![cz, ct] Q = ⟨LaurentPolynomial.C Q, mem_asanuma_C k G Q⟩ := by
  let C := AsanumaSubalg k G
  let cz : C := ⟨lz k, Algebra.subset_adjoin (by simp)⟩
  let ct : C := ⟨lt k, Algebra.subset_adjoin (by simp)⟩
  apply Subtype.ext
  change (MvPolynomial.aeval ![cz, ct] Q).1 = LaurentPolynomial.C Q
  induction Q using MvPolynomial.induction_on with
  | C c => simp [algebraMap_ambL]
  | add u v hu hv => rw [map_add, Subalgebra.coe_add, hu, hv, map_add]
  | mul_X u i hu =>
    rw [map_mul, Subalgebra.coe_mul, hu, map_mul]
    fin_cases i <;> simp [cz, ct, lz, lt]

private theorem expInvariants_factorially_closed_mul {k R : Type*} [CommSemiring k] [Semiring R]
    [IsDomain R] [Algebra k R] {φ : R →ₐ[k] R[X]} (hφ : IsExpMap k R φ)
    {a b : R} (hab : a * b ∈ expInvariants φ) (hne : a * b ≠ 0) :
    a ∈ expInvariants φ ∧ b ∈ expInvariants φ :=
  expInvariants_factorially_closed hφ hab (fun h ↦ hne (by rw [h, zero_mul]))
    (fun h ↦ hne (by rw [h, mul_zero]))

/-- Opaque structure wrapper around `AsanumaSubalg k G` with a unique canonical `CommRing` instance,
preventing `Subalgebra.toSemiring` vs `Subalgebra.toCommRing` unification in `whnf`. -/
private structure AsanumaWrap {k : Type*} [CommRing k] (G : Poly2 k) where
  val : AsanumaSubalg k G

private theorem asanumaWrap_ext {k : Type*} [CommRing k] {G : Poly2 k}
    {a b : AsanumaWrap G} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg AsanumaWrap.mk h

private noncomputable instance instZeroAsanumaWrap {k : Type*} [CommRing k] (G : Poly2 k) :
    Zero (AsanumaWrap G) := ⟨⟨0⟩⟩
private noncomputable instance instOneAsanumaWrap {k : Type*} [CommRing k] (G : Poly2 k) :
    One (AsanumaWrap G) := ⟨⟨1⟩⟩
private noncomputable instance instAddAsanumaWrap {k : Type*} [CommRing k] (G : Poly2 k) :
    Add (AsanumaWrap G) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
private noncomputable instance instNegAsanumaWrap {k : Type*} [CommRing k] (G : Poly2 k) :
    Neg (AsanumaWrap G) := ⟨fun a ↦ ⟨-a.val⟩⟩
private noncomputable instance instSubAsanumaWrap {k : Type*} [CommRing k] (G : Poly2 k) :
    Sub (AsanumaWrap G) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
private noncomputable instance instMulAsanumaWrap {k : Type*} [CommRing k] (G : Poly2 k) :
    Mul (AsanumaWrap G) := ⟨fun a b ↦ ⟨a.val * b.val⟩⟩
private noncomputable instance instNatCastAsanumaWrap {k : Type*} [CommRing k] (G : Poly2 k) :
    NatCast (AsanumaWrap G) := ⟨fun n ↦ ⟨(n : AsanumaSubalg k G)⟩⟩
private noncomputable instance instIntCastAsanumaWrap {k : Type*} [CommRing k] (G : Poly2 k) :
    IntCast (AsanumaWrap G) := ⟨fun n ↦ ⟨(n : AsanumaSubalg k G)⟩⟩

private noncomputable instance instCommRingAsanumaWrap {k : Type*} [CommRing k] (G : Poly2 k) :
    CommRing (AsanumaWrap G) where
  add_assoc a b c := asanumaWrap_ext (add_assoc a.val b.val c.val)
  zero_add a := asanumaWrap_ext (zero_add a.val)
  add_zero a := asanumaWrap_ext (add_zero a.val)
  add_comm a b := asanumaWrap_ext (add_comm a.val b.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := asanumaWrap_ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := asanumaWrap_ext (sub_eq_add_neg a.val b.val)
  mul_assoc a b c := asanumaWrap_ext (mul_assoc a.val b.val c.val)
  one_mul a := asanumaWrap_ext (one_mul a.val)
  mul_one a := asanumaWrap_ext (mul_one a.val)
  zero_mul a := asanumaWrap_ext (zero_mul a.val)
  mul_zero a := asanumaWrap_ext (mul_zero a.val)
  left_distrib a b c := asanumaWrap_ext (left_distrib a.val b.val c.val)
  right_distrib a b c := asanumaWrap_ext (right_distrib a.val b.val c.val)
  mul_comm a b := asanumaWrap_ext (mul_comm a.val b.val)
  natCast_zero := asanumaWrap_ext Nat.cast_zero
  natCast_succ n := asanumaWrap_ext (Nat.cast_succ n)
  intCast_ofNat n := asanumaWrap_ext (Int.cast_natCast n)
  intCast_negSucc n := asanumaWrap_ext (Int.cast_negSucc n)

private noncomputable instance instAlgebraAsanumaWrap {k : Type*} [CommRing k] (G : Poly2 k) :
    Algebra k (AsanumaWrap G) :=
  RingHom.toAlgebra
    { toFun := fun c ↦ ⟨algebraMap k (AsanumaSubalg k G) c⟩
      map_one' := asanumaWrap_ext (map_one _)
      map_mul' := fun a b ↦ asanumaWrap_ext (map_mul _ a b)
      map_zero' := asanumaWrap_ext (map_zero _)
      map_add' := fun a b ↦ asanumaWrap_ext (map_add _ a b) }

private noncomputable def asanumaWrapEquiv {k : Type*} [CommRing k] (G : Poly2 k) :
    AsanumaSubalg k G ≃ₐ[k] AsanumaWrap G where
  toFun := AsanumaWrap.mk
  invFun := AsanumaWrap.val
  left_inv := fun _ ↦ rfl
  right_inv := fun ⟨_⟩ ↦ rfl
  map_mul' := fun _ _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  commutes' := fun _ ↦ rfl

private theorem asanumaWrap_isDomain {k : Type*} [Field k] (G : Poly2 k) :
    IsDomain (AsanumaWrap G) := by
  have : Nontrivial (AsanumaWrap G) :=
    ⟨⟨⟨1⟩, ⟨0⟩, fun h ↦ one_ne_zero (congrArg (fun a : AsanumaWrap G ↦ a.val.1) h)⟩⟩
  have : NoZeroDivisors (AsanumaWrap G) :=
    ⟨fun {a b} hab ↦ by
      have h1 : a.val.1 * b.val.1 = 0 := congrArg (fun x : AsanumaWrap G ↦ x.val.1) hab
      rcases mul_eq_zero.mp h1 with ha | hb
      · exact Or.inl (asanumaWrap_ext (Subtype.ext ha))
      · exact Or.inr (asanumaWrap_ext (Subtype.ext hb))⟩
  exact {}

private theorem asanumaWrap_adjoin_top {k : Type*} [CommRing k] (G : Poly2 k) :
    let eW := asanumaWrapEquiv (k := k) G
    let wx := eW ⟨lx k, Algebra.subset_adjoin (by simp)⟩
    let wy := eW ⟨ly k G, Algebra.subset_adjoin (by simp)⟩
    let wz := eW ⟨lz k, Algebra.subset_adjoin (by simp)⟩
    let wt := eW ⟨lt k, Algebra.subset_adjoin (by simp)⟩
    Algebra.adjoin k ({wx, wy, wz, wt} : Set (AsanumaWrap G)) = ⊤ := by
  let eW := asanumaWrapEquiv (k := k) G
  let cx : AsanumaSubalg k G := ⟨lx k, Algebra.subset_adjoin (by simp)⟩
  let cy : AsanumaSubalg k G := ⟨ly k G, Algebra.subset_adjoin (by simp)⟩
  let cz : AsanumaSubalg k G := ⟨lz k, Algebra.subset_adjoin (by simp)⟩
  let ct : AsanumaSubalg k G := ⟨lt k, Algebra.subset_adjoin (by simp)⟩
  have hind : ∀ x ∈ Algebra.adjoin k ({cx, cy, cz, ct} : Set (AsanumaSubalg k G)),
      eW x ∈ Algebra.adjoin k ({eW cx, eW cy, eW cz, eW ct} : Set (AsanumaWrap G)) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem u hu =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact Algebra.subset_adjoin (by simp)
      · exact Algebra.subset_adjoin (by simp)
      · exact Algebra.subset_adjoin (by simp)
      · exact Algebra.subset_adjoin (by simp)
    | algebraMap c => rw [eW.commutes]; exact Subalgebra.algebraMap_mem _ c
    | add u v _ _ ihu ihv => rw [map_add]; exact Subalgebra.add_mem _ ihu ihv
    | mul u v _ _ ihu ihv => rw [map_mul]; exact Subalgebra.mul_mem _ ihu ihv
  rw [eq_top_iff]; intro w _
  have hmem : eW.symm w ∈ Algebra.adjoin k ({cx, cy, cz, ct} : Set (AsanumaSubalg k G)) :=
    (asanuma_adjoin_top G).symm ▸ Algebra.mem_top
  simpa using hind (eW.symm w) hmem

/-- Helper for Subcase IIa in Lemma 3.5: no nontrivial exponential map on `C = AsanumaSubalg k G0`
fixes both `cy` and `C f` for a prime `f ∈ k[Z, T]` with `f(0, 0) = 0` and `¬ f ∣ G0`. -/
private theorem no_expMap_C_subcase_IIa {k : Type*} [Field k] {p : ℕ}
    [hp : Fact p.Prime] [CharP k p] {f : Poly2 k}
    (hf_prime : Prime f) (hf_c0 : f.coeff 0 = 0) (hfdvd : ¬ f ∣ asanumaG0 k p)
    {ψ : AsanumaSubalg k (asanumaG0 k p) →ₐ[k] (AsanumaSubalg k (asanumaG0 k p))[X]}
    (hψ_exp : IsExpMap k (AsanumaSubalg k (asanumaG0 k p)) ψ) (hψ_nt : IsNontrivialExpMap ψ)
    (hcy_ψ : (⟨ly k (asanumaG0 k p), Algebra.subset_adjoin (by simp)⟩ : AsanumaSubalg k (asanumaG0 k p)) ∈
      expInvariants ψ)
    (hcf_inv : (⟨LaurentPolynomial.C f, mem_asanuma_C k (asanumaG0 k p) f⟩ : AsanumaSubalg k (asanumaG0 k p)) ∈
      expInvariants ψ) :
    False := by
  classical
  let G0 := asanumaG0 k p
  let C := AsanumaSubalg k G0
  let W := AsanumaWrap G0
  have : IsDomain W := asanumaWrap_isDomain G0
  let eW : C ≃ₐ[k] W := asanumaWrapEquiv G0
  have hG0 : G0 ≠ 0 := asanumaG0_ne_zero k p
  let cx : C := ⟨lx k, Algebra.subset_adjoin (by simp)⟩
  let cy : C := ⟨ly k G0, Algebra.subset_adjoin (by simp)⟩
  let cz : C := ⟨lz k, Algebra.subset_adjoin (by simp)⟩
  let ct : C := ⟨lt k, Algebra.subset_adjoin (by simp)⟩
  let cf : C := ⟨LaurentPolynomial.C f, mem_asanuma_C k G0 f⟩
  let wx : W := eW cx
  let wy : W := eW cy
  let wz : W := eW cz
  let wt : W := eW ct
  let wf : W := eW cf
  have haeval_C : ∀ Q : Poly2 k,
      MvPolynomial.aeval ![cz, ct] Q = ⟨LaurentPolynomial.C Q, mem_asanuma_C k G0 Q⟩ :=
    asanuma_aeval_C G0
  have heW_aeval : ∀ Q : Poly2 k, eW (MvPolynomial.aeval ![cz, ct] Q) = MvPolynomial.aeval ![wz, wt] Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, eW.commutes]
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | mul_X u i hu =>
      rw [map_mul, map_mul, map_mul, hu, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      fin_cases i <;> rfl
  have heW_poly : ∀ q : k[X], eW (Polynomial.aeval cy q) = Polynomial.aeval wy q := by
    intro q
    induction q using Polynomial.induction_on' with
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, map_mul, map_pow, eW.commutes, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X]
  have hrel_W : wx ^ 2 * wy = MvPolynomial.aeval ![wz, wt] G0 := by
    rw [← heW_aeval G0, haeval_C G0]
    have h1 : cx ^ 2 * cy = ⟨LaurentPolynomial.C G0, mem_asanuma_C k G0 G0⟩ := by
      apply Subtype.ext; exact asanuma_rel k G0
    rw [← h1, map_mul, map_pow]
  have hwf_eq : wf = MvPolynomial.aeval ![wz, wt] f := by
    rw [← heW_aeval f, haeval_C f]
  have hwf_dvd : ∀ u : W, wf ∣ u ↔ cf ∣ eW.symm u := fun u ↦
    ⟨fun ⟨v, hv⟩ ↦ ⟨eW.symm v, by have := congrArg eW.symm hv; simpa [wf] using this⟩,
     fun ⟨v, hv⟩ ↦ ⟨eW v, by have := congrArg eW hv; simpa [wf] using this⟩⟩
  have hwf_prime : Prime wf := by
    have hpC := cf_prime hf_prime hfdvd
    refine ⟨fun h0 ↦ hpC.1 (eW.injective (by simpa [wf] using h0)),
      fun hu ↦ hpC.2.1 (by
        obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
        exact isUnit_iff_exists_inv.mpr ⟨eW.symm v, by have := congrArg eW.symm hv; simpa [wf] using this⟩),
      fun a b hab ↦ ?_⟩
    have h1 : cf ∣ eW.symm a * eW.symm b := by
      rw [← map_mul]; exact (hwf_dvd _).mp hab
    rcases hpC.2.2 _ _ h1 with ha | hb
    · exact Or.inl ((hwf_dvd a).mpr ha)
    · exact Or.inr ((hwf_dvd b).mpr hb)
  have hw_vf_bnd : ∀ c : W, c ≠ 0 → ∃ M : ℕ, ∀ m : ℕ, wf ^ m ∣ c → m ≤ M := by
    intro c hc
    have hcC : eW.symm c ≠ 0 := fun h0 ↦ hc (eW.symm.injective (by simpa using h0))
    obtain ⟨M, hM⟩ := exists_vf_bound (p := p) hf_prime (eW.symm c) hcC
    refine ⟨M, fun m hm ↦ hM m ?_⟩
    obtain ⟨v, hv⟩ := hm
    refine ⟨eW.symm v, ?_⟩
    have h1 := congrArg eW.symm hv
    simp only [wf, map_mul, map_pow, eW.symm_apply_apply] at h1
    exact h1
  have hf_inj : ∀ q : Poly2 k, wf ∣ MvPolynomial.aeval ![wz, wt] q → f ∣ q := by
    intro q hq
    rw [← heW_aeval q, hwf_dvd, eW.symm_apply_apply, haeval_C q] at hq
    have h0 := (cf_dvd_iff hf_prime hfdvd _).mp hq 0
    change f ∣ (LaurentPolynomial.C q).coeff 0 at h0
    simpa [LaurentPolynomial.C_apply] using h0
  have hqx_ne : ¬ wf ∣ wx := by
    intro hq
    rw [hwf_dvd, eW.symm_apply_apply] at hq
    have h1 := (cf_dvd_iff hf_prime hfdvd cx).mp hq 1
    change f ∣ (lx k).coeff 1 at h1
    rw [lx, LaurentPolynomial.T_apply] at h1
    simp only [↓reduceIte] at h1
    exact hf_prime.not_isUnit (isUnit_of_dvd_one h1)
  have hy_trans : ∀ q : k[X], wf ∣ Polynomial.aeval wy q → q = 0 := by
    intro q hq
    rw [← heW_poly q, hwf_dvd, eW.symm_apply_apply] at hq
    by_contra hq_ne
    set dq := q.natDegree
    have hd := (cf_dvd_iff hf_prime hfdvd _).mp hq (-2 * (dq : ℤ))
    have hcypow : ∀ n : ℕ, (cy ^ n).1 =
        LaurentPolynomial.C (G0 ^ n) * LaurentPolynomial.T (-2 * (n : ℤ)) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Subalgebra.coe_mul, ih]
        change LaurentPolynomial.C (G0 ^ n) * LaurentPolynomial.T (-2 * (n : ℤ)) *
          (LaurentPolynomial.C G0 * LaurentPolynomial.T (-2)) = _
        rw [mul_mul_mul_comm, ← map_mul, ← pow_succ, ← LaurentPolynomial.T_add]
        congr 2; push_cast; ring
    have hcoeff_dq : (Polynomial.aeval cy q).1.coeff (-2 * (dq : ℤ)) =
        MvPolynomial.C (q.coeff dq) * G0 ^ dq := by
      have hterm : ∀ r : ℕ, (C.val (Polynomial.aeval cy (Polynomial.C (q.coeff r) * Polynomial.X ^ r))) =
          LaurentPolynomial.C (MvPolynomial.C (q.coeff r) * G0 ^ r) * LaurentPolynomial.T (-2 * (r : ℤ)) := fun r ↦ by
        rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Subalgebra.coe_val,
          Subalgebra.coe_mul, hcypow r]
        change algebraMap k (AmbL k) (q.coeff r) *
          (LaurentPolynomial.C (G0 ^ r) * LaurentPolynomial.T (-2 * (r : ℤ))) = _
        rw [algebraMap_ambL, ← mul_assoc, ← map_mul]
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow q, map_sum]
      change (C.val (∑ r ∈ Finset.range (dq + 1),
        Polynomial.aeval cy (Polynomial.C (q.coeff r) * Polynomial.X ^ r))).coeff (-2 * (dq : ℤ)) = _
      rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single dq]
      · rw [hterm dq, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_same]
      · intro r hr hrdq
        rw [hterm r, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply]
        have hne : -2 * (r : ℤ) ≠ -2 * (dq : ℤ) := by omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self dq)) h
    rw [hcoeff_dq] at hd
    have hlc_ne : q.coeff dq ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hf_G0pow : f ∣ G0 ^ dq := by
      obtain ⟨w, hw⟩ := hd
      refine ⟨MvPolynomial.C (q.coeff dq)⁻¹ * w, ?_⟩
      have : MvPolynomial.C (q.coeff dq)⁻¹ * (MvPolynomial.C (q.coeff dq) * G0 ^ dq) =
          MvPolynomial.C (q.coeff dq)⁻¹ * (f * w) := congrArg (MvPolynomial.C (q.coeff dq)⁻¹ * ·) hw
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hlc_ne, map_one, one_mul] at this
      rw [this]; ring
    exact hfdvd (hf_prime.dvd_of_dvd_pow hf_G0pow)
  set α : k := f.coeff (Finsupp.single 0 1)
  set β : k := f.coeff (Finsupp.single 1 1)
  let γ : k := if α = 0 ∧ β = 0 then 1 else -β
  let δ : k := if α = 0 ∧ β = 0 then 0 else α
  have hγδ : γ ≠ 0 ∨ δ ≠ 0 := by
    dsimp only [γ, δ]
    split_ifs with h
    · left; exact one_ne_zero
    · by_cases hβ : β = 0
      · right; intro hα; exact h ⟨hα, hβ⟩
      · left; exact neg_ne_zero.mpr hβ
  have horth : α * γ + β * δ = 0 := by
    dsimp only [γ, δ]
    split_ifs with h
    · rw [h.1, h.2]; ring
    · ring
  let L := FractionRing k[X]
  let rxD : Dual3 L := ⟨0, 1, 0⟩
  let ryD : Dual3 L := ⟨algebraMap k[X] L Polynomial.X, 0, 0⟩
  let rzD : Dual3 L := ⟨0, 0, algebraMap k L γ⟩
  let rtD : Dual3 L := ⟨0, 0, algebraMap k L δ⟩
  have hG0_dual : rxD ^ 2 * ryD = MvPolynomial.aeval ![rzD, rtD] G0 := by
    have hlhs : rxD ^ 2 * ryD = 0 := by
      rw [pow_two, dual3_nilp_mul, zero_mul]
    rw [hlhs, dual3_aeval_poly2]
    have hG0_wt_gt : ∀ e : Fin 2 →₀ ℕ, monoWt p e < p ^ 2 * (p + 1) → G0.coeff e = 0 := by
      intro e hlt
      by_contra hne
      have hwt := polyHomog_asanumaG0_homog k p e (MvPolynomial.mem_support_iff.mpr hne)
      omega
    have hp2 : 2 ≤ p := hp.out.two_le
    have h0 : G0.coeff 0 = 0 := hG0_wt_gt 0 (by simp only [monoWt, Finsupp.zero_apply]; nlinarith)
    have h1 : G0.coeff (Finsupp.single 0 1) = 0 :=
      hG0_wt_gt _ (by simp only [monoWt, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]; nlinarith)
    have h2 : G0.coeff (Finsupp.single 1 1) = 0 :=
      hG0_wt_gt _ (by simp only [monoWt, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]; nlinarith)
    rw [h0, h1, h2]; simp; rfl
  obtain ⟨πC, hπx, hπy, hπz, hπt⟩ := asanuma_lift_exists (K := k) hG0 rxD ryD rzD rtD hG0_dual
  let πW : W →ₐ[k] Dual3 L := πC.comp eW.symm.toAlgHom
  have hπWx : πW wx = rxD := hπx
  have hπWy : πW wy = ryD := hπy
  have hπWz : πW wz = rzD := hπz
  have hπWt : πW wt = rtD := hπt
  have hπwf : πW wf = 0 := by
    rw [hwf_eq]
    have hcomm : ∀ Q : Poly2 k, πW (MvPolynomial.aeval ![wz, wt] Q) = MvPolynomial.aeval ![rzD, rtD] Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, πW.commutes]
      | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
      | mul_X u i hu =>
        rw [map_mul, map_mul, map_mul, hu, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        fin_cases i
        · exact congrArg (MvPolynomial.aeval ![rzD, rtD] u * ·) hπWz
        · exact congrArg (MvPolynomial.aeval ![rzD, rtD] u * ·) hπWt
    rw [hcomm f, dual3_aeval_poly2, hf_c0, show f.coeff (Finsupp.single 0 1) * γ +
      f.coeff (Finsupp.single 1 1) * δ = α * γ + β * δ from rfl, horth]
    simp; rfl
  exact subcase_IIa_contradiction (R := W) (p := p) (asanumaWrap_adjoin_top G0) hrel_W hf_prime
    hwf_eq hwf_prime hw_vf_bnd hf_inj hqx_ne hy_trans γ δ hγδ πW hπWx hπWy hπWz hπWt hπwf
    (conjExpMap_isExpMap eW hψ_exp) (conjExpMap_nontrivial eW hψ_nt)
    (mem_expInvariants_conj eW ψ cy hcy_ψ) (mem_expInvariants_conj eW ψ cf hcf_inv)

/-- **Lemma 3.5 (Gupta 2014)**: On `C = AsanumaSubalg k (asanumaG0 k p)` over any field `k` of
characteristic `p`, there is NO nontrivial exponential map fixing `y`. -/
private theorem no_expMap_C_fixing_y {k : Type*} [Field k] {p : ℕ}
    [hp : Fact p.Prime] [CharP k p]
    {φ : AsanumaSubalg k (asanumaG0 k p) →ₐ[k] (AsanumaSubalg k (asanumaG0 k p))[X]}
    (hφ : IsExpMap k (AsanumaSubalg k (asanumaG0 k p)) φ) (hnt : IsNontrivialExpMap φ)
    (hy : (⟨ly k (asanumaG0 k p), Algebra.subset_adjoin (by simp)⟩ : AsanumaSubalg k (asanumaG0 k p)) ∈ expInvariants φ) :
    False := by
  classical
  let G0 := asanumaG0 k p
  let C := AsanumaSubalg k G0
  let W := AsanumaWrap G0
  have : IsDomain C := asanuma_isDomain k G0
  have : IsDomain W := asanumaWrap_isDomain G0
  let eW : C ≃ₐ[k] W := asanumaWrapEquiv G0
  have hG0 : G0 ≠ 0 := asanumaG0_ne_zero k p
  let cx : C := ⟨lx k, Algebra.subset_adjoin (by simp)⟩
  let cy : C := ⟨ly k G0, Algebra.subset_adjoin (by simp)⟩
  let cz : C := ⟨lz k, Algebra.subset_adjoin (by simp)⟩
  let ct : C := ⟨lt k, Algebra.subset_adjoin (by simp)⟩
  let wx : W := eW cx
  let wy : W := eW cy
  let wz : W := eW cz
  let wt : W := eW ct
  have hcy_ne : cy ≠ 0 := by
    intro h0
    have h := congrArg (fun u : C ↦ u.1.coeff (-2)) h0
    change (ly k G0).coeff (-2) = 0 at h
    rw [ly, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at h
    exact hG0 h
  -- Step 1: Apply `deg₁`-homogenization to `φ` to get `ψ` fixing `cy` and all `homogPart1 d` of invariants!
  obtain ⟨ψ, hψ_exp, hψ_nt, hlow_inv, hall_inv⟩ := homog1_expMap hG0 hφ hnt
  let ψW := conjExpMap eW ψ
  have hψW_exp : IsExpMap k W ψW := conjExpMap_isExpMap eW hψ_exp
  have hψW_nt : IsNontrivialExpMap ψW := conjExpMap_nontrivial eW hψ_nt
  have hcy_sup : cy.1.coeff.support = {-2} := by
    ext n; rw [Finset.mem_singleton, Finsupp.mem_support_iff]
    change (ly k G0).coeff n ≠ 0 ↔ n = -2
    rw [ly, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : (-2 : ℤ) = n
    · subst h; simp [hG0]
    · simp [h, Ne.symm h]
  have hcy_ψ : cy ∈ expInvariants ψ := by
    have h1 := hlow_inv cy hy hcy_ne
    have hmin : cy.1.coeff.support.min' (by rw [hcy_sup]; simp) = -2 := by simp [hcy_sup]
    have hself : homogPart1 (-2) cy = cy := by
      apply Subtype.ext; apply LaurentPolynomial.ext; intro n
      rw [homogPart1_coeff]
      change (if -2 = n then (ly k G0).coeff (-2) else 0) = (ly k G0).coeff n
      rw [ly, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, Finsupp.single_apply]
      by_cases h : (-2 : ℤ) = n <;> simp [h]
    rwa [hmin, hself] at h1
  have hW_rel_pow : wx ^ 2 * wy = (wz ^ p + wt ^ (p + 1)) ^ p := by
    have hC_rel_pow : cx ^ 2 * cy = (cz ^ p + ct ^ (p + 1)) ^ p := by
      apply Subtype.ext
      change (lx k) ^ 2 * ly k G0 = ((lz k) ^ p + (lt k) ^ (p + 1)) ^ p
      rw [asanuma_rel]
      simp only [G0, asanumaG0, lz, lt, ← map_pow, ← map_add]
      congr 1
      rw [add_pow_char (p := p), ← pow_mul, ← pow_mul, pow_two, mul_comm (p + 1) p]
    simpa only [wx, wy, wz, wt, ← map_pow, ← map_add, ← map_mul] using congrArg eW hC_rel_pow
  have hW_alg_indep : ∀ P : MvPolynomial (Fin 3) k, MvPolynomial.aeval ![wx, wz, wt] P = 0 → P = 0 := by
    intro P hP
    apply lx_lz_lt_algIndep P
    have hcomm : ∀ Q : MvPolynomial (Fin 3) k,
        (MvPolynomial.aeval ![wx, wz, wt] Q).val.1 = MvPolynomial.aeval ![lx k, lz k, lt k] Q := fun Q ↦ by
      induction Q using MvPolynomial.induction_on with
      | C c => simp [algebraMap_ambL]; rfl
      | add u v hu hv =>
        rw [map_add, map_add]
        change (MvPolynomial.aeval ![wx, wz, wt] u).val.1 + (MvPolynomial.aeval ![wx, wz, wt] v).val.1 = _
        rw [hu, hv]
      | mul_X u i hu =>
        rw [map_mul, map_mul]
        change (MvPolynomial.aeval ![wx, wz, wt] u).val.1 * (MvPolynomial.aeval ![wx, wz, wt] (MvPolynomial.X i)).val.1 = _
        rw [hu, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        fin_cases i <;> rfl
    rw [← hcomm P, hP]; rfl
  -- Step 2: Find a `deg₁`-homogeneous invariant `hd = homogPart1 d h ∈ expInvariants ψ \ k[cy]`!
  obtain ⟨hW, hhW_inv, hhW_not⟩ :=
    exists_invariant_not_in_poly_ry (R := W) (p := p) (ry := wy) hW_alg_indep hψW_exp hψW_nt
  let h : C := eW.symm hW
  have hh_inv : h ∈ expInvariants ψ := by
    have h1 := mem_expInvariants_conj eW.symm ψW hW hhW_inv
    change ψ h = Polynomial.C h
    have h2 : conjExpMap eW.symm ψW h = Polynomial.C h := h1
    apply Polynomial.ext; intro j
    have hj := congrArg (fun P : C[X] ↦ P.coeff j) h2
    rw [conjExpMap_coeff, conjExpMap_coeff] at hj
    simpa [h] using hj
  have hh_not : h ∉ (Polynomial.aeval (R := k) cy).range := by
    rintro ⟨q, hq⟩
    change Polynomial.aeval cy q = h at hq
    apply hhW_not
    refine ⟨q, ?_⟩
    change Polynomial.aeval wy q = hW
    have hcomm : ∀ r : k[X], eW (Polynomial.aeval cy r) = Polynomial.aeval wy r := fun r ↦ by
      induction r using Polynomial.induction_on' with
      | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, map_mul, map_pow, eW.commutes, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X]
    rw [← hcomm q, hq]
    exact eW.apply_symm_apply hW
  have hex_d : ∃ d ∈ h.1.coeff.support, homogPart1 d h ∉ (Polynomial.aeval (R := k) cy).range := by
    by_contra hall; push Not at hall
    apply hh_not
    rw [← sum_homogPart1 h]
    exact Subalgebra.sum_mem _ fun d hd ↦ hall d hd
  obtain ⟨d, hd_sup, hd_not⟩ := hex_d
  set hd : C := homogPart1 d h
  have hd_inv : hd ∈ expInvariants ψ := hall_inv h hh_inv d
  have hd_ne : hd ≠ 0 := fun h0 ↦ hd_not (h0 ▸ (Polynomial.aeval (R := k) cy).range.zero_mem)
  -- Step 3: Split on `d > 0` or (`d < 0` and odd) vs (`d ≤ 0` and even)!
  by_cases hcase : 0 < d ∨ (d < 0 ∧ d ≠ -2 * (negHalfCeil d : ℤ))
  · -- Show `cx ∣ hd` in `C`, then `cx ∈ expInvariants ψ`, contradicting Case I!
    have hcx_dvd : cx ∣ hd := by
      have hd_mem : LaurentPolynomial.C (h.1.coeff d) * LaurentPolynomial.T (d - 1) ∈ C := by
        rw [mem_asanuma_iff]; intro n
        rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs with hdn
        · subst hdn
          rcases hcase with hpos | ⟨hneg, hodd⟩
          · have hge : 0 ≤ d - 1 := by omega
            have hnhc : negHalfCeil (d - 1) = 0 := by simp [negHalfCeil, show ¬ d - 1 < 0 by omega]
            rw [hnhc, pow_zero]; exact one_dvd _
          · have hnhc : negHalfCeil (d - 1) = negHalfCeil d := by
              have hodd' : d ≠ -2 * (negHalfCeil d : ℤ) := hodd
              simp only [negHalfCeil, hneg, ↓reduceIte, show d - 1 < 0 by omega] at hodd' ⊢
              omega
            rw [hnhc]
            exact (mem_asanuma_iff k G0 h.1).mp h.2 d
        · exact dvd_zero _
      refine ⟨⟨LaurentPolynomial.C (h.1.coeff d) * LaurentPolynomial.T (d - 1), hd_mem⟩, ?_⟩
      apply Subtype.ext
      change LaurentPolynomial.C (h.1.coeff d) * LaurentPolynomial.T d =
        LaurentPolynomial.T 1 * (LaurentPolynomial.C (h.1.coeff d) * LaurentPolynomial.T (d - 1))
      rw [mul_left_comm, ← LaurentPolynomial.T_add, show (1 : ℤ) + (d - 1) = d by ring]
    obtain ⟨u, hu⟩ := hcx_dvd
    have hcx_inv : cx ∈ expInvariants ψ :=
      (expInvariants_factorially_closed_mul hψ_exp (hu ▸ hd_inv) (hu ▸ hd_ne)).1
    exact no_expMap_fixing_x_and_y (R := W) (p := p) (asanumaWrap_adjoin_top G0) hW_rel_pow
      hψW_exp hψW_nt (mem_expInvariants_conj eW ψ cx hcx_inv) (mem_expInvariants_conj eW ψ cy hcy_ψ)
  · -- `d ≤ 0` and `d = -2 * m` with `m = negHalfCeil d`!
    push Not at hcase
    set m := negHalfCeil d
    have hd_eq : d = -2 * (m : ℤ) := by
      by_cases hneg : d < 0
      · exact hcase.2 hneg
      · have hd0 : d = 0 := by omega
        subst hd0; simp [m, negHalfCeil]
    obtain ⟨r, hr⟩ := (mem_asanuma_iff k G0 h.1).mp h.2 d
    have hhd_eq : hd = ⟨LaurentPolynomial.C r, mem_asanuma_C k G0 r⟩ * cy ^ m := by
      apply Subtype.ext
      have hcypow : ∀ n : ℕ, (cy ^ n).1 =
          LaurentPolynomial.C (G0 ^ n) * LaurentPolynomial.T (-2 * (n : ℤ)) := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, Subalgebra.coe_mul, ih]
          change LaurentPolynomial.C (G0 ^ n) * LaurentPolynomial.T (-2 * (n : ℤ)) *
            (LaurentPolynomial.C G0 * LaurentPolynomial.T (-2)) = _
          rw [mul_mul_mul_comm, ← map_mul, ← pow_succ, ← LaurentPolynomial.T_add]
          congr 2; push_cast; ring
      change LaurentPolynomial.C (h.1.coeff d) * LaurentPolynomial.T d =
        LaurentPolynomial.C r * (cy ^ m).1
      have hrm : h.1.coeff d = G0 ^ m * r := hr
      rw [hrm, hcypow m, ← mul_assoc, ← map_mul, mul_comm r (G0 ^ m), hd_eq]
    have hCr_inv : (⟨LaurentPolynomial.C r, mem_asanuma_C k G0 r⟩ : C) ∈ expInvariants ψ :=
      (expInvariants_factorially_closed_mul hψ_exp (hhd_eq ▸ hd_inv) (hhd_eq ▸ hd_ne)).1
    -- Define `q₁ := r - C (r.coeff 0)`: nonzero, `q₁.coeff 0 = 0`, `C q₁ ∈ expInvariants ψ`!
    let q₁ : Poly2 k := r - MvPolynomial.C (r.coeff 0)
    have hq₁_ne : q₁ ≠ 0 := by
      intro h0
      have hr_C : r = MvPolynomial.C (r.coeff 0) := sub_eq_zero.mp h0
      apply hd_not
      refine ⟨Polynomial.C (r.coeff 0) * Polynomial.X ^ m, ?_⟩
      change Polynomial.aeval cy (Polynomial.C (r.coeff 0) * Polynomial.X ^ m) = hd
      rw [hhd_eq, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      congr 1
      apply Subtype.ext
      change algebraMap k (AmbL k) (r.coeff 0) = LaurentPolynomial.C r
      rw [algebraMap_ambL]; exact congrArg LaurentPolynomial.C hr_C.symm
    have hq₁_c0 : q₁.coeff 0 = 0 := by
      simp [q₁, sub_self]
    have hCq₁_inv : (⟨LaurentPolynomial.C q₁, mem_asanuma_C k G0 q₁⟩ : C) ∈ expInvariants ψ := by
      have heq : (⟨LaurentPolynomial.C r, mem_asanuma_C k G0 r⟩ : C) =
          ⟨LaurentPolynomial.C q₁, mem_asanuma_C k G0 q₁⟩ + algebraMap k C (r.coeff 0) := by
        apply Subtype.ext
        change LaurentPolynomial.C r =
          LaurentPolynomial.C (r - MvPolynomial.C (r.coeff 0)) + algebraMap k (AmbL k) (r.coeff 0)
        rw [map_sub, algebraMap_ambL, sub_add_cancel]
      change ψ _ = Polynomial.C _
      have h1 : ψ ⟨LaurentPolynomial.C q₁, mem_asanuma_C k G0 q₁⟩ + Polynomial.C (algebraMap k C (r.coeff 0)) =
          Polynomial.C ⟨LaurentPolynomial.C q₁, mem_asanuma_C k G0 q₁⟩ + Polynomial.C (algebraMap k C (r.coeff 0)) := by
        calc ψ ⟨LaurentPolynomial.C q₁, mem_asanuma_C k G0 q₁⟩ + Polynomial.C (algebraMap k C (r.coeff 0))
            = ψ (⟨LaurentPolynomial.C q₁, mem_asanuma_C k G0 q₁⟩ + algebraMap k C (r.coeff 0)) := by
                rw [map_add, ψ.commutes]; rfl
          _ = ψ ⟨LaurentPolynomial.C r, mem_asanuma_C k G0 r⟩ := by rw [← heq]
          _ = Polynomial.C ⟨LaurentPolynomial.C r, mem_asanuma_C k G0 r⟩ := hCr_inv
          _ = Polynomial.C ⟨LaurentPolynomial.C q₁, mem_asanuma_C k G0 q₁⟩ +
                Polynomial.C (algebraMap k C (r.coeff 0)) := by rw [heq, map_add]
      apply Polynomial.ext; intro j
      have hj := congrArg (fun P : C[X] ↦ (P.coeff j).1) h1
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Subalgebra.coe_add, Subalgebra.coe_add] at hj
      exact Subtype.ext (add_right_cancel hj)
    -- Factor `q₁` in UFD `Poly2 k` to get a prime factor `f ∣ q₁` with `f.coeff 0 = 0`!
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hq₁_ne
    have hev0 : ∀ Q : Poly2 k, MvPolynomial.eval ![0, 0] Q = Q.coeff 0 := by
      intro Q
      induction Q using MvPolynomial.induction_on' with
      | add a b ha hb => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb]
      | monomial e c =>
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.coeff_monomial]
        by_cases he : e = 0
        · subst he; simp
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he]
          by_cases h0 : e 0 = 0
          · have h1 : e 1 ≠ 0 := fun h1 ↦ he (by ext i; fin_cases i <;> simp [h0, h1])
            simp [zero_pow h1]
          · simp [zero_pow h0]
    have hprod0 : MvPolynomial.eval ![0, 0] (UniqueFactorizationMonoid.factors q₁).prod = 0 := by
      have h1 := congrArg (MvPolynomial.eval ![0, 0]) hu
      rw [map_mul, hev0 q₁, hq₁_c0] at h1
      have hu_unit : IsUnit (MvPolynomial.eval ![0, 0] (u : Poly2 k)) := u.isUnit.map (MvPolynomial.eval ![0, 0])
      exact (mul_eq_zero.mp h1).resolve_right hu_unit.ne_zero
    have hex_f : ∃ f ∈ UniqueFactorizationMonoid.factors q₁, f.coeff 0 = 0 := by
      have hmult : ((UniqueFactorizationMonoid.factors q₁).map (MvPolynomial.eval ![0, 0])).prod = 0 := by
        simpa [map_multiset_prod] using hprod0
      have h0mem : (0 : k) ∈ (UniqueFactorizationMonoid.factors q₁).map (MvPolynomial.eval ![0, 0]) :=
        Multiset.prod_eq_zero_iff.mp hmult
      obtain ⟨f, hf_mem, hf_ev⟩ := Multiset.mem_map.mp h0mem
      exact ⟨f, hf_mem, (hev0 f).symm.trans hf_ev⟩
    obtain ⟨f, hf_mem, hf_c0⟩ := hex_f
    have hf_prime : Prime f := UniqueFactorizationMonoid.prime_of_factor f hf_mem
    have hf_dvd_q1 : f ∣ q₁ := by
      have h1 : f ∣ (UniqueFactorizationMonoid.factors q₁).prod := Multiset.dvd_prod hf_mem
      exact h1.trans ⟨(u : Poly2 k), hu.symm⟩
    let cf : C := ⟨LaurentPolynomial.C f, mem_asanuma_C k G0 f⟩
    have hcf_inv : cf ∈ expInvariants ψ := by
      obtain ⟨w, hw⟩ := hf_dvd_q1
      have hmul : (⟨LaurentPolynomial.C q₁, mem_asanuma_C k G0 q₁⟩ : C) =
          cf * ⟨LaurentPolynomial.C w, mem_asanuma_C k G0 w⟩ := by
        apply Subtype.ext; change LaurentPolynomial.C q₁ = LaurentPolynomial.C f * LaurentPolynomial.C w
        rw [hw, map_mul]
      have hCq₁_ne : (⟨LaurentPolynomial.C q₁, mem_asanuma_C k G0 q₁⟩ : C) ≠ 0 := by
        intro h0
        have hc := congrArg (fun a : C ↦ a.1.coeff 0) h0
        change (LaurentPolynomial.C q₁).coeff 0 = 0 at hc
        rw [LaurentPolynomial.C_apply] at hc; simp at hc; exact hq₁_ne hc
      exact (expInvariants_factorially_closed_mul hψ_exp (hmul ▸ hCq₁_inv) (hmul ▸ hCq₁_ne)).1
    -- Step 4: Branch on `f ∣ G0` (Case I) vs `¬ f ∣ G0` (Subcase IIa)!
    by_cases hfdvd : f ∣ G0
    · -- `G0 = P0 ^ p` with `P0 = Z^p + T^(p+1)` irreducible!
      let P0 : Poly2 k := MvPolynomial.X 0 ^ p + MvPolynomial.X 1 ^ (p + 1)
      have hG0_eq : G0 = P0 ^ p := by
        simp only [G0, asanumaG0, P0, add_pow_char (p := p), ← pow_mul, pow_two, mul_comm (p + 1) p]
      have hf_dvd_P0 : f ∣ P0 := hf_prime.dvd_of_dvd_pow (hG0_eq ▸ hfdvd)
      obtain ⟨v, hv⟩ := hf_dvd_P0
      have hv_unit : IsUnit v :=
        ((zp_add_tpp1_irreducible (k := k) p).isUnit_or_isUnit hv).resolve_left hf_prime.not_isUnit
      obtain ⟨v_inv, hv_inv⟩ := isUnit_iff_exists_inv.mp hv_unit
      have hCv_inv : (⟨LaurentPolynomial.C v, mem_asanuma_C k G0 v⟩ : C) ∈ expInvariants ψ := by
        have h1 : (⟨LaurentPolynomial.C v, mem_asanuma_C k G0 v⟩ : C) *
            ⟨LaurentPolynomial.C v_inv, mem_asanuma_C k G0 v_inv⟩ = 1 := by
          apply Subtype.ext
          change LaurentPolynomial.C v * LaurentPolynomial.C v_inv = 1
          rw [← map_mul, hv_inv, map_one]
        exact (expInvariants_factorially_closed_mul hψ_exp
          (h1 ▸ (expInvariants ψ).one_mem) (h1 ▸ one_ne_zero)).1
      have hCP0_inv : (⟨LaurentPolynomial.C P0, mem_asanuma_C k G0 P0⟩ : C) ∈ expInvariants ψ := by
        have h1 : (⟨LaurentPolynomial.C P0, mem_asanuma_C k G0 P0⟩ : C) =
            cf * ⟨LaurentPolynomial.C v, mem_asanuma_C k G0 v⟩ := by
          apply Subtype.ext; change LaurentPolynomial.C P0 = LaurentPolynomial.C f * LaurentPolynomial.C v
          rw [hv, map_mul]
        rw [h1]; exact (expInvariants ψ).mul_mem hcf_inv hCv_inv
      have hCG0_inv : (⟨LaurentPolynomial.C G0, mem_asanuma_C k G0 G0⟩ : C) ∈ expInvariants ψ := by
        have h1 : (⟨LaurentPolynomial.C G0, mem_asanuma_C k G0 G0⟩ : C) =
            (⟨LaurentPolynomial.C P0, mem_asanuma_C k G0 P0⟩ : C) ^ p := by
          apply Subtype.ext
          have hpow : ∀ n : ℕ, (⟨LaurentPolynomial.C P0, mem_asanuma_C k G0 P0⟩ ^ n : C).1 =
              LaurentPolynomial.C (P0 ^ n) := fun n ↦ by
            induction n with
            | zero => simp
            | succ n ih => rw [pow_succ, Subalgebra.coe_mul, ih, pow_succ, map_mul]
          change LaurentPolynomial.C G0 = (⟨LaurentPolynomial.C P0, mem_asanuma_C k G0 P0⟩ ^ p : C).1
          rw [hpow p, hG0_eq]
        rw [h1]; exact (expInvariants ψ).pow_mem hCP0_inv p
      have hrel_C : cx ^ 2 * cy = ⟨LaurentPolynomial.C G0, mem_asanuma_C k G0 G0⟩ := by
        apply Subtype.ext; exact asanuma_rel k G0
      have hCG0_ne : (⟨LaurentPolynomial.C G0, mem_asanuma_C k G0 G0⟩ : C) ≠ 0 := by
        intro h0
        have hc := congrArg (fun a : C ↦ a.1.coeff 0) h0
        change (LaurentPolynomial.C G0).coeff 0 = 0 at hc
        rw [LaurentPolynomial.C_apply] at hc; simp at hc; exact hG0 hc
      have hcx2_inv : cx ^ 2 ∈ expInvariants ψ :=
        (expInvariants_factorially_closed_mul hψ_exp (hrel_C ▸ hCG0_inv) (hrel_C ▸ hCG0_ne)).1
      have hcx2_ne : cx ^ 2 ≠ 0 := fun h0 ↦ hCG0_ne (by rw [← hrel_C, h0, zero_mul])
      have hcx_inv : cx ∈ expInvariants ψ := by
        rw [pow_two] at hcx2_inv hcx2_ne
        exact (expInvariants_factorially_closed_mul hψ_exp hcx2_inv hcx2_ne).1
      exact no_expMap_fixing_x_and_y (R := W) (p := p) (asanumaWrap_adjoin_top G0) hW_rel_pow
        hψW_exp hψW_nt (mem_expInvariants_conj eW ψ cx hcx_inv) (mem_expInvariants_conj eW ψ cy hcy_ψ)
    · -- Subcase IIa: `¬ f ∣ G0` → apply `no_expMap_C_subcase_IIa`!
      exact no_expMap_C_subcase_IIa hf_prime hf_c0 hfdvd hψ_exp hψ_nt hcy_ψ hcf_inv

end FAdicAndDual3

/-- **Neena Gupta (2014)**: For every prime `p`, the 3-variable polynomial ring over `ZMod p`
is NOT cancellative. -/
theorem zariski_cancellation_problem.variants.false_pos_card
    (p : ℕ) [hp : Fact p.Prime] {ι : Type*} [Fintype ι] (hι : Fintype.card ι = 3) :
    ¬ IsCancellative (ZMod p) (MvPolynomial ι (ZMod p)) := by
  intro hcan
  let k := ZMod p
  let F := asanumaF k p
  let B := AsanumaSubalg k F
  have hF0 : F ≠ 0 := asanumaF_ne_zero k p
  have hFT_B : Algebra.FiniteType k B := asanuma_finiteType k F
  -- Lift `B` to the universe level of `B` quantified in `IsCancellative`!
  let BU := ULift B
  let eU : BU ≃ₐ[k] B :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun ⟨_⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hFT_BU : Algebra.FiniteType k BU := Algebra.FiniteType.equiv hFT_B eU.symm
  -- Equivalence `ι ≃ Fin 3` and `MvPolynomial ι k ≃ₐ[k] MvPolynomial (Fin 3) k`
  let eι : ι ≃ Fin 3 := (Fintype.equivFin ι).trans (finCongr hι)
  let e3 : MvPolynomial ι k ≃ₐ[k] MvPolynomial (Fin 3) k := MvPolynomial.renameEquiv k eι
  -- `MvPolynomial ι k [X] ≃ₐ[k] B[X] ≃ₐ[k] BU[X]` via `asanuma_stably_poly`
  obtain ⟨eStab⟩ := asanuma_stably_poly k p
  let ePoly34 : (MvPolynomial (Fin 3) k)[X] ≃ₐ[k] MvPolynomial (Fin 4) k :=
    (MvPolynomial.finSuccEquiv k 3).symm
  let ePoly : (MvPolynomial ι k)[X] ≃ₐ[k] BU[X] :=
    ((Polynomial.mapAlgEquiv e3).trans ePoly34).trans (eStab.symm.trans (Polynomial.mapAlgEquiv eU.symm))
  -- Apply `hcan` to `BU` to obtain `MvPolynomial (Fin 3) k ≃ₐ[k] B`!
  obtain ⟨eB⟩ := hcan (B := BU) ⟨ePoly⟩
  let e3B : MvPolynomial (Fin 3) k ≃ₐ[k] B := (e3.symm.trans eB).trans eU
  -- Contradiction: every nontrivial exponential map on `B` has invariants `≤ adjoinXZT k F < ⊤`!
  refine not_algEquiv_mvPoly3_of_invariants_lt (adjoinXZT_ne_top hF0) (fun φ hφ hnt ↦ ?_) ⟨e3B⟩
  by_contra hnot
  obtain ⟨φ₁, hφ₁_exp, hφ₁_nt, hy₁⟩ := exists_expMap_fixing_y_of_not_le_xzt hF0 hφ hnt hnot
  obtain ⟨φ₂, hφ₂_exp, hφ₂_nt, hy₂⟩ := homog2_expMap p hφ₁_exp hφ₁_nt hy₁
  exact no_expMap_C_fixing_y hφ₂_exp hφ₂_nt hy₂

end Arxiv2208_14736
