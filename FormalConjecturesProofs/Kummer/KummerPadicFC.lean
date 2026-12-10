module

public import FormalConjecturesProofs.IrregularPrimesFC
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Kummer's criterion from the relative class number formula (FC-P42, rung K7)

`RegularPrimes.KummerCriterionMp` (in `IrregularPrimesFC`) is the forward half of Kummer's
criterion: a regular prime `p` divides no numerator of `B_k`, `k = 2, 4, …, p - 3`. This module
derives it, with no other hypothesis, from one named Prop:

* `KummerPadicFC.HMinusFormula`: the relative class number formula for `K = ℚ(ζ_p)`,
  `h(K) / h(K⁺) = 2p ∏_{χ odd} |B_{1,χ} / 2|` (Washington, *Cyclotomic Fields*, Thm 4.17, with
  `Q = 1`, `w = 2p`), where `K⁺ = NumberField.maximalRealSubfield K`,
  `B_{1,χ} = (1/p) ∑_{a=1}^{p-1} a χ(a)` (`KummerPadicFC.B1`), and `χ` runs over the odd `DirichletCharacter ℂ p`.

Main result: `KummerPadicFC.kummerCriterionMp_of_hMinusFormula`.

## Route (own write-up of the classical p-adic step, no class field theory)

Fix a generator `g` of `(ZMod p)ˣ`, `p = 2m + 1`, and `r_i = (g^i mod p) ∈ [1, p-1]`.
For an odd `χ`, `p B_{1,χ} = ∑_{i<2m} r_i χ(g)^i = G(χ(g))` with `G = ∑_{d<m} (r_d - r_{d+m}) X^d`
(because `χ(g)^m = χ(-1) = -1`). So `∏_{χ odd} p B_{1,χ} = ∏_{ξ^m = -1} G(ξ)`, and this product is
the integer `N = det` of the `m × m` negacyclic matrix of `G` (`det_eq_prod`: the Vandermonde matrix
of the roots of `X^m + 1` diagonalises it, over any commutative ring where that Vandermonde
determinant is a unit).

* Over `ℂ` (`prod_odd_eq`): the odd characters are exactly `χ_j`, `χ_j(g) = ζ_{p-1}^{2j+1}`, so
  `∏_{χ odd} |B_{1,χ}/2| = |N| / (2p)^m`.
* Over `ZMod (p^m)` (`det_zmod`): the roots `τ^{2j+1}` with `τ = g^{p^{m-1}}` (a Teichmüller-type
  lift) give `N ≡ ∏_{j<m} S(n_j) (mod p^m)`, `S(n) = ∑_{a<p} a^n`, `n_j = 1 + p^{m-1}(2j+1)`.
  For `j < m - 1`, `p ∣ S(n_j)` (`p - 1 ∤ n_j`); for `2j + 1 = k - 1`, Faulhaber gives
  `S(n) ≡ p B_n (mod p²)` and Kummer's congruence (`kummer_transfer`, from the Voronoi congruence
  already in `IrregularPrimesFC`) gives `p ∣ B_n` from `p ∣ B_k`. Hence `p^m ∣ N`.

Then `h · 2^m = 2p |N/p^m| h⁺`, so `p ∣ h`, contradicting regularity.

Clean-room: no code from other formalizations; reuses only this repository's
`IrregularPrimesFC` (Voronoi, Faulhaber) and Mathlib.
-/

set_option autoImplicit false

@[expose] public section

open Finset

namespace KummerPadicFC

/-- The first generalised Bernoulli number `B₁χ = (1/p) ∑_{a=1}^{p-1} a χ(a)` (same body as
`KummerOddLValues.B1` of rung K3, so the two agree by `rfl`). -/
noncomputable def B1 {p : ℕ} (χ : DirichletCharacter ℂ p) : ℂ :=
  (1 / (p : ℂ)) * ∑ a ∈ Finset.Ico 1 p, (a : ℂ) * χ (a : ZMod p)

open scoped Classical in
/-- **The relative class number formula** for `ℚ(ζ_p)` (Washington, Thm 4.17, with `Q = 1`,
`w = 2p`): `h / h⁺ = 2p ∏_{χ odd} |B_{1,χ} / 2|`. Named Prop, not proved here. -/
def HMinusFormula : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    ((NumberField.classNumber (CyclotomicField p ℚ) : ℝ) /
      (NumberField.classNumber (NumberField.maximalRealSubfield (CyclotomicField p ℚ)) : ℝ)) =
    2 * p * ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p => χ.Odd), ‖B1 χ / 2‖

variable {R : Type*} [CommRing R]

def negacyclic (m : ℕ) (c : ℕ → ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  fun k i => if (i : ℕ) ≤ k then c (k - i) else -c (k + m - i)

def evalG (m : ℕ) (c : ℕ → ℤ) (t : R) : R := ∑ d ∈ range m, (c d : R) * t ^ d

lemma row_eval (m : ℕ) (c : ℕ → ℤ) (t : R) (ht : t ^ m = -1) (i : Fin m) :
    ∑ k : Fin m, t ^ (k : ℕ) * ((negacyclic m c k i : ℤ) : R) = evalG m c t * t ^ (i : ℕ) := by
  obtain ⟨i, hi⟩ := i
  simp only [negacyclic, evalG]
  rw [Fin.sum_univ_eq_sum_range (fun k => t ^ k * (((if i ≤ k then c (k - i) else -c (k + m - i)) : ℤ) : R)) m]
  have hm : m = i + (m - i) := by omega
  have hm' : m = (m - i) + i := by omega
  conv_lhs => rw [hm, sum_range_add]
  conv_rhs => rw [hm', sum_range_add, add_mul]
  rw [add_comm]
  congr 1
  · rw [sum_mul]
    refine sum_congr rfl fun d hd => ?_
    rw [mem_range] at hd
    rw [ite_eq_left (show i ≤ i + d by omega), show i + d - i = d by omega, pow_add]; ring
  · rw [sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [ite_eq_right (by omega), show k + (i + (m - i)) - i = m - i + k by omega]
    have : t ^ (m - i + k + i) = - t ^ k := by
      rw [show m - i + k + i = m + k by omega, pow_add, ht]; ring
    rw [mul_assoc, ← pow_add, this]
    push_cast; ring

lemma det_eq_prod (m : ℕ) (c : ℕ → ℤ) (t : Fin m → R) (ht : ∀ j, t j ^ m = -1)
    (hV : IsUnit (Matrix.vandermonde t).det) :
    (((negacyclic m c).det : ℤ) : R) = ∏ j, evalG m c (t j) := by
  set M := (negacyclic m c).map (Int.castRingHom R) with hM
  have key : Matrix.vandermonde t * M = Matrix.diagonal (fun j => evalG m c (t j)) * Matrix.vandermonde t := by
    ext j i
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [Matrix.vandermonde_apply, hM, Matrix.map_apply, eq_intCast]
    exact row_eval m c (t j) (ht j) i
  have hdet := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm (∏ j, _)] at hdet
  have := hV.mul_left_cancel hdet
  rw [← this, hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

variable {p : ℕ} [hp : Fact p.Prime]

lemma sum_units_eq_sum_pow {M : Type*} [AddCommMonoid M] {g : (ZMod p)ˣ}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (f : (ZMod p)ˣ → M) :
    ∑ x, f x = ∑ i ∈ range (p - 1), f (g ^ i) := by
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  symm
  refine sum_nbij (fun i => g ^ i) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj hij
    rw [coe_range, ← hord] at hi hj
    exact pow_injOn_Iio_orderOf hi hj hij
  · intro x _
    have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
    obtain ⟨n, hn, rfl⟩ := (hfin.mem_powers_iff_mem_range_orderOf (y := x)).mp
      ((hfin.mem_powers_iff_mem_zpowers).mpr (hg x)) |> fun h => by
        simpa using h
    exact ⟨n, by simpa [hord] using hn, rfl⟩

lemma sum_range_eq_sum_units {M : Type*} [AddCommMonoid M] (h : ℕ → M) (h0 : h 0 = 0) :
    ∑ a ∈ range p, h a = ∑ x : (ZMod p)ˣ, h (x : ZMod p).val := by
  rw [← sum_erase (range p) h0]
  symm
  refine sum_bij' (fun x _ => (x : ZMod p).val)
    (fun a ha => Units.mk0 (a : ZMod p) ?_) ?_ (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · rw [mem_erase, mem_range] at ha
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => ha.1 (Nat.eq_zero_of_dvd_of_lt hd ha.2)
  · intro x _
    rw [mem_erase, mem_range]
    exact ⟨(ZMod.val_ne_zero _).mpr x.ne_zero, ZMod.val_lt _⟩
  · intro x _
    ext; simp
  · intro a ha
    rw [mem_erase, mem_range] at ha
    simp [ZMod.val_cast_of_lt ha.2]

lemma sum_range_eq_sum_zmod {M : Type*} [AddCommMonoid M] (h : ZMod p → M) :
    ∑ a ∈ range p, h (a : ZMod p) = ∑ x : ZMod p, h x := by
  refine sum_nbij' (fun a => (a : ZMod p)) (fun x => x.val) (fun _ _ => mem_univ _) ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro x _; simp [ZMod.val_lt]
  · intro a ha; simp [ZMod.val_cast_of_lt (mem_range.mp ha)]
  · intro x _; simp


/-! ### The Teichmüller-type roots in `ZMod (p ^ m)` -/

section ZModSide

variable (p) in
/-- `r i = (g^i mod p)` as a natural number in `[1, p-1]`. -/
noncomputable def rr (g : (ZMod p)ˣ) (i : ℕ) : ℕ := ((g ^ i : (ZMod p)ˣ) : ZMod p).val

variable (p) in
noncomputable def cc (m : ℕ) (g : (ZMod p)ˣ) (d : ℕ) : ℤ := (rr p g d : ℤ) - rr p g (d + m)

lemma evalG_eq (m : ℕ) (g : (ZMod p)ˣ) {R : Type*} [CommRing R] (t : R) (ht : t ^ m = -1) :
    evalG m (cc p m g) t = ∑ i ∈ range (m + m), (rr p g i : R) * t ^ i := by
  rw [sum_range_add, evalG, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [cc]; push_cast
  rw [add_comm m d, pow_add, ht]; ring

lemma isUnit_intCast_of_not_dvd {m : ℕ} {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    IsUnit (a : ZMod (p ^ m)) := by
  have h1 : IsCoprime ((p : ℤ)) a := (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr ha
  obtain ⟨u, v, h⟩ := (h1.symm.pow_right (n := m))
  refine IsUnit.of_mul_eq_one (u : ZMod (p ^ m)) ?_
  have := congrArg (Int.cast : ℤ → ZMod (p ^ m)) h
  push_cast at this
  rw [show ((p : ZMod (p ^ m)) ^ m) = ((p ^ m : ℕ) : ZMod (p ^ m)) by push_cast; rfl,
    ZMod.natCast_self, mul_zero, add_zero] at this
  rw [mul_comm]; exact this

/-- `S n = ∑_{a < p} a ^ n`. -/
def S (p n : ℕ) : ℤ := ∑ a ∈ range p, (a : ℤ) ^ n

lemma g_pow_half {m : ℕ} (hm : p = 2 * m + 1) {g : (ZMod p)ˣ}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) : ((g : ZMod p)) ^ m = -1 := by
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have h1 : ((g : ZMod p) ^ m) * ((g : ZMod p) ^ m) = 1 := by
    rw [← pow_add, show m + m = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one g.ne_zero
  rcases mul_self_eq_one_iff.mp h1 with h | h
  · exfalso
    have : g ^ m = 1 := Units.ext (by push_cast; exact h)
    have hd := orderOf_dvd_of_pow_eq_one this
    rw [hord] at hd
    have : m = 0 := by
      by_contra h0
      have := Nat.le_of_dvd (by omega) hd; omega
    subst this; simp at hm; subst hm
    exact absurd hp.out (by decide)
  · exact h

variable (p) in
/-- The Teichmüller-type lift `τ = g'^{p^{m-1}}` in `ZMod (p^m)`. -/
noncomputable def tau (m : ℕ) (g : (ZMod p)ˣ) : ZMod (p ^ m) :=
  (((g : ZMod p).val : ℤ) ^ (p ^ (m - 1)) : ℤ)

lemma pow_tau_eq (m : ℕ) (hm1 : 1 ≤ m) (g : (ZMod p)ˣ) (i : ℕ) :
    tau p m g ^ i = (((rr p g i : ℤ) ^ (p ^ (m - 1)) : ℤ) : ZMod (p ^ m)) := by
  have hdvd : ((p : ℕ) : ℤ) ∣ ((g : ZMod p).val : ℤ) ^ i - (rr p g i : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, rr, ZMod.natCast_zmod_val]
    push_cast; ring
  have h2 := dvd_sub_pow_of_dvd_sub (R := ℤ) (k := m - 1) hdvd
  rw [show m - 1 + 1 = m by omega] at h2
  rw [tau, ← Int.cast_pow, ← pow_mul, mul_comm, pow_mul]
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact_mod_cast h2

lemma tau_pow_half (m : ℕ) (hm : p = 2 * m + 1) (hm1 : 1 ≤ m) {g : (ZMod p)ˣ}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) : tau p m g ^ m = -1 := by
  set x := tau p m g ^ m with hx
  set g' := (g : ZMod p).val with hg'
  have hcop : g'.Coprime (p ^ m) := by
    refine Nat.Coprime.pow_right _ ?_
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out]
    intro hd
    have : ((g' : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [hg', ZMod.natCast_zmod_val] at this
    exact g.ne_zero this
  have htot := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime_pow hp.out (by omega)] at htot
  have hsq : x * x = 1 := by
    rw [hx, ← pow_add, tau, ← Int.cast_pow, ← pow_mul]
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr htot
    push_cast at this
    rw [show p ^ (m - 1) * (m + m) = p ^ (m - 1) * (p - 1) by congr 1; omega]
    exact_mod_cast this
  -- `x - 1` is a unit: its reduction mod `p` is `-2`
  have hunit : IsUnit (x - 1) := by
    have : x - 1 = (((g' : ℤ) ^ (p ^ (m - 1) * m) - 1 : ℤ) : ZMod (p ^ m)) := by
      rw [hx, tau]; push_cast; rw [← pow_mul]
    rw [this]
    apply isUnit_intCast_of_not_dvd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hg', ZMod.natCast_zmod_val, pow_mul, ZMod.pow_card_pow, g_pow_half hm hg]
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -h
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have : (x - 1) * (x + 1) = 0 := by linear_combination hsq
  have := (hunit.mul_right_eq_zero).mp this
  linear_combination this

lemma sum_rr_tau (m : ℕ) (hm : p = 2 * m + 1) (hm1 : 1 ≤ m) {g : (ZMod p)ˣ}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (e : ℕ) :
    ∑ i ∈ range (m + m), (rr p g i : ZMod (p ^ m)) * (tau p m g ^ e) ^ i =
      ((S p (1 + p ^ (m - 1) * e) : ℤ) : ZMod (p ^ m)) := by
  have h1 : ∀ i, (rr p g i : ZMod (p ^ m)) * (tau p m g ^ e) ^ i =
      (rr p g i : ZMod (p ^ m)) ^ (1 + p ^ (m - 1) * e) := by
    intro i
    rw [← pow_mul, mul_comm e i, pow_mul, pow_tau_eq m hm1 g i]
    push_cast
    rw [← pow_mul, pow_add, pow_one]
  simp_rw [h1]
  rw [show m + m = p - 1 by omega]
  have h2 := sum_units_eq_sum_pow hg (fun x : (ZMod p)ˣ =>
    (((x : ZMod p).val : ZMod (p ^ m))) ^ (1 + p ^ (m - 1) * e))
  rw [show (∑ i ∈ range (p - 1), (rr p g i : ZMod (p ^ m)) ^ (1 + p ^ (m - 1) * e)) =
      ∑ i ∈ range (p - 1), (((g ^ i : (ZMod p)ˣ) : ZMod p).val : ZMod (p ^ m)) ^
        (1 + p ^ (m - 1) * e) from rfl, ← h2]
  rw [← sum_range_eq_sum_units (fun a : ℕ => (a : ZMod (p ^ m)) ^ (1 + p ^ (m - 1) * e))
    (by simp)]
  simp [S]

variable (p) in
noncomputable def tt (m : ℕ) (g : (ZMod p)ˣ) (j : Fin m) : ZMod (p ^ m) :=
  tau p m g ^ (2 * (j : ℕ) + 1)

lemma tt_pow_half (m : ℕ) (hm : p = 2 * m + 1) (hm1 : 1 ≤ m) {g : (ZMod p)ˣ}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (j : Fin m) : tt p m g j ^ m = -1 := by
  rw [tt, ← pow_mul, mul_comm, pow_mul, tau_pow_half m hm hm1 hg, pow_succ, pow_mul]
  simp

lemma isUnit_vandermonde_tt (m : ℕ) (hm : p = 2 * m + 1) (hm1 : 1 ≤ m) {g : (ZMod p)ˣ}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) : IsUnit (Matrix.vandermonde (tt p m g)).det := by
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  rw [Matrix.det_vandermonde]
  refine IsUnit.prod_iff.mpr fun i _ => IsUnit.prod_iff.mpr fun j hj => ?_
  rw [Finset.mem_Ioi] at hj
  have : tt p m g j - tt p m g i =
      ((((g : ZMod p).val : ℤ) ^ (p ^ (m - 1) * (2 * (j : ℕ) + 1)) -
        ((g : ZMod p).val : ℤ) ^ (p ^ (m - 1) * (2 * (i : ℕ) + 1)) : ℤ) : ZMod (p ^ m)) := by
    simp only [tt, tau]; push_cast; rw [← pow_mul, ← pow_mul]
  rw [this]
  apply isUnit_intCast_of_not_dvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, pow_mul, pow_mul, ZMod.pow_card_pow, sub_eq_zero]
  intro h
  have h' : g ^ (2 * (j : ℕ) + 1) = g ^ (2 * (i : ℕ) + 1) := Units.ext (by push_cast; exact h)
  have := pow_injOn_Iio_orderOf (x := g) (by rw [Set.mem_Iio, hord]; omega)
    (by rw [Set.mem_Iio, hord]; omega) h'
  have : (j : ℕ) = i := by omega
  exact absurd (Fin.ext this) (ne_of_gt hj)

theorem det_zmod (m : ℕ) (hm : p = 2 * m + 1) (hm1 : 1 ≤ m) {g : (ZMod p)ˣ}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    (((negacyclic m (cc p m g)).det : ℤ) : ZMod (p ^ m)) =
      ∏ j : Fin m, ((S p (1 + p ^ (m - 1) * (2 * (j : ℕ) + 1)) : ℤ) : ZMod (p ^ m)) := by
  rw [det_eq_prod m _ (tt p m g) (tt_pow_half m hm hm1 hg) (isUnit_vandermonde_tt m hm hm1 hg)]
  refine prod_congr rfl fun j _ => ?_
  rw [evalG_eq m g _ (tt_pow_half m hm hm1 hg j), tt, sum_rr_tau m hm hm1 hg]

end ZModSide

/-! ### The `p`-adic size of the factors -/

section PAdic

open IrregularPrimesFC

omit hp in
lemma modEq_exp {m e : ℕ} (hp1 : 2 ≤ p) : 1 + p ^ (m - 1) * e ≡ 1 + e [MOD p - 1] := by
  have h1 : p ≡ 1 [MOD p - 1] := by
    rw [Nat.ModEq, Nat.mod_eq_sub_mod (by omega), show p - (p - 1) = 1 by omega]
  have := (h1.pow (m - 1)).mul_right e
  rw [one_pow, one_mul] at this
  exact this.add_left 1

lemma p_dvd_S {m j : ℕ} (hj : 2 * j + 2 < p - 1) :
    (p : ℤ) ∣ S p (1 + p ^ (m - 1) * (2 * j + 1)) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, S]
  push_cast
  rw [sum_range_eq_sum_zmod (fun x : ZMod p => x ^ (1 + p ^ (m - 1) * (2 * j + 1)))]
  have hrw : ∀ x : ZMod p, x ^ (1 + p ^ (m - 1) * (2 * j + 1)) = x ^ (2 * j + 2) := fun x =>
    zmod_pow_eq_pow x (by omega) (by omega)
      ((modEq_exp (m := m) (e := 2 * j + 1) hp.out.two_le).trans (by rw [show 1 + (2 * j + 1) = 2 * j + 2 by ring]))
  simp_rw [hrw]
  exact FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) _ (by rw [ZMod.card]; exact hj)

/-- **Kummer's congruence**, transfer direction: `p ∣ B_k / k ⇒ p ∣ B_n / n` for
`n ≡ k (mod p - 1)`, `p - 1 ∤ k`. -/
theorem kummer_transfer (hp5 : 5 ≤ p) {n k : ℕ} (hn : Even n) (hk : Even k) (hn0 : n ≠ 0)
    (hk0 : k ≠ 0) (hpk : ¬ (p - 1) ∣ k) (hnk : n ≡ k [MOD p - 1])
    (hdiv : ‖((bernoulli k / k : ℚ) : ℚ_[p])‖ < 1) :
    ‖((bernoulli n / n : ℚ) : ℚ_[p])‖ < 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hpn : ¬ (p - 1) ∣ n := fun h => hpk ((Nat.modEq_zero_iff_dvd.mp
    (hnk.symm.trans (Nat.modEq_zero_iff_dvd.mpr h))))
  have hn2 : 2 ≤ n := by obtain ⟨j, hj⟩ := hn; omega
  have hk2 : 2 ≤ k := by obtain ⟨j, hj⟩ := hk; omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  set a := (g : ZMod p).val with ha
  have hacast : (a : ZMod p) = g := ZMod.natCast_zmod_val _
  have hacop : a.Coprime p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out]
    intro hdvd
    have : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hdvd
    rw [hacast] at this; exact g.ne_zero this
  have hgn : ¬ (p : ℤ) ∣ (a : ℤ) ^ n - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hacast, sub_eq_zero]
    intro h1
    have : g ^ n = 1 := Units.ext (by push_cast; exact h1)
    exact hpn (hord ▸ orderOf_dvd_of_pow_eq_one this)
  set s := padicValNat p n + padicValNat p k + 1
  have hs : 1 ≤ s := by omega
  have hVn := norm_voronoi_le (p := p) hp5 hs hn hn0 (by omega) hacop
  have hVk := norm_voronoi_le (p := p) hp5 hs hk hk0 (by omega) hacop
  have hBk : ‖((a : ℚ_[p]) ^ k - 1) * (bernoulli k : ℚ_[p]) / (k : ℚ_[p])‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    have h1 : ‖(a : ℚ_[p]) ^ k - 1‖ ≤ 1 := by
      have := Padic.norm_int_le_one (p := p) ((a : ℤ) ^ k - 1); push_cast at this; exact this
    have h2 := norm_le_inv_of_lt_one hdiv
    push_cast at h2
    rw [mul_div_assoc, norm_mul]
    calc ‖(a : ℚ_[p]) ^ k - 1‖ * ‖(bernoulli k : ℚ_[p]) / k‖ ≤ 1 * (p : ℝ) ^ (-1 : ℤ) := by
          gcongr
      _ = _ := one_mul _
  have hTk : ‖(vT p a s k : ℚ_[p])‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    have := norm_sub_le_max (((a : ℚ_[p]) ^ k - 1) * (bernoulli k : ℚ_[p]) / (k : ℚ_[p]))
      (((a : ℚ_[p]) ^ k - 1) * (bernoulli k : ℚ_[p]) / (k : ℚ_[p]) - (vT p a s k : ℚ_[p]))
    rw [sub_sub_cancel] at this
    exact this.trans (max_le hBk hVk)
  have hTnk : ‖((vT p a s n - vT p a s k : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    have := (Padic.norm_int_le_pow_iff_dvd (p := p) (vT p a s n - vT p a s k) 1).mpr
      (by rw [pow_one]; exact dvd_vT_sub hn2 hk2 hnk)
    simpa using this
  have hTn : ‖(vT p a s n : ℚ_[p])‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    have := norm_sub_le_max ((vT p a s n - vT p a s k : ℤ) : ℚ_[p]) (-(vT p a s k : ℚ_[p]))
    push_cast at this
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
    exact this.trans (max_le (by push_cast at hTnk; exact hTnk) hTk)
  have hBn : ‖((a : ℚ_[p]) ^ n - 1) * (bernoulli n : ℚ_[p]) / (n : ℚ_[p])‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
    have := norm_sub_le_max (((a : ℚ_[p]) ^ n - 1) * (bernoulli n : ℚ_[p]) / (n : ℚ_[p]) - (vT p a s n : ℚ_[p]))
      (-(vT p a s n : ℚ_[p]))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
    exact this.trans (max_le hVn hTn)
  have hu : ‖(a : ℚ_[p]) ^ n - 1‖ = 1 := by
    have h1 := Padic.norm_int_le_one (p := p) ((a : ℤ) ^ n - 1)
    have h2 : ¬ ‖(((a : ℤ) ^ n - 1 : ℤ) : ℚ_[p])‖ < 1 := by
      rw [Padic.norm_intCast_lt_one_iff]; exact hgn
    push_cast at h1 h2
    exact le_antisymm h1 (not_lt.mp h2)
  rw [mul_div_assoc, norm_mul, hu, one_mul] at hBn
  push_cast
  exact lt_of_le_of_lt hBn (zpow_lt_one_of_neg₀ (by exact_mod_cast hp.out.one_lt) (by norm_num))

lemma norm_bernoulli_lt_one_of_dvd {k : ℕ} (hdvd : (p : ℤ) ∣ (bernoulli k).num) :
    ‖(bernoulli k : ℚ_[p])‖ < 1 := by
  have hden : ¬ (p : ℤ) ∣ ((bernoulli k).den : ℤ) := by
    intro h
    have hc := (bernoulli k).reduced
    have : p ∣ Nat.gcd (bernoulli k).num.natAbs (bernoulli k).den :=
      Nat.dvd_gcd (by have := Int.natAbs_dvd_natAbs.mpr hdvd; simpa using this)
        (by exact_mod_cast h)
    rw [hc] at this
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)
  have hq : (bernoulli k : ℚ_[p]) = ((bernoulli k).num : ℚ_[p]) / ((bernoulli k).den : ℚ_[p]) := by
    have := Rat.num_div_den (bernoulli k)
    exact_mod_cast (congrArg (fun q : ℚ => (q : ℚ_[p])) this).symm
  have h1 : ‖((bernoulli k).num : ℚ_[p])‖ < 1 := Padic.norm_intCast_lt_one_iff.mpr hdvd
  have h2 : ‖(((bernoulli k).den : ℤ) : ℚ_[p])‖ = 1 := by
    have a := Padic.norm_int_le_one (p := p) ((bernoulli k).den : ℤ)
    have b : ¬ ‖(((bernoulli k).den : ℤ) : ℚ_[p])‖ < 1 := by
      rw [Padic.norm_intCast_lt_one_iff]; exact hden
    exact le_antisymm a (not_lt.mp b)
  rw [hq, norm_div]
  push_cast at h2
  rw [h2, div_one]; exact h1

lemma norm_natCast_eq_one_of_not_dvd {n : ℕ} (h : ¬ p ∣ n) : ‖(n : ℚ_[p])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr h)

/-- The factor of `χ = ω^{k-1}` is divisible by `p²` when `p ∣ B_k`. -/
theorem p_sq_dvd_S (hp5 : 5 ≤ p) {m k : ℕ} (hm : p = 2 * m + 1) (hm2 : 2 ≤ m) (hk : Even k)
    (hk2 : 2 ≤ k) (hkp : k ≤ p - 3) (hdvd : (p : ℤ) ∣ (bernoulli k).num) :
    (p : ℤ) ^ 2 ∣ S p (1 + p ^ (m - 1) * (k - 1)) := by
  set n := 1 + p ^ (m - 1) * (k - 1) with hn
  have hpodd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hk1 : Odd (k - 1) := by obtain ⟨j, hj⟩ := hk; exact ⟨j - 1, by omega⟩
  have hneven : Even n := by
    rw [hn, add_comm]; exact (Odd.mul (hpodd.pow) hk1).add_one
  have hn0 : n ≠ 0 := by omega
  have hnk : n ≡ k [MOD p - 1] := by
    have := modEq_exp (p := p) (m := m) (e := k - 1) hp.out.two_le
    rwa [show 1 + (k - 1) = k by omega] at this
  have hpk : ¬ (p - 1) ∣ k := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hkn : ‖(k : ℚ_[p])‖ = 1 :=
    norm_natCast_eq_one_of_not_dvd fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hpn : ¬ p ∣ n := by
    intro h
    have h2 : p ∣ p ^ (m - 1) * (k - 1) := Dvd.dvd.mul_right (dvd_pow_self p (show m - 1 ≠ 0 by have := hm2; omega)) _
    have := (Nat.dvd_add_right h2).mp (by rw [add_comm]; exact h)
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)
  have hnn : ‖(n : ℚ_[p])‖ = 1 := norm_natCast_eq_one_of_not_dvd hpn
  have hBk : ‖((bernoulli k / k : ℚ) : ℚ_[p])‖ < 1 := by
    push_cast; rw [norm_div, hkn, div_one]; exact norm_bernoulli_lt_one_of_dvd hdvd
  have hBn := kummer_transfer hp5 hneven hk hn0 (by omega) hpk hnk hBk
  push_cast at hBn
  rw [norm_div, hnn, div_one] at hBn
  have hBn' := norm_le_inv_of_lt_one hBn
  have hF := norm_faulhaber_sub_le (p := p) hp5 (s := 1) le_rfl hneven
  have hpB : ‖(p : ℚ_[p]) ^ 1 * (bernoulli n : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(2 * 1 : ℤ)) := by
    rw [norm_mul, norm_pow_p, show (-(2 * 1 : ℤ)) = -((1 : ℕ) : ℤ) + (-1) by norm_num,
      zpow_add₀ (by exact_mod_cast hp.out.ne_zero)]
    gcongr
  have hS : ‖((S p n : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(2 : ℤ)) := by
    have := norm_sub_le_max ((((∑ k ∈ range (p ^ 1), (k : ℚ) ^ n : ℚ)) : ℚ_[p]) - (p : ℚ_[p]) ^ 1 * (bernoulli n : ℚ_[p]))
      (-((p : ℚ_[p]) ^ 1 * (bernoulli n : ℚ_[p])))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at this
    have h3 := this.trans (max_le hF hpB)
    simp only [S, pow_one] at h3 ⊢
    push_cast at h3 ⊢
    simpa using h3
  have := (Padic.norm_int_le_pow_iff_dvd (p := p) (S p n) 2).mp (by simpa using hS)
  exact_mod_cast this

/-- `p^m` divides the product of the `m` factors `S(n_j)` when `p ∣ B_k`. -/
theorem pow_dvd_prod_S (hp5 : 5 ≤ p) {m k : ℕ} (hm : p = 2 * m + 1) (hm2 : 2 ≤ m) (hk : Even k)
    (hk2 : 2 ≤ k) (hkp : k ≤ p - 3) (hdvd : (p : ℤ) ∣ (bernoulli k).num) :
    (p : ℤ) ^ m ∣ ∏ j : Fin m, S p (1 + p ^ (m - 1) * (2 * (j : ℕ) + 1)) := by
  rw [Fin.prod_univ_eq_prod_range (fun j => S p (1 + p ^ (m - 1) * (2 * j + 1))) m]
  set f := fun j : ℕ => S p (1 + p ^ (m - 1) * (2 * j + 1)) with hf
  set j0 := (k - 2) / 2 with hj0
  have hj0k : 2 * j0 + 1 = k - 1 := by obtain ⟨i, hi⟩ := hk; omega
  have hj0m : j0 < m - 1 := by omega
  have h0mem : j0 ∈ range m := mem_range.mpr (by omega)
  have h1mem : m - 1 ∈ (range m).erase j0 := mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
  rw [← mul_prod_erase _ _ h0mem, ← mul_prod_erase _ _ h1mem]
  have hcard : (((range m).erase j0).erase (m - 1)).card = m - 2 := by
    rw [card_erase_of_mem h1mem, card_erase_of_mem h0mem, card_range]; omega
  have hrest : (p : ℤ) ^ (m - 2) ∣ ∏ j ∈ ((range m).erase j0).erase (m - 1), f j := by
    rw [← hcard, ← prod_const]
    refine prod_dvd_prod_of_dvd _ _ fun j hj => ?_
    simp only [mem_erase, mem_range] at hj
    exact p_dvd_S (m := m) (j := j) (by omega)
  have hfirst : (p : ℤ) ^ 2 ∣ f j0 := by
    simp only [hf]; rw [hj0k]; exact p_sq_dvd_S hp5 hm hm2 hk hk2 hkp hdvd
  rw [show (p : ℤ) ^ m = (p : ℤ) ^ 2 * (p : ℤ) ^ (m - 2) by rw [← pow_add]; congr 1; omega]
  exact mul_dvd_mul hfirst (Dvd.dvd.mul_left hrest _)

end PAdic

/-! ### The complex side: odd characters and the roots `ζ^(2j+1)` -/

section Complex

lemma p_mul_B1 {g : (ZMod p)ˣ} (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (χ : DirichletCharacter ℂ p) :
    (p : ℂ) * B1 χ = ∑ i ∈ range (p - 1), (rr p g i : ℂ) * χ (g : ZMod p) ^ i := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [B1, ← mul_assoc, mul_one_div_cancel hp0, one_mul]
  rw [show (∑ a ∈ Finset.Ico 1 p, (a : ℂ) * χ (a : ZMod p)) =
      ∑ a ∈ range p, (a : ℂ) * χ (a : ZMod p) by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hp.out.pos]; simp]
  rw [sum_range_eq_sum_units (fun a : ℕ => (a : ℂ) * χ (a : ZMod p)) (by simp)]
  rw [sum_units_eq_sum_pow hg]
  refine sum_congr rfl fun i _ => ?_
  simp only [rr, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val, map_pow]

variable (p) in
noncomputable def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((p - 1 : ℕ) : ℂ))

omit hp in
lemma zeta_prim (hp3 : 3 ≤ p) : IsPrimitiveRoot (zeta p) (p - 1) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

omit hp in
lemma zeta_pow_half {m : ℕ} (hm : p = 2 * m + 1) (hm1 : 1 ≤ m) : zeta p ^ m = -1 := by
  have h := (zeta_prim (p := p) (by omega)).pow_of_dvd (p := m) (by omega)
    ⟨2, by omega⟩
  rw [show (p - 1) / m = 2 by
    rw [show p - 1 = m * 2 by omega]; exact Nat.mul_div_cancel_left 2 (by omega)] at h
  exact h.eq_neg_one_of_two_right

noncomputable def tc (m : ℕ) (j : Fin m) : ℂ := zeta p ^ (2 * (j : ℕ) + 1)

omit hp in
lemma tc_pow_half {m : ℕ} (hm : p = 2 * m + 1) (hm1 : 1 ≤ m) (j : Fin m) :
    tc (p := p) m j ^ m = -1 := by
  rw [tc, ← pow_mul, mul_comm, pow_mul, zeta_pow_half hm hm1, pow_succ, pow_mul]; simp

omit hp in
lemma isUnit_vandermonde_tc {m : ℕ} (hm : p = 2 * m + 1) (hm1 : 1 ≤ m) :
    IsUnit (Matrix.vandermonde (tc (p := p) m)).det := by
  rw [isUnit_iff_ne_zero, Matrix.det_vandermonde]
  refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj => ?_
  rw [Finset.mem_Ioi] at hj
  rw [sub_ne_zero, tc, tc]
  intro h
  have := (zeta_prim (p := p) (by omega)).pow_inj (by omega) (by omega) h
  exact absurd (Fin.ext (by omega)) (ne_of_gt hj)

theorem det_complex {m : ℕ} (hm : p = 2 * m + 1) (hm1 : 1 ≤ m) (g : (ZMod p)ˣ) :
    (((negacyclic m (cc p m g)).det : ℤ) : ℂ) =
      ∏ j : Fin m, ∑ i ∈ range (p - 1), (rr p g i : ℂ) * tc (p := p) m j ^ i := by
  rw [det_eq_prod m _ (tc m) (tc_pow_half hm hm1) (isUnit_vandermonde_tc hm hm1)]
  refine prod_congr rfl fun j _ => ?_
  rw [evalG_eq m g _ (tc_pow_half hm hm1 j), show m + m = p - 1 by omega]

/-- The odd character with `χ(g) = ζ^(2j+1)`. -/
noncomputable def chi {m : ℕ} (hm : p = 2 * m + 1) (hm1 : 1 ≤ m) {g : (ZMod p)ˣ}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (j : Fin m) : DirichletCharacter ℂ p :=
  MulChar.ofRootOfUnity (ζ := Units.mk0 (tc (p := p) m j) (by
      intro h; have := tc_pow_half hm hm1 j; rw [h, zero_pow (by omega)] at this
      norm_num at this)) (by
    rw [mem_rootsOfUnity, ZMod.card_units, Units.ext_iff]
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [show p - 1 = m + m by omega, pow_add, tc_pow_half hm hm1 j]; ring) hg

lemma chi_gen {m : ℕ} (hm : p = 2 * m + 1) (hm1 : 1 ≤ m) {g : (ZMod p)ˣ}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (j : Fin m) :
    chi hm hm1 hg j (g : ZMod p) = tc (p := p) m j := by
  rw [chi, MulChar.ofRootOfUnity_spec]; rfl

lemma chi_odd {m : ℕ} (hm : p = 2 * m + 1) (hm1 : 1 ≤ m) {g : (ZMod p)ˣ}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (j : Fin m) : (chi hm hm1 hg j).Odd := by
  rw [DirichletCharacter.Odd, ← g_pow_half hm hg, map_pow, chi_gen, tc_pow_half hm hm1]

lemma chi_surj {m : ℕ} (hm : p = 2 * m + 1) (hm1 : 1 ≤ m) {g : (ZMod p)ˣ}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (χ : DirichletCharacter ℂ p) (hχ : χ.Odd) :
    ∃ j : Fin m, chi hm hm1 hg j = χ := by
  have hz := zeta_prim (p := p) (by omega)
  have hpow : χ (g : ZMod p) ^ (p - 1) = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← ZMod.card_units p, pow_card_eq_one]; simp
  have : NeZero (p - 1) := ⟨by omega⟩
  obtain ⟨e, he, hze⟩ := hz.eq_pow_of_pow_eq_one hpow
  have hodd : Odd e := by
    rcases Nat.even_or_odd e with ⟨i, hi⟩ | h
    · exfalso
      have h1 : χ (-1) = 1 := by
        rw [← g_pow_half hm hg, map_pow, ← hze, ← pow_mul, mul_comm, pow_mul,
          zeta_pow_half hm hm1, hi, ← two_mul, pow_mul]; simp
      rw [DirichletCharacter.Odd] at hχ
      rw [hχ] at h1; norm_num at h1
    · exact h
  obtain ⟨j, rfl⟩ := hodd
  refine ⟨⟨j, by omega⟩, ?_⟩
  rw [MulChar.eq_iff hg, chi_gen, ← hze]; rfl

lemma chi_inj {m : ℕ} (hm : p = 2 * m + 1) (hm1 : 1 ≤ m) {g : (ZMod p)ˣ}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) : Function.Injective (chi hm hm1 hg) := by
  intro i j h
  have h2 := congrArg (fun χ : DirichletCharacter ℂ p => χ (g : ZMod p)) h
  simp only [chi_gen, tc] at h2
  have := (zeta_prim (p := p) (by omega)).pow_inj (by omega) (by omega) h2
  exact Fin.ext (by omega)

open scoped Classical in
/-- The product over odd characters, in terms of the integer `N = det`. -/
theorem prod_odd_eq {m : ℕ} (hm : p = 2 * m + 1) (hm1 : 1 ≤ m) {g : (ZMod p)ˣ}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p => χ.Odd), ‖B1 χ / 2‖ =
      |(((negacyclic m (cc p m g)).det : ℤ) : ℝ)| / (2 * p) ^ m := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have h1 : ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p => χ.Odd), ‖B1 χ / 2‖ =
      ∏ j : Fin m, ‖B1 (chi hm hm1 hg j) / 2‖ := by
    symm
    refine prod_nbij (chi hm hm1 hg) (fun j _ => by simp [chi_odd]) ?_ ?_ (fun _ _ => rfl)
    · intro i _ j _ h; exact chi_inj hm hm1 hg h
    · intro χ hχ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hχ
      obtain ⟨j, hj⟩ := chi_surj hm hm1 hg χ hχ
      exact ⟨j, by simp, hj⟩
  rw [h1]
  have h2 : ∀ j : Fin m, ‖B1 (chi hm hm1 hg j) / 2‖ =
      ‖∑ i ∈ range (p - 1), (rr p g i : ℂ) * tc (p := p) m j ^ i‖ / (2 * p) := by
    intro j
    rw [← chi_gen hm hm1 hg j, ← p_mul_B1 hg, norm_div, norm_mul]
    simp only [Complex.norm_natCast, Complex.norm_ofNat]
    field_simp
  simp_rw [h2]
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, ← norm_prod, ← det_complex hm hm1 g]
  simp [Complex.norm_intCast]

end Complex

/-! ### Assembly -/

/-- If `p ∣ B_k` for some even `2 ≤ k ≤ p - 3` then, given the `h⁻` formula, `p ∣ h(ℚ(ζ_p))`. -/
theorem p_dvd_classNumber (hH : HMinusFormula) {k : ℕ} (hk2 : 2 ≤ k) (hkp : k ≤ p - 3)
    (hke : Even k) (hdvd : (p : ℤ) ∣ (bernoulli k).num) :
    p ∣ NumberField.classNumber (CyclotomicField p ℚ) := by
  have hp5 : 5 ≤ p := by
    have := hp.out.two_le
    rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p by omega) with h | h | h | h
    · omega
    · omega
    · exact absurd (h ▸ hp.out) (by decide)
    · exact h
  obtain ⟨m, hm⟩ := hp.out.odd_of_ne_two (by omega)
  have hm2 : 2 ≤ m := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  set N := (negacyclic m (cc p m g)).det with hN
  -- `p^m ∣ N`, from the evaluation in `ZMod (p^m)`
  have hNdvd : (p : ℤ) ^ m ∣ N := by
    have h1 := det_zmod m hm (by omega) hg
    have h2 := pow_dvd_prod_S hp5 hm hm2 hke hk2 hkp hdvd
    rw [← Int.cast_prod] at h1
    have h3 : ((∏ j : Fin m, S p (1 + p ^ (m - 1) * (2 * (j : ℕ) + 1)) : ℤ) : ZMod (p ^ m)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h2
    rw [h3, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    exact_mod_cast h1
  obtain ⟨q, hq⟩ := hNdvd
  -- the class number formula
  have hF := hH p (by omega)
  rw [prod_odd_eq hm (by omega) hg, ← hN, hq] at hF
  set h := NumberField.classNumber (CyclotomicField p ℚ)
  set hplus := NumberField.classNumber (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
  have hpos : (0 : ℝ) < hplus := by exact_mod_cast NumberField.classNumber_pos _
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hreal : (h : ℝ) * 2 ^ m = 2 * p * |(q : ℝ)| * hplus := by
    push_cast at hF
    rw [abs_mul, abs_pow, Nat.abs_cast, mul_pow] at hF
    field_simp at hF
    linear_combination hF
  have hint : (h : ℤ) * 2 ^ m = 2 * p * |q| * hplus := by
    have : ((h : ℤ) * 2 ^ m : ℤ) = ((2 * p * |q| * hplus : ℤ) : ℝ) := by
      push_cast; rw [hreal]
    exact_mod_cast this
  have hpd : (p : ℤ) ∣ (h : ℤ) * 2 ^ m := by
    rw [hint]; exact Dvd.intro (2 * |q| * hplus) (by ring)
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  rcases hpz.dvd_or_dvd hpd with h1 | h1
  · exact_mod_cast h1
  · exfalso
    have h2 := hpz.dvd_of_dvd_pow h1
    have := Int.le_of_dvd (by norm_num) h2
    omega

theorem kummerCriterionMp_of_hMinusFormula (hH : HMinusFormula) :
    RegularPrimes.KummerCriterionMp := by
  intro p _ hreg k hk hke hdvd
  rw [Finset.mem_Icc] at hk
  rw [← bernoulli_eq_bernoulli'_of_ne_one (by omega)] at hdvd
  have h := p_dvd_classNumber hH hk.1 hk.2 hke hdvd
  have hcop : p.Coprime (NumberField.classNumber (CyclotomicField p ℚ)) := hreg
  have := Nat.Coprime.eq_one_of_dvd hcop h
  exact (Fact.out : p.Prime).one_lt.ne' this

end KummerPadicFC
