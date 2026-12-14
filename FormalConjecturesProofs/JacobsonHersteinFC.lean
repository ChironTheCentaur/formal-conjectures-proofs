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

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Herstein's Counterexample to the Right-Noetherian Jacobson Conjecture

Proves `Jacobson.jacobson_conjecture_of_right_noetherian` (Herstein 1965, *Proc. Nat. Acad. Sci.
U.S.A.* 54 (4), 1036–1037): there exists a right-Noetherian ring $R$ whose Jacobson radical $J$
satisfies $\bigcap_{n \in \mathbb{N}} J^n \ne 0$.

## Construction

Take the $2 \times 2$ upper-triangular matrix ring
$$R = \begin{pmatrix} \mathbb{Z}_{(2)} & \mathbb{Q} \\ 0 & \mathbb{Q} \end{pmatrix},$$
represented directly as triples `(a, b, c)` where `a` lies in the subring `Z2Loc ⊆ ℚ` of rationals
expressible with an odd positive denominator, and `b, c : ℚ`, with multiplication
`(a₁, b₁, c₁) * (a₂, b₂, c₂) = (a₁ a₂, a₁ b₂ + b₁ c₂, c₁ c₂)`.

1. **Right Noetherian (`IsRightNoetherianRing HersteinRing`):**
   Every right ideal $I$ of $R$ splits via the first-entry projection: its kernel
   $K = \{r \in I \mid r.a = 0\}$ is a $\mathbb{Q}$-subspace of $\{0\} \times \mathbb{Q} \times \mathbb{Q}$
   (hence finitely generated over $\mathbb{Q}$, and thus as a right ideal via right multiplication by
   `(0, 0, c)`), while if $\{r.a \mid r \in I\}$ contains a nonzero element, choosing $r_0 \in I$ with
   $r_0.a \ne 0$ of minimal $2$-adic valuation generates all first coordinates via right
   multiplication by `(u, 0, 0)`. Hence every right ideal $I$ is finitely generated.

2. **Nonzero intersection of powers of $J$:**
   The elements $x = (2, 0, 0)$ and $e_q = (0, q, 0)$ ($q \in \mathbb{Q}$) satisfy that $1 - r x$ and
   $1 - r e_q$ have left inverses in $R$ for every $r \in R$, so $x, e_q \in \mathrm{jacobson}\,R$.
   Since $x^n \cdot e_{2^{-n}} = (0, 1, 0)$ for every $n \in \mathbb{N}$, we obtain
   $(0, 1, 0) \in J^{n+1}$ for all $n$, so $\bigsqcap_{n} J^n \ne 0$.
-/

@[expose] public section

open Ring

universe u

/-- A semiring is right Noetherian if it is Noetherian as a right module over itself. -/
abbrev IsRightNoetherianRing (R : Type u) [Semiring R] : Prop :=
  IsNoetherian Rᵐᵒᵖ R

namespace Jacobson

/-- The Jacobson conjecture for a ring $R$: the infimum of the powers of the Jacobson radical
$J$ is the zero ideal. -/
def JacobsonConjectureFor (R : Type u) [Ring R] : Prop :=
  ⨅ n : ℕ, jacobson R ^ n = 0

section HersteinCounterexample

private lemma mul_mod_two_eq_one {d₁ d₂ : ℕ} (h1 : d₁ % 2 = 1) (h2 : d₂ % 2 = 1) :
    (d₁ * d₂) % 2 = 1 := by
  rw [Nat.mul_mod, h1, h2]

/-- Rationals expressible with an odd denominator, representing $\mathbb{Z}_{(2)} \subset \mathbb{Q}$. -/
private def Z2Loc : Subring ℚ where
  carrier := {q : ℚ | ∃ (m : ℤ) (d : ℕ), d % 2 = 1 ∧ q = (m : ℚ) / (d : ℚ)}
  mul_mem' {x y} := by
    rintro ⟨m₁, d₁, hd₁, rfl⟩ ⟨m₂, d₂, hd₂, rfl⟩
    refine ⟨m₁ * m₂, d₁ * d₂, mul_mod_two_eq_one hd₁ hd₂, ?_⟩
    push_cast; ring
  one_mem' := ⟨1, 1, rfl, by norm_num⟩
  add_mem' {x y} := by
    rintro ⟨m₁, d₁, hd₁, rfl⟩ ⟨m₂, d₂, hd₂, rfl⟩
    refine ⟨m₁ * d₂ + m₂ * d₁, d₁ * d₂, mul_mod_two_eq_one hd₁ hd₂, ?_⟩
    have h1 : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (d₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [h1, h2]
  zero_mem' := ⟨0, 1, rfl, by norm_num⟩
  neg_mem' {x} := by
    rintro ⟨m, d, hd, rfl⟩
    exact ⟨-m, d, hd, by push_cast; ring⟩

private lemma two_mem_Z2Loc : (2 : ℚ) ∈ Z2Loc := ⟨2, 1, rfl, by norm_num⟩

private lemma one_sub_two_mul_unit_Z2Loc (r : Z2Loc) :
    ∃ u : Z2Loc, u * (1 - ⟨2, two_mem_Z2Loc⟩ * r) = 1 := by
  rcases r.2 with ⟨m, d, hd, hreq⟩
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let num : ℤ := (d : ℤ) - 2 * m
  have hnum_odd : num % 2 = 1 := by omega
  have hnum_ne_z : num ≠ 0 := by omega
  set k : ℕ := num.natAbs with hk_def
  have hk_odd : k % 2 = 1 := by
    rcases Int.natAbs_eq num with h | h <;> omega
  have hnum_ne : (num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hnum_ne_z
  have hval : (1 : ℚ) - 2 * r.1 = (num : ℚ) / (d : ℚ) := by
    rw [hreq]
    dsimp only [num]
    push_cast
    field_simp [hd_ne]
  have hinv_mem : (d : ℚ) / (num : ℚ) ∈ Z2Loc := by
    rcases Int.natAbs_eq num with h | h
    · refine ⟨(d : ℤ), k, hk_odd, ?_⟩
      have hnum_q : (num : ℚ) = (k : ℚ) := by
        rw [hk_def]; simpa using congrArg (Int.cast : ℤ → ℚ) h
      rw [hnum_q]; push_cast; rfl
    · refine ⟨-(d : ℤ), k, hk_odd, ?_⟩
      have hnum_q : (num : ℚ) = -(k : ℚ) := by
        rw [hk_def]; simpa using congrArg (Int.cast : ℤ → ℚ) h
      rw [hnum_q]; push_cast; ring
  refine ⟨⟨(d : ℚ) / (num : ℚ), hinv_mem⟩, ?_⟩
  apply Subtype.ext
  change ((d : ℚ) / (num : ℚ)) * ((1 : ℚ) - 2 * r.1) = 1
  rw [hval]
  field_simp [hd_ne, hnum_ne]

/-- Every nonzero `a ∈ Z2Loc` admits a representation `a = 2^k * (u / d)` with `u, d` odd. -/
private lemma exists_two_adic_rep {a : Z2Loc} (ha : a ≠ 0) :
    ∃ (k : ℕ) (u : ℤ) (d : ℕ), u.natAbs % 2 = 1 ∧ d % 2 = 1 ∧
      a.1 = (2 : ℚ) ^ k * ((u : ℚ) / (d : ℚ)) := by
  rcases a.2 with ⟨m, d, hd, hmeq⟩
  have hm_ne : m ≠ 0 := by
    intro hm0
    apply ha
    apply Subtype.ext
    rw [hmeq, hm0]
    simp
  have hm_abs_ne : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm_ne
  let k := m.natAbs.factorization 2
  have hdvd : 2 ^ k ∣ m.natAbs := Nat.ordProj_dvd m.natAbs 2
  rcases hdvd with ⟨t, ht⟩
  have ht_odd : t % 2 = 1 := by
    by_contra heven
    have h2t : 2 ∣ t := by omega
    rcases h2t with ⟨t', rfl⟩
    have hpow : 2 ^ (k + 1) ∣ m.natAbs := ⟨t', by rw [ht, pow_succ]; ring⟩
    have hle : k + 1 ≤ m.natAbs.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm_abs_ne).mp hpow
    omega
  rcases Int.natAbs_eq m with hpos | hneg
  · refine ⟨k, (t : ℤ), d, by simpa using ht_odd, hd, ?_⟩
    have hm_q : (m : ℚ) = (2 : ℚ) ^ k * (t : ℚ) := by
      have : m = ((2 ^ k * t : ℕ) : ℤ) := by rw [← ht]; exact hpos
      exact_mod_cast this
    rw [hmeq, hm_q]; push_cast; ring
  · refine ⟨k, -(t : ℤ), d, by simpa using ht_odd, hd, ?_⟩
    have hm_q : (m : ℚ) = -((2 : ℚ) ^ k * (t : ℚ)) := by
      have : m = -((2 ^ k * t : ℕ) : ℤ) := by rw [← ht]; exact hneg
      exact_mod_cast this
    rw [hmeq, hm_q]; push_cast; ring

/-- Herstein's $2 \times 2$ upper-triangular ring $\begin{pmatrix} \mathbb{Z}_{(2)} & \mathbb{Q} \\ 0 & \mathbb{Q} \end{pmatrix}$. -/
@[ext]
private structure HersteinRing where
  a : Z2Loc
  b : ℚ
  c : ℚ

private instance : AddCommGroup HersteinRing where
  add x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
  zero := ⟨0, 0, 0⟩
  neg x := ⟨-x.a, -x.b, -x.c⟩
  sub x y := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
  nsmul n x := ⟨n • x.a, n • x.b, n • x.c⟩
  zsmul n x := ⟨n • x.a, n • x.b, n • x.c⟩
  add_assoc x y z := by ext <;> exact add_assoc _ _ _
  zero_add x := by ext <;> exact zero_add _
  add_zero x := by ext <;> exact add_zero _
  nsmul_zero x := by ext <;> exact zero_nsmul _
  nsmul_succ n x := by ext <;> exact succ_nsmul _ _
  zsmul_zero' x := by ext <;> exact zero_zsmul _
  zsmul_succ' n x := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  add_comm x y := by ext <;> exact add_comm _ _
  sub_eq_add_neg x y := by ext <;> exact sub_eq_add_neg _ _

private instance : Ring HersteinRing where
  mul x y := ⟨x.a * y.a, x.a.1 * y.b + x.b * y.c, x.c * y.c⟩
  one := ⟨1, 0, 1⟩
  mul_assoc x y z := by
    ext
    · exact mul_assoc _ _ _
    · change (x.a * y.a).1 * z.b + (x.a.1 * y.b + x.b * y.c) * z.c =
        x.a.1 * (y.a.1 * z.b + y.b * z.c) + x.b * (y.c * z.c)
      push_cast; ring
    · exact mul_assoc _ _ _
  one_mul x := by
    ext
    · exact one_mul _
    · change (1 : Z2Loc).1 * x.b + 0 * x.c = x.b
      push_cast; ring
    · exact one_mul _
  mul_one x := by
    ext
    · exact mul_one _
    · change x.a.1 * 0 + x.b * 1 = x.b; ring
    · exact mul_one _
  left_distrib x y z := by
    ext
    · exact left_distrib _ _ _
    · change x.a.1 * (y.b + z.b) + x.b * (y.c + z.c) =
        (x.a.1 * y.b + x.b * y.c) + (x.a.1 * z.b + x.b * z.c)
      ring
    · exact left_distrib _ _ _
  right_distrib x y z := by
    ext
    · exact right_distrib _ _ _
    · change (x.a + y.a).1 * z.b + (x.b + y.b) * z.c =
        (x.a.1 * z.b + x.b * z.c) + (y.a.1 * z.b + y.b * z.c)
      push_cast; ring
    · exact right_distrib _ _ _
  zero_mul x := by
    ext
    · exact zero_mul _
    · change (0 : Z2Loc).1 * x.b + 0 * x.c = 0
      push_cast; ring
    · exact zero_mul _
  mul_zero x := by
    ext
    · exact mul_zero _
    · change x.a.1 * 0 + x.b * 0 = 0; ring
    · exact mul_zero _

@[simp] private lemma HersteinRing.zero_a : (0 : HersteinRing).a = 0 := rfl
@[simp] private lemma HersteinRing.zero_b : (0 : HersteinRing).b = 0 := rfl
@[simp] private lemma HersteinRing.zero_c : (0 : HersteinRing).c = 0 := rfl
@[simp] private lemma HersteinRing.one_a : (1 : HersteinRing).a = 1 := rfl
@[simp] private lemma HersteinRing.one_b : (1 : HersteinRing).b = 0 := rfl
@[simp] private lemma HersteinRing.one_c : (1 : HersteinRing).c = 1 := rfl
@[simp] private lemma HersteinRing.add_a (x y : HersteinRing) : (x + y).a = x.a + y.a := rfl
@[simp] private lemma HersteinRing.add_b (x y : HersteinRing) : (x + y).b = x.b + y.b := rfl
@[simp] private lemma HersteinRing.add_c (x y : HersteinRing) : (x + y).c = x.c + y.c := rfl
@[simp] private lemma HersteinRing.sub_a (x y : HersteinRing) : (x - y).a = x.a - y.a := rfl
@[simp] private lemma HersteinRing.sub_b (x y : HersteinRing) : (x - y).b = x.b - y.b := rfl
@[simp] private lemma HersteinRing.sub_c (x y : HersteinRing) : (x - y).c = x.c - y.c := rfl
@[simp] private lemma HersteinRing.mul_a (x y : HersteinRing) : (x * y).a = x.a * y.a := rfl
@[simp] private lemma HersteinRing.mul_b (x y : HersteinRing) :
    (x * y).b = x.a.1 * y.b + x.b * y.c := rfl
@[simp] private lemma HersteinRing.mul_c (x y : HersteinRing) : (x * y).c = x.c * y.c := rfl

private lemma mem_jacobson_of_left_inv {R : Type*} [Ring R] {x : R}
    (h : ∀ r : R, ∃ y : R, y * (1 - r * x) = 1) : x ∈ Ring.jacobson R := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro M hM
  have hMax : Ideal.IsMaximal M := hM
  by_contra hxM
  have hlt : M < M ⊔ Ideal.span {x} :=
    lt_of_le_of_ne le_sup_left fun heq => by
      have : x ∈ M := by rw [heq]; exact Submodule.mem_sup_right (Ideal.subset_span rfl)
      exact hxM this
  have hsup : M ⊔ Ideal.span {x} = ⊤ := hMax.1.2 (M ⊔ Ideal.span {x}) hlt
  have h1 : (1 : R) ∈ M ⊔ Ideal.span {x} := by rw [hsup]; exact Submodule.mem_top
  rcases Submodule.mem_sup.mp h1 with ⟨m, hm, s, hs, hms⟩
  rw [Submodule.mem_span_singleton] at hs
  rcases hs with ⟨r, rfl⟩
  have hsub : 1 - r * x = m := by
    calc 1 - r * x = (m + r • x) - r * x := by rw [hms]
      _ = m := by change (m + r * x) - r * x = m; abel
  rcases h r with ⟨y, hy⟩
  rw [hsub] at hy
  have h1M : (1 : R) ∈ M := hy ▸ M.smul_mem y hm
  exact hMax.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)

private def hersteinX : HersteinRing := ⟨⟨2, two_mem_Z2Loc⟩, 0, 0⟩

private def hersteinE (q : ℚ) : HersteinRing := ⟨0, q, 0⟩

private lemma hersteinX_mem_jacobson : hersteinX ∈ Ring.jacobson HersteinRing := by
  apply mem_jacobson_of_left_inv
  intro r
  obtain ⟨u, hu⟩ := one_sub_two_mul_unit_Z2Loc r.a
  refine ⟨⟨u, 0, 1⟩, ?_⟩
  ext
  · simp only [HersteinRing.mul_a, HersteinRing.sub_a, HersteinRing.one_a, hersteinX]
    rw [mul_comm r.a]
    exact congrArg Subtype.val hu
  · simp [hersteinX]
  · simp [hersteinX]

private lemma hersteinE_mem_jacobson (q : ℚ) : hersteinE q ∈ Ring.jacobson HersteinRing := by
  apply mem_jacobson_of_left_inv
  intro r
  refine ⟨⟨1, r.a.1 * q, 1⟩, ?_⟩
  ext
  · simp [hersteinE]
  · simp only [HersteinRing.mul_b, HersteinRing.sub_b, HersteinRing.one_b, HersteinRing.sub_c,
      HersteinRing.one_c, HersteinRing.mul_c, hersteinE]
    push_cast; ring
  · simp [hersteinE]

private lemma hersteinX_pow (n : ℕ) :
    hersteinX ^ n = ⟨⟨(2 : ℚ) ^ n, Z2Loc.pow_mem two_mem_Z2Loc n⟩, 0, if n = 0 then 1 else 0⟩ := by
  induction n with
  | zero =>
    rw [pow_zero]
    ext
    · simp
    · simp
    · simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext
    · change (2 : ℚ) ^ k * 2 = (2 : ℚ) ^ (k + 1)
      ring
    · simp [hersteinX]
    · simp [hersteinX]

private lemma hersteinE_one_mem_jacobson_pow (n : ℕ) :
    hersteinE 1 ∈ Ring.jacobson HersteinRing ^ n := by
  cases n with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ m =>
    have hx_pow : hersteinX ^ m ∈ Ring.jacobson HersteinRing ^ m :=
      Ideal.pow_mem_pow hersteinX_mem_jacobson m
    have he_mem : hersteinE ((2 : ℚ) ^ m)⁻¹ ∈ Ring.jacobson HersteinRing :=
      hersteinE_mem_jacobson _
    have hmul : hersteinX ^ m * hersteinE ((2 : ℚ) ^ m)⁻¹ ∈
        Ring.jacobson HersteinRing ^ (m + 1) := by
      rw [Submodule.pow_succ]
      exact Ideal.mul_mem_mul hx_pow he_mem
    have heq : hersteinX ^ m * hersteinE ((2 : ℚ) ^ m)⁻¹ = hersteinE 1 := by
      rw [hersteinX_pow]
      ext
      · simp [hersteinE]
      · simp only [HersteinRing.mul_b, hersteinE]
        have hne : ((2 : ℚ) ^ m) ≠ 0 := by positivity
        rw [mul_inv_cancel₀ hne, mul_zero, add_zero]
      · simp [hersteinE]
    rwa [heq] at hmul

private lemma hersteinRing_isRightNoetherian : IsRightNoetherianRing HersteinRing := by
  classical
  rw [IsRightNoetherianRing, isNoetherian_def]
  intro I
  -- The kernel `{r ∈ I | r.a = 0}` is a `ℚ`-subspace of `ℚ × ℚ`, hence finitely generated over `ℚ`.
  let K : Submodule ℚ (ℚ × ℚ) :=
    { carrier := {p : ℚ × ℚ | (⟨0, p.1, p.2⟩ : HersteinRing) ∈ I}
      add_mem' := fun {p q} hp hq => by
        change (⟨0, (p + q).1, (p + q).2⟩ : HersteinRing) ∈ I
        have hadd := I.add_mem hp hq
        have heq : (⟨0, p.1, p.2⟩ : HersteinRing) + ⟨0, q.1, q.2⟩ = ⟨0, (p + q).1, (p + q).2⟩ := by
          ext <;> simp
        rwa [← heq]
      zero_mem' := I.zero_mem
      smul_mem' := fun c {p} hp => by
        change (⟨0, (c • p).1, (c • p).2⟩ : HersteinRing) ∈ I
        have hsmul := I.smul_mem (MulOpposite.op (⟨0, 0, c⟩ : HersteinRing)) hp
        have heq : MulOpposite.op (⟨0, 0, c⟩ : HersteinRing) • (⟨0, p.1, p.2⟩ : HersteinRing) =
            ⟨0, (c • p).1, (c • p).2⟩ := by
          change (⟨0, p.1, p.2⟩ : HersteinRing) * ⟨0, 0, c⟩ = ⟨0, c * p.1, c * p.2⟩
          ext
          · simp
          · simp [mul_comm]
          · simp [mul_comm]
        rwa [← heq] }
  have hK_fg : K.FG := IsNoetherian.noetherian K
  rcases hK_fg with ⟨S, hS⟩
  let S_ring : Finset HersteinRing := S.image fun p => ⟨0, p.1, p.2⟩
  have hS_sub : (S_ring : Set HersteinRing) ⊆ I := by
    intro x hx
    simp only [S_ring, Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨p, hpS, rfl⟩
    have hpK : p ∈ K := by rw [← hS]; exact Submodule.subset_span hpS
    exact hpK
  have hK_in_span : ∀ x ∈ I, x.a = 0 →
      x ∈ Submodule.span HersteinRingᵐᵒᵖ (S_ring : Set HersteinRing) := by
    intro x hxI hxa
    have hpK : (x.b, x.c) ∈ K := by
      have hx_eq : (⟨0, x.b, x.c⟩ : HersteinRing) = x := by ext <;> simp [hxa]
      change (⟨0, x.b, x.c⟩ : HersteinRing) ∈ I
      rwa [hx_eq]
    rw [← hS] at hpK
    have hmem : ∀ p ∈ Submodule.span ℚ (S : Set (ℚ × ℚ)),
        (⟨0, p.1, p.2⟩ : HersteinRing) ∈
          Submodule.span HersteinRingᵐᵒᵖ (S_ring : Set HersteinRing) := by
      intro p hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · intro q hq
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq))
      · exact Submodule.zero_mem _
      · intro q₁ q₂ _ _ h1 h2
        have : (⟨0, (q₁ + q₂).1, (q₁ + q₂).2⟩ : HersteinRing) =
            ⟨0, q₁.1, q₁.2⟩ + ⟨0, q₂.1, q₂.2⟩ := by ext <;> simp
        rw [this]; exact Submodule.add_mem _ h1 h2
      · intro c q _ hq
        have : (⟨0, (c • q).1, (c • q).2⟩ : HersteinRing) =
            MulOpposite.op (⟨0, 0, c⟩ : HersteinRing) • (⟨0, q.1, q.2⟩ : HersteinRing) := by
          change (⟨0, c * q.1, c * q.2⟩ : HersteinRing) =
            (⟨0, q.1, q.2⟩ : HersteinRing) * ⟨0, 0, c⟩
          ext
          · simp
          · simp [mul_comm]
          · simp [mul_comm]
        rw [this]; exact Submodule.smul_mem _ _ hq
    have hx_eq : (⟨0, x.b, x.c⟩ : HersteinRing) = x := by ext <;> simp [hxa]
    rw [← hx_eq]
    exact hmem _ hpK
  by_cases hA : ∃ r ∈ I, r.a ≠ 0
  · let P : ℕ → Prop := fun k => ∃ r ∈ I, ∃ (u : ℤ) (d : ℕ),
      u.natAbs % 2 = 1 ∧ d % 2 = 1 ∧ r.a.1 = (2 : ℚ) ^ k * ((u : ℚ) / (d : ℚ))
    have hP_ex : ∃ k, P k := by
      rcases hA with ⟨r, hrI, hra⟩
      obtain ⟨k, u, d, hu, hd, hrep⟩ := exists_two_adic_rep hra
      exact ⟨k, r, hrI, u, d, hu, hd, hrep⟩
    set k0 := Nat.find hP_ex
    obtain ⟨r0, hr0I, u0, d0, hu0, hd0, hr0_rep⟩ := Nat.find_spec hP_ex
    change r0.a.1 = (2 : ℚ) ^ k0 * ((u0 : ℚ) / (d0 : ℚ)) at hr0_rep
    let T : Finset HersteinRing := insert r0 S_ring
    refine ⟨T, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      intro x hx
      simp only [T, Finset.coe_insert, Set.mem_insert_iff] at hx
      rcases hx with rfl | hxS
      · exact hr0I
      · exact hS_sub hxS
    · intro x hxI
      by_cases hxa : x.a = 0
      · exact Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert r0 S_ring))
          (hK_in_span x hxI hxa)
      · obtain ⟨kx, ux, dx, hux, hdx, hx_rep⟩ := exists_two_adic_rep hxa
        have hle : k0 ≤ kx := Nat.find_min' hP_ex ⟨x, hxI, ux, dx, hux, hdx, hx_rep⟩
        have hu0_ne_z : u0 ≠ 0 := by
          intro h0; rw [h0] at hu0; simp at hu0
        have hu0_ne : (u0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu0_ne_z
        have hd0_ne : (d0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hdx_ne : (dx : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        set m0 : ℕ := u0.natAbs with hm0_def
        have hquot_mem : x.a.1 / r0.a.1 ∈ Z2Loc := by
          have hqeq : x.a.1 / r0.a.1 =
              (((2 : ℤ) ^ (kx - k0) * ux * (d0 : ℤ) : ℤ) : ℚ) / ((u0 : ℚ) * (dx : ℚ)) := by
            rw [hx_rep, hr0_rep]
            have hpow : (2 : ℚ) ^ kx = (2 : ℚ) ^ (kx - k0) * (2 : ℚ) ^ k0 := by
              rw [← pow_add, Nat.sub_add_cancel hle]
            rw [hpow]
            have h2k0 : (2 : ℚ) ^ k0 ≠ 0 := by positivity
            push_cast
            field_simp [h2k0, hu0_ne, hd0_ne, hdx_ne]
          rcases Int.natAbs_eq u0 with hpos | hneg
          · refine ⟨(2 : ℤ) ^ (kx - k0) * ux * (d0 : ℤ), m0 * dx,
              mul_mod_two_eq_one hu0 hdx, ?_⟩
            have hu0_q : (u0 : ℚ) = (m0 : ℚ) := by
              rw [hm0_def]; simpa using congrArg (Int.cast : ℤ → ℚ) hpos
            rw [hqeq, hu0_q]; push_cast; rfl
          · refine ⟨-((2 : ℤ) ^ (kx - k0) * ux * (d0 : ℤ)), m0 * dx,
              mul_mod_two_eq_one hu0 hdx, ?_⟩
            have hu0_q : (u0 : ℚ) = -(m0 : ℚ) := by
              rw [hm0_def]; simpa using congrArg (Int.cast : ℤ → ℚ) hneg
            rw [hqeq, hu0_q]; push_cast; ring
        let u : Z2Loc := ⟨x.a.1 / r0.a.1, hquot_mem⟩
        let y : HersteinRing := x - MulOpposite.op (⟨u, 0, 0⟩ : HersteinRing) • r0
        have hyI : y ∈ I := I.sub_mem hxI (I.smul_mem _ hr0I)
        have hya : y.a = 0 := by
          apply Subtype.ext
          change x.a.1 - r0.a.1 * (x.a.1 / r0.a.1) = 0
          have hr0_ne : r0.a.1 ≠ 0 := by
            rw [hr0_rep]
            exact mul_ne_zero (by positivity) (div_ne_zero hu0_ne hd0_ne)
          rw [mul_div_cancel₀ _ hr0_ne, sub_self]
        have hy_span : y ∈ Submodule.span HersteinRingᵐᵒᵖ (T : Set HersteinRing) :=
          Submodule.span_mono (Finset.coe_subset.mpr (Finset.subset_insert r0 S_ring))
            (hK_in_span y hyI hya)
        have hr0_span : MulOpposite.op (⟨u, 0, 0⟩ : HersteinRing) • r0 ∈
            Submodule.span HersteinRingᵐᵒᵖ (T : Set HersteinRing) :=
          Submodule.smul_mem _ _
            (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self r0 S_ring)))
        have hx_eq : x = y + MulOpposite.op (⟨u, 0, 0⟩ : HersteinRing) • r0 := by
          dsimp only [y]; abel
        rw [hx_eq]
        exact Submodule.add_mem _ hy_span hr0_span
  · push Not at hA
    refine ⟨S_ring, le_antisymm (Submodule.span_le.mpr hS_sub) ?_⟩
    intro x hxI
    exact hK_in_span x hxI (hA x hxI)

end HersteinCounterexample

/-- Originally, on page 200 of [Ja1956], Jacobson asked if the Jacobson conjecture holds for all right
Noetherian rings. However in [He1965] Herstein constructs a right Noetherian ring for which the
Jacobson conjecture does not hold. -/
theorem jacobson_conjecture_of_right_noetherian :
    ¬ ∀ (R : Type) [Ring R] [IsRightNoetherianRing R], JacobsonConjectureFor R := by
  intro h
  have : IsRightNoetherianRing HersteinRing := hersteinRing_isRightNoetherian
  have hjac := h HersteinRing
  unfold JacobsonConjectureFor at hjac
  have hle : Ideal.span {hersteinE 1} ≤ ⨅ n : ℕ, Ring.jacobson HersteinRing ^ n :=
    le_iInf fun n => Ideal.span_le.mpr (by simpa using hersteinE_one_mem_jacobson_pow n)
  rw [hjac] at hle
  have hmem : hersteinE 1 ∈ (0 : Ideal HersteinRing) := hle (Ideal.subset_span rfl)
  have hzero : hersteinE 1 = 0 := Ideal.mem_bot.mp hmem
  have h10 : (1 : ℚ) = 0 := congrArg HersteinRing.b hzero
  norm_num at h10

end Jacobson
