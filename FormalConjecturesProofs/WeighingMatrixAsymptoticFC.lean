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

public import Mathlib

/-!
# Asymptotic existence of weighing matrices

Upstream: `google-deepmind/formal-conjectures`, `FormalConjectures/Wikipedia/WeighingMatrix.lean`
@ `5df6107b116f`, theorem `WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic`.
The definition `IsWeighingMatrix` is copied verbatim from upstream.

*Status: DONE, 0 named Props.* `weighing_matrix_conjecture.variants.asymptotic` is proved for
every weight `w`. The reduction `asymptotic_of_oddSymmetricSquareWeight` needs a symmetric weighing
matrix of odd order and weight `p²` for each prime `p`; `p = 2` comes from the circulant `CW(7, 4)`
and every odd `p` from a matrix developed over `GF(p³)ˣ / GF(p)ˣ` (section `SW`, order
`p² + p + 1`). The circulant `CW(13, 9)` also gives `p = 3` directly, which the unconditional
corollaries `asymptotic_of_smooth` and `asymptotic_le_fifty` use. This existence result is due to
Geramita–Seberry and Craigen; the odd-order pieces `W(q² + q + 1, q²)` are classical
(Seberry–Whiteman 1975). The proof here is our own: the `SW` matrix is built from the
character `x ↦ η(Tr x) λ(x)` rather than from a near difference set.

*Route (own).*
1. Symmetric, pairwise commuting `{0,±1}` pieces `A₁, …, A_r` with `∑ Aᵢ² = w·1`, plugged into a
   `k × k` array `∑ Eᵢ ⊗ Aᵢ` whose sign patterns satisfy `Eᵢ Eᵢᵀ = 1`, `Eᵢ Eⱼᵀ + Eⱼ Eᵢᵀ = 0`
   and have disjoint supports, give a weighing matrix of weight `w` (`isWM_array`).
2. The `4 × 4` quaternion pattern applied to `S₁ ⊗ 1 ⊗ 1 ⊗ 1, …, 1 ⊗ 1 ⊗ 1 ⊗ S₄` with `Sᵢ`
   odd symmetric of weight `kᵢ²` and Lagrange `w = ∑ kᵢ²` gives `W(4N, w)` with `N` odd.
3. The `2 × 2` pattern doubles: symmetric `W(2^(w-1), w)` for all `w ≥ 1`.
4. Direct sums make the set of orders additive; `gcd(N, 2^(w-1)) = 1` and a Frobenius step give
   `W(4m, w)` for all `m ≥ N·2^(w-1)`.
5. Kronecker products reduce `OddSymmetricSquareWeight k` to primes `k = p`.
6. For odd `p`: `h x = η(Tr x)·λ(x)` on `GF(p³)` is constant on `GF(p)ˣ`-cosets and has
   autocorrelation `p²(p-1)·[b ∈ GF(p)ˣ]`; `M s t = h̄(s t)` on the quotient is the piece.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Kronecker Filter

namespace WeighingMatrix

/-- `W` is a **weighing matrix** $W(n, w)$ of order $n$ and weight $w$ if its entries lie in
$\{-1, 0, 1\}$ and $W W^{\mathsf{T}} = w I_n$.

At $n = 0$, `Matrix (Fin 0) (Fin 0) ℤ` is a subsingleton, so the empty matrix trivially satisfies
`IsWeighingMatrix (n := 0) w 0` for every $w$; existence statements below restrict to $n \ge 1$. -/
def IsWeighingMatrix {n : ℕ} (w : ℕ) (W : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, W i j = -1 ∨ W i j = 0 ∨ W i j = 1) ∧
    W * W.transpose = (w : ℤ) • 1

/-! ### Weighing matrices on an arbitrary finite index type -/

/-- An integer is ternary if it lies in `{-1, 0, 1}`. -/
def Tern (x : ℤ) : Prop := x = -1 ∨ x = 0 ∨ x = 1

lemma tern_mul {a b : ℤ} (ha : Tern a) (hb : Tern b) : Tern (a * b) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp [Tern]

lemma tern_one_apply {ι : Type*} [DecidableEq ι] (i j : ι) : Tern ((1 : Matrix ι ι ℤ) i j) := by
  by_cases h : i = j <;> simp [Tern, Matrix.one_apply, h]

/-- Weighing matrix on a general finite index type. -/
def IsWM {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ℕ) (W : Matrix ι ι ℤ) : Prop :=
  (∀ i j, Tern (W i j)) ∧ W * W.transpose = (w : ℤ) • 1

lemma isWeighingMatrix_iff {n w : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) :
    IsWeighingMatrix w W ↔ IsWM w W := Iff.rfl

lemma IsWM.reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {w : ℕ} {W : Matrix ι ι ℤ} (h : IsWM w W) (e : ι ≃ κ) : IsWM w (Matrix.reindex e e W) := by
  refine ⟨fun i j => h.1 _ _, ?_⟩
  simp only [Matrix.reindex_apply, Matrix.transpose_submatrix]
  rw [Matrix.submatrix_mul_equiv, h.2]
  ext i j
  rw [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.one_apply]
  simp

lemma IsWM.fromBlocks {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {w : ℕ} {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} (hA : IsWM w A) (hB : IsWM w B) :
    IsWM w (Matrix.fromBlocks A 0 0 B) := by
  refine ⟨?_, ?_⟩
  · rintro (i | i) (j | j)
    · exact hA.1 i j
    · simp [Tern]
    · simp [Tern]
    · exact hB.1 i j
  · rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hA.2, hB.2]
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    simp

/-! ### The set of orders of weight `w` -/

/-- The orders `n` for which a weighing matrix `W(n, w)` exists. -/
def Orders (w : ℕ) : Set ℕ := {n | ∃ W : Matrix (Fin n) (Fin n) ℤ, IsWM w W}

lemma mem_orders_of_isWM {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ} {W : Matrix ι ι ℤ}
    (h : IsWM w W) : Fintype.card ι ∈ Orders w :=
  ⟨_, h.reindex (Fintype.equivFin ι)⟩

lemma zero_mem_orders (w : ℕ) : 0 ∈ Orders w :=
  ⟨0, fun i => i.elim0, by ext i; exact i.elim0⟩

lemma add_mem_orders {w a b : ℕ} (ha : a ∈ Orders w) (hb : b ∈ Orders w) :
    a + b ∈ Orders w := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  have := mem_orders_of_isWM (hA.fromBlocks hB)
  simpa using this

lemma mul_mem_orders {w a : ℕ} (ha : a ∈ Orders w) (k : ℕ) : k * a ∈ Orders w := by
  induction k with
  | zero => simpa using zero_mem_orders w
  | succ k ih => rw [Nat.succ_mul]; exact add_mem_orders ih ha

lemma lin_mem_orders {w a b : ℕ} (ha : a ∈ Orders w) (hb : b ∈ Orders w) (x y : ℕ) :
    x * a + y * b ∈ Orders w :=
  add_mem_orders (mul_mem_orders ha x) (mul_mem_orders hb y)

/-! ### Kronecker products -/

lemma kron_transpose {ι κ : Type*} (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp

lemma kron_comm {ι κ : Type*} [Fintype ι] [Fintype κ] {A A' : Matrix ι ι ℤ}
    {B B' : Matrix κ κ ℤ} (hA : A * A' = A' * A) (hB : B * B' = B' * B) :
    (A ⊗ₖ B) * (A' ⊗ₖ B') = (A' ⊗ₖ B') * (A ⊗ₖ B) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hA, hB]

lemma kron_tern {ι κ : Type*} {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}
    (hA : ∀ i j, Tern (A i j)) (hB : ∀ i j, Tern (B i j)) :
    ∀ i j, Tern ((A ⊗ₖ B) i j) := by
  rintro ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.kronecker_apply]
  exact tern_mul (hA a c) (hB b d)

/-- A symmetric weighing matrix: symmetric, ternary, and `S * S = w • 1`. -/
def SymWM {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ℕ) (S : Matrix ι ι ℤ) : Prop :=
  Sᵀ = S ∧ IsWM w S

lemma SymWM.sq {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ} {S : Matrix ι ι ℤ}
    (h : SymWM w S) : S * S = (w : ℤ) • 1 := by
  have := h.2.2
  rwa [h.1] at this

lemma SymWM.kron {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {a b : ℕ} {S : Matrix ι ι ℤ} {T : Matrix κ κ ℤ} (hS : SymWM a S) (hT : SymWM b T) :
    SymWM (a * b) (S ⊗ₖ T) := by
  refine ⟨by rw [kron_transpose, hS.1, hT.1], kron_tern hS.2.1 hT.2.1, ?_⟩
  rw [kron_transpose, hS.1, hT.1, ← Matrix.mul_kronecker_mul, hS.sq, hT.sq,
    Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
  push_cast
  ring_nf

lemma SymWM.reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {w : ℕ} {S : Matrix ι ι ℤ} (h : SymWM w S) (e : ι ≃ κ) : SymWM w (Matrix.reindex e e S) :=
  ⟨by simp [Matrix.reindex_apply, Matrix.transpose_submatrix, h.1], h.2.reindex e⟩

/-! ### Block arrays of commuting symmetric pieces -/

/-- Double sum with antisymmetric off-diagonal terms collapses to the diagonal. -/
lemma sum_sum_eq_diag {r : ℕ} {M : Type*} [AddCommGroup M]
    (hcancel : ∀ x y : M, (2 : ℕ) • x = (2 : ℕ) • y → x = y)
    (f : Fin r → Fin r → M) (hf : ∀ i j, i ≠ j → f i j + f j i = 0) :
    ∑ i, ∑ j, f i j = ∑ i, f i i := by
  have h2 : (2 : ℕ) • ∑ i, ∑ j, f i j = (2 : ℕ) • ∑ i, f i i := by
    have hswap : ∑ i, ∑ j, f i j = ∑ i, ∑ j, f j i := Finset.sum_comm
    calc (2 : ℕ) • ∑ i, ∑ j, f i j = ∑ i, ∑ j, f i j + ∑ i, ∑ j, f j i := by
            rw [two_smul]; nth_rewrite 2 [hswap]; rfl
      _ = ∑ i, ∑ j, (f i j + f j i) := by
            rw [← Finset.sum_add_distrib]; congr 1; ext i; rw [Finset.sum_add_distrib]
      _ = ∑ i, (f i i + f i i) := by
            congr 1; ext i
            rw [Finset.sum_eq_single i]
            · intro j _ hj; exact hf i j (Ne.symm hj)
            · simp
      _ = (2 : ℕ) • ∑ i, f i i := by rw [two_smul, Finset.sum_add_distrib]
  exact hcancel _ _ h2

lemma isWM_array {r k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Fin r → Matrix (Fin k) (Fin k) ℤ) (A : Fin r → Matrix ι ι ℤ) (w : ℕ)
    (hEE : ∀ i, E i * (E i)ᵀ = 1)
    (hEanti : ∀ i j, i ≠ j → E i * (E j)ᵀ + E j * (E i)ᵀ = 0)
    (hEsupp : ∀ a b, ∃ i, ∀ j, j ≠ i → E j a b = 0)
    (hEtern : ∀ i a b, Tern (E i a b))
    (hAsym : ∀ i, (A i)ᵀ = A i) (hAcomm : ∀ i j, A i * A j = A j * A i)
    (hAtern : ∀ i x y, Tern (A i x y))
    (hsum : ∑ i, A i * A i = (w : ℤ) • 1) :
    IsWM w (∑ i, E i ⊗ₖ A i) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, x⟩ ⟨b, y⟩
    obtain ⟨i₀, hi₀⟩ := hEsupp a b
    have hent : (∑ i, E i ⊗ₖ A i) (a, x) (b, y) = ∑ i, E i a b * A i x y := by
      simp [Matrix.sum_apply]
    rw [hent, Finset.sum_eq_single i₀]
    · exact tern_mul (hEtern _ _ _) (hAtern _ _ _)
    · intro j _ hj; rw [hi₀ j hj, zero_mul]
    · simp
  · have hT : (∑ i, E i ⊗ₖ A i)ᵀ = ∑ i, (E i)ᵀ ⊗ₖ A i := by
      rw [Matrix.transpose_sum]
      congr 1; ext1 i; rw [kron_transpose, hAsym]
    rw [hT, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Matrix.mul_kronecker_mul]
    have hcancel : ∀ X Y : Matrix (Fin k × ι) (Fin k × ι) ℤ,
        (2 : ℕ) • X = (2 : ℕ) • Y → X = Y := by
      intro X Y h
      ext p q
      have := congrFun (congrFun h p) q
      simp only [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at this
      omega
    rw [sum_sum_eq_diag hcancel (fun i j => (E i * (E j)ᵀ) ⊗ₖ (A i * A j))]
    · simp_rw [hEE]
      have : ∑ i, (1 : Matrix (Fin k) (Fin k) ℤ) ⊗ₖ (A i * A i) =
          (1 : Matrix (Fin k) (Fin k) ℤ) ⊗ₖ ∑ i, A i * A i := by
        ext ⟨a, x⟩ ⟨b, y⟩
        simp [Matrix.sum_apply, Finset.mul_sum]
      rw [this, hsum, Matrix.kronecker_smul, Matrix.one_kronecker_one]
    · intro i j hij
      rw [hAcomm j i, ← Matrix.add_kronecker, hEanti i j hij, Matrix.zero_kronecker]

/-! ### Concrete sign patterns -/

/-- The `2 × 2` doubling pattern `[[A, B], [B, -A]]`. -/
def E2 : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, -1], !![0, 1; 1, 0]]

/-- The `4 × 4` quaternion pattern with rows `(A,B,C,D), (B,-A,D,-C), (C,-D,-A,B), (D,C,-B,-A)`. -/
def E4 : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![!![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1],
    !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0],
    !![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0],
    !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; 1, 0, 0, 0]]

lemma E2_EE : ∀ i, E2 i * (E2 i)ᵀ = 1 := by decide
lemma E2_anti : ∀ i j, i ≠ j → E2 i * (E2 j)ᵀ + E2 j * (E2 i)ᵀ = 0 := by decide
lemma E2_supp : ∀ a b, ∃ i, ∀ j, j ≠ i → E2 j a b = 0 := by decide
lemma E2_tern : ∀ i a b, Tern (E2 i a b) := by
  intro i a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [Tern, E2]
lemma E2_symm : ∀ i, (E2 i)ᵀ = E2 i := by decide

lemma E4_EE : ∀ i, E4 i * (E4 i)ᵀ = 1 := by decide
lemma E4_anti : ∀ i j, i ≠ j → E4 i * (E4 j)ᵀ + E4 j * (E4 i)ᵀ = 0 := by decide
lemma E4_supp : ∀ a b, ∃ i, ∀ j, j ≠ i → E4 j a b = 0 := by decide
lemma E4_tern : ∀ i a b, Tern (E4 i a b) := by
  intro i a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [Tern, E4]

/-! ### Powers of two: symmetric `W(2^(w-1), w)` -/

lemma symWM_one_unit : SymWM 1 (1 : Matrix (Fin 1) (Fin 1) ℤ) :=
  ⟨by simp, fun i j => tern_one_apply i j, by simp⟩

/-- Symmetric doubling: `SymWM a S` gives `SymWM (a + 1)` of twice the order. -/
lemma symWM_double {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ℕ} {S : Matrix ι ι ℤ}
    (hS : SymWM a S) :
    SymWM (a + 1) (∑ i, E2 i ⊗ₖ ![S, 1] i) := by
  have hsymA : ∀ i, (![S, 1] i)ᵀ = ![S, 1] i := by
    intro i; fin_cases i
    · exact hS.1
    · simp
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_sum]; congr 1; ext1 i; rw [kron_transpose, E2_symm, hsymA]
  · refine isWM_array E2 ![S, 1] (a + 1) E2_EE E2_anti E2_supp E2_tern hsymA ?_ ?_ ?_
    · intro i j; fin_cases i <;> fin_cases j <;> simp
    · intro i x y; fin_cases i
      · exact hS.2.1 x y
      · exact tern_one_apply x y
    · simp [Fin.sum_univ_two, hS.sq, add_smul]

lemma exists_symWM_pow_two (w : ℕ) (hw : 1 ≤ w) : 2 ^ (w - 1) ∈ Orders w := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  suffices h : ∀ v : ℕ, ∃ S : Matrix (Fin (2 ^ v)) (Fin (2 ^ v)) ℤ, SymWM (v + 1) S from
    let ⟨S, hS⟩ := h v; ⟨S, hS.2⟩
  intro v
  induction v with
  | zero => exact ⟨1, symWM_one_unit⟩
  | succ v ih =>
    obtain ⟨S, hS⟩ := ih
    have hD := symWM_double hS
    have hc : Fintype.card (Fin 2 × Fin (2 ^ v)) = 2 ^ (v + 1) := by
      simp [Fintype.card_prod, pow_succ, mul_comm]
    exact ⟨_, hD.reindex ((Fintype.equivFin _).trans (finCongr hc))⟩

/-! ### Odd orders: the quaternion array -/

/-- **Named input.** A symmetric weighing matrix of odd order and weight `k²` exists. -/
def OddSymmetricSquareWeight (k : ℕ) : Prop :=
  ∃ n, Odd n ∧ ∃ S : Matrix (Fin n) (Fin n) ℤ, Sᵀ = S ∧ IsWeighingMatrix (k ^ 2) S

lemma oddSym_zero : OddSymmetricSquareWeight 0 :=
  ⟨1, odd_one, 0, by simp, fun _ _ => by simp, by simp⟩

lemma oddSym_one : OddSymmetricSquareWeight 1 :=
  ⟨1, odd_one, 1, by simp, fun i j => tern_one_apply i j, by simp⟩

lemma oddSym_mul {a b : ℕ} (ha : OddSymmetricSquareWeight a)
    (hb : OddSymmetricSquareWeight b) : OddSymmetricSquareWeight (a * b) := by
  obtain ⟨n, hn, S, hS1, hS2⟩ := ha
  obtain ⟨m, hm, T, hT1, hT2⟩ := hb
  have hK := SymWM.kron (a := a ^ 2) (b := b ^ 2) ⟨hS1, hS2⟩ ⟨hT1, hT2⟩
  have hc : Fintype.card (Fin n × Fin m) = n * m := by simp
  have hR := hK.reindex ((Fintype.equivFin _).trans (finCongr hc))
  refine ⟨n * m, hn.mul hm, _, hR.1, ?_⟩
  rw [mul_pow]; exact hR.2

lemma quaternion_orders {a b c d : ℕ} (ha : OddSymmetricSquareWeight a)
    (hb : OddSymmetricSquareWeight b) (hc : OddSymmetricSquareWeight c)
    (hd : OddSymmetricSquareWeight d) :
    ∃ N, Odd N ∧ 4 * N ∈ Orders (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  obtain ⟨n₁, h₁, S₁, s₁, w₁⟩ := ha
  obtain ⟨n₂, h₂, S₂, s₂, w₂⟩ := hb
  obtain ⟨n₃, h₃, S₃, s₃, w₃⟩ := hc
  obtain ⟨n₄, h₄, S₄, s₄, w₄⟩ := hd
  have W₁ : SymWM (a ^ 2) S₁ := ⟨s₁, w₁⟩
  have W₂ : SymWM (b ^ 2) S₂ := ⟨s₂, w₂⟩
  have W₃ : SymWM (c ^ 2) S₃ := ⟨s₃, w₃⟩
  have W₄ : SymWM (d ^ 2) S₄ := ⟨s₄, w₄⟩
  have I₁ : SymWM 1 (1 : Matrix (Fin n₁) (Fin n₁) ℤ) := ⟨by simp, tern_one_apply, by simp⟩
  have I₂ : SymWM 1 (1 : Matrix (Fin n₂) (Fin n₂) ℤ) := ⟨by simp, tern_one_apply, by simp⟩
  have I₃ : SymWM 1 (1 : Matrix (Fin n₃) (Fin n₃) ℤ) := ⟨by simp, tern_one_apply, by simp⟩
  have I₄ : SymWM 1 (1 : Matrix (Fin n₄) (Fin n₄) ℤ) := ⟨by simp, tern_one_apply, by simp⟩
  set P₁ := ((S₁ ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℤ)) ⊗ₖ (1 : Matrix (Fin n₃) (Fin n₃) ℤ)) ⊗ₖ
    (1 : Matrix (Fin n₄) (Fin n₄) ℤ) with hP₁
  set P₂ := (((1 : Matrix (Fin n₁) (Fin n₁) ℤ) ⊗ₖ S₂) ⊗ₖ (1 : Matrix (Fin n₃) (Fin n₃) ℤ)) ⊗ₖ
    (1 : Matrix (Fin n₄) (Fin n₄) ℤ) with hP₂
  set P₃ := (((1 : Matrix (Fin n₁) (Fin n₁) ℤ) ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℤ)) ⊗ₖ S₃) ⊗ₖ
    (1 : Matrix (Fin n₄) (Fin n₄) ℤ) with hP₃
  set P₄ := (((1 : Matrix (Fin n₁) (Fin n₁) ℤ) ⊗ₖ (1 : Matrix (Fin n₂) (Fin n₂) ℤ)) ⊗ₖ
    (1 : Matrix (Fin n₃) (Fin n₃) ℤ)) ⊗ₖ S₄ with hP₄
  have Q₁ := ((W₁.kron I₂).kron I₃).kron I₄
  have Q₂ := ((I₁.kron W₂).kron I₃).kron I₄
  have Q₃ := ((I₁.kron I₂).kron W₃).kron I₄
  have Q₄ := ((I₁.kron I₂).kron I₃).kron W₄
  let A : Fin 4 → Matrix _ _ ℤ := ![P₁, P₂, P₃, P₄]
  have one_comm : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℤ),
      X * 1 = 1 * X := fun X => by simp
  have one_comm' : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℤ),
      1 * X = X * 1 := fun X => by simp
  have hcomm : ∀ i j, A i * A j = A j * A i := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, hP₁, hP₂, hP₃,
        hP₄] <;>
      repeat' first
        | rfl
        | apply kron_comm
        | exact one_comm _
        | exact one_comm' _
  have hsym : ∀ i, (A i)ᵀ = A i := by
    intro i; fin_cases i
    · exact Q₁.1
    · exact Q₂.1
    · exact Q₃.1
    · exact Q₄.1
  have htern : ∀ i x y, Tern (A i x y) := by
    intro i; fin_cases i
    · exact Q₁.2.1
    · exact Q₂.2.1
    · exact Q₃.2.1
    · exact Q₄.2.1
  have hsum : ∑ i, A i * A i = ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℤ) • 1 := by
    simp only [Fin.sum_univ_four, A, Matrix.cons_val]
    rw [Q₁.sq, Q₂.sq, Q₃.sq, Q₄.sq]
    push_cast
    simp only [mul_one, one_mul, add_smul]
  have hW := isWM_array E4 A _ E4_EE E4_anti E4_supp E4_tern hsym hcomm htern hsum
  refine ⟨n₁ * n₂ * n₃ * n₄, ((h₁.mul h₂).mul h₃).mul h₄, ?_⟩
  have := mem_orders_of_isWM hW
  simpa [Fintype.card_prod, mul_assoc] using this

/-! ### Frobenius step -/

lemma frobenius (a b m : ℕ) (hb : 0 < b) (hab : Nat.Coprime a b) (hm : a * b ≤ m) :
    ∃ x y, x * a + y * b = m := by
  rcases Nat.lt_or_ge 1 b with hb1 | hb1
  · obtain ⟨c, -, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime hab hb1
    set x := c * m % b with hx
    have hxb : x < b := Nat.mod_lt _ hb
    have hxa : x * a ≤ m := by
      calc x * a ≤ b * a := Nat.mul_le_mul_right _ hxb.le
        _ = a * b := mul_comm _ _
        _ ≤ m := hm
    have hmod : x * a % b = m % b := by
      rw [hx, Nat.mod_mul_mod, show c * m * a = m * (a * c) by ring, Nat.mul_mod, hc,
        mul_one, Nat.mod_mod]
    have hdvd : b ∣ m - x * a := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod.symm)
    obtain ⟨y, hy⟩ := hdvd
    exact ⟨x, y, by rw [mul_comm y b, ← hy]; omega⟩
  · have : b = 1 := by omega
    subst this
    exact ⟨0, m, by simp⟩

/-! ### Assembling the asymptotic statement -/

/-- If `w = a² + b² + c² + d²` with odd symmetric pieces of weights `a², b², c², d²`, then
`W(4m, w)` exists for all large `m`. -/
theorem asymptotic_of_decomp {a b c d : ℕ} (ha : OddSymmetricSquareWeight a)
    (hb : OddSymmetricSquareWeight b) (hc : OddSymmetricSquareWeight c)
    (hd : OddSymmetricSquareWeight d) :
    ∀ᶠ m in atTop, ∃ W, IsWeighingMatrix (n := 4 * m) (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) W := by
  set w := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 with hw
  obtain ⟨N, hN, hNmem⟩ := quaternion_orders ha hb hc hd
  rcases Nat.eq_zero_or_pos w with h0 | hpos
  · refine Eventually.of_forall fun m => ⟨0, fun _ _ => by simp, ?_⟩
    rw [h0]; simp
  have h2 : 2 ^ (w - 1) ∈ Orders w := exists_symWM_pow_two w hpos
  have h2' : 4 * 2 ^ (w - 1) ∈ Orders w := mul_mem_orders h2 4
  have hcop : Nat.Coprime N (2 ^ (w - 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hN)
  filter_upwards [eventually_ge_atTop (N * 2 ^ (w - 1))] with m hm
  obtain ⟨x, y, hxy⟩ := frobenius N (2 ^ (w - 1)) m (by positivity) hcop hm
  have := lin_mem_orders hNmem h2' x y
  rw [show x * (4 * N) + y * (4 * 2 ^ (w - 1)) = 4 * m by rw [← hxy]; ring] at this
  exact this

/-- The odd-symmetric input for every `k`, from the input for primes `p ≥ 5`. -/
lemma oddSym_of_primes (h2 : OddSymmetricSquareWeight 2) (h3 : OddSymmetricSquareWeight 3)
    (hP : ∀ p, p.Prime → 5 ≤ p → OddSymmetricSquareWeight p) (k : ℕ) :
    OddSymmetricSquareWeight k := by
  induction k using Nat.recOnMul with
  | zero => exact oddSym_zero
  | one => exact oddSym_one
  | prime p hp =>
    rcases Nat.lt_or_ge p 5 with h | h
    · interval_cases p
      · exact absurd hp Nat.not_prime_zero
      · exact absurd hp Nat.not_prime_one
      · exact h2
      · exact h3
      · exact absurd hp (by decide)
    · exact hP p hp h
  | mul a b ha hb => exact oddSym_mul ha hb

/-! ### The cases `p = 2, 3` from circulant weighing matrices -/

/-- First row of the circulant weighing matrix `CW(7, 4)`. -/
def cw7 : Fin 7 → ℤ := ![1, 0, 0, -1, 0, -1, -1]

/-- First row of the circulant weighing matrix `CW(13, 9)`. -/
def cw13 : Fin 13 → ℤ := ![1, 0, 0, 1, 0, 1, 1, 1, -1, -1, 0, 1, -1]

/-- Back-circulant (hence symmetric) matrix of `CW(7, 4)`. -/
def S7 : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun i j => cw7 (i + j)

/-- Back-circulant (hence symmetric) matrix of `CW(13, 9)`. -/
def S13 : Matrix (Fin 13) (Fin 13) ℤ := Matrix.of fun i j => cw13 (i + j)

lemma oddSym_two : OddSymmetricSquareWeight 2 := by
  refine ⟨7, by decide, S7, by decide, ?_, by decide⟩
  have h : ∀ t, Tern (cw7 t) := by intro t; fin_cases t <;> simp [Tern, cw7]
  intro i j; exact h (i + j)

lemma oddSym_three : OddSymmetricSquareWeight 3 := by
  refine ⟨13, by decide, S13, by decide, ?_, by decide⟩
  have h : ∀ t, Tern (cw13 t) := by intro t; fin_cases t <;> simp [Tern, cw13]
  intro i j; exact h (i + j)

/-- **Asymptotic existence of weighing matrices, conditional form.** Given an odd-order symmetric
weighing matrix of weight `p²` for every prime `p ≥ 5`, the upstream statement
`weighing_matrix_conjecture.variants.asymptotic` holds for every weight `w`. -/
theorem weighing_matrix_conjecture.variants.asymptotic_of_oddSymmetricSquareWeight
    (hP : ∀ p, p.Prime → 5 ≤ p → OddSymmetricSquareWeight p) (w : ℕ) :
    ∀ᶠ m in Filter.atTop, ∃ W, IsWeighingMatrix (n := 4 * m) w W := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares w
  have H := oddSym_of_primes oddSym_two oddSym_three hP
  rw [← h]
  exact asymptotic_of_decomp (H a) (H b) (H c) (H d)

/-- `OddSymmetricSquareWeight k` holds unconditionally for `{2,3}`-smooth `k`. -/
lemma oddSym_of_smooth (k : ℕ) (hk : ∀ p, p.Prime → p ∣ k → p ≤ 3) :
    OddSymmetricSquareWeight k := by
  induction k using Nat.recOnMul with
  | zero => exact oddSym_zero
  | one => exact oddSym_one
  | prime p hp =>
    have := hk p hp dvd_rfl
    interval_cases p
    · exact absurd hp Nat.not_prime_zero
    · exact absurd hp Nat.not_prime_one
    · exact oddSym_two
    · exact oddSym_three
  | mul a b ha hb =>
    exact oddSym_mul (ha fun p hp hpa => hk p hp (dvd_mul_of_dvd_left hpa b))
      (hb fun p hp hpb => hk p hp (dvd_mul_of_dvd_right hpb a))

/-- **Unconditional case.** The upstream statement holds for every weight `w` that is a sum of four
squares of `{2,3}`-smooth numbers. -/
theorem asymptotic_of_smooth (a b c d : ℕ)
    (h : ∀ k ∈ ({a, b, c, d} : Finset ℕ), ∀ p, p.Prime → p ∣ k → p ≤ 3) :
    ∀ᶠ m in Filter.atTop, ∃ W, IsWeighingMatrix (n := 4 * m) (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) W :=
  asymptotic_of_decomp (oddSym_of_smooth a (h a (by simp))) (oddSym_of_smooth b (h b (by simp)))
    (oddSym_of_smooth c (h c (by simp))) (oddSym_of_smooth d (h d (by simp)))

lemma oddSym_two_three (i j : ℕ) : OddSymmetricSquareWeight (2 ^ i * 3 ^ j) := by
  have hpow : ∀ (k e : ℕ), OddSymmetricSquareWeight k → OddSymmetricSquareWeight (k ^ e) := by
    intro k e hk
    induction e with
    | zero => simpa using oddSym_one
    | succ e ih => rw [pow_succ]; exact oddSym_mul ih hk
  exact oddSym_mul (hpow 2 i oddSym_two) (hpow 3 j oddSym_three)

lemma asymptotic_of_decomp' {a b c d w : ℕ} (ha : OddSymmetricSquareWeight a)
    (hb : OddSymmetricSquareWeight b) (hc : OddSymmetricSquareWeight c)
    (hd : OddSymmetricSquareWeight d) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = w) :
    ∀ᶠ m in Filter.atTop, ∃ W, IsWeighingMatrix (n := 4 * m) w W := by
  subst h; exact asymptotic_of_decomp ha hb hc hd

/-- **Unconditional for small weights.** The upstream statement holds for every `w ≤ 50`
(each such `w` is a sum of four squares of `{2,3}`-smooth numbers; `51` is the first that is not). -/
theorem asymptotic_le_fifty (w : ℕ) (hw : w ≤ 50) :
    ∀ᶠ m in Filter.atTop, ∃ W, IsWeighingMatrix (n := 4 * m) w W := by
  interval_cases w
  · exact asymptotic_of_decomp' oddSym_zero oddSym_zero oddSym_zero oddSym_zero (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero oddSym_zero oddSym_zero (oddSym_two_three 0 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero oddSym_zero (oddSym_two_three 0 0) (oddSym_two_three 0 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 0 0) (oddSym_two_three 0 0) (oddSym_two_three 0 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero oddSym_zero oddSym_zero (oddSym_two_three 1 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero oddSym_zero (oddSym_two_three 0 0) (oddSym_two_three 1 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 0 0) (oddSym_two_three 0 0) (oddSym_two_three 1 0) (by norm_num)
  · exact asymptotic_of_decomp' (oddSym_two_three 0 0) (oddSym_two_three 0 0) (oddSym_two_three 0 0) (oddSym_two_three 1 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero oddSym_zero (oddSym_two_three 1 0) (oddSym_two_three 1 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero oddSym_zero oddSym_zero (oddSym_two_three 0 1) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero oddSym_zero (oddSym_two_three 0 0) (oddSym_two_three 0 1) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 0 0) (oddSym_two_three 0 0) (oddSym_two_three 0 1) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 1 0) (oddSym_two_three 1 0) (oddSym_two_three 1 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero oddSym_zero (oddSym_two_three 1 0) (oddSym_two_three 0 1) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 0 0) (oddSym_two_three 1 0) (oddSym_two_three 0 1) (by norm_num)
  · exact asymptotic_of_decomp' (oddSym_two_three 0 0) (oddSym_two_three 0 0) (oddSym_two_three 1 0) (oddSym_two_three 0 1) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero oddSym_zero oddSym_zero (oddSym_two_three 2 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero oddSym_zero (oddSym_two_three 0 0) (oddSym_two_three 2 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero oddSym_zero (oddSym_two_three 0 1) (oddSym_two_three 0 1) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 0 0) (oddSym_two_three 0 1) (oddSym_two_three 0 1) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero oddSym_zero (oddSym_two_three 1 0) (oddSym_two_three 2 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 0 0) (oddSym_two_three 1 0) (oddSym_two_three 2 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 1 0) (oddSym_two_three 0 1) (oddSym_two_three 0 1) (by norm_num)
  · exact asymptotic_of_decomp' (oddSym_two_three 0 0) (oddSym_two_three 1 0) (oddSym_two_three 0 1) (oddSym_two_three 0 1) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 1 0) (oddSym_two_three 1 0) (oddSym_two_three 2 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero oddSym_zero (oddSym_two_three 0 1) (oddSym_two_three 2 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 0 0) (oddSym_two_three 0 1) (oddSym_two_three 2 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 0 1) (oddSym_two_three 0 1) (oddSym_two_three 0 1) (by norm_num)
  · exact asymptotic_of_decomp' (oddSym_two_three 0 0) (oddSym_two_three 0 1) (oddSym_two_three 0 1) (oddSym_two_three 0 1) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 1 0) (oddSym_two_three 0 1) (oddSym_two_three 2 0) (by norm_num)
  · exact asymptotic_of_decomp' (oddSym_two_three 0 0) (oddSym_two_three 1 0) (oddSym_two_three 0 1) (oddSym_two_three 2 0) (by norm_num)
  · exact asymptotic_of_decomp' (oddSym_two_three 1 0) (oddSym_two_three 0 1) (oddSym_two_three 0 1) (oddSym_two_three 0 1) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero oddSym_zero (oddSym_two_three 2 0) (oddSym_two_three 2 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 0 0) (oddSym_two_three 2 0) (oddSym_two_three 2 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 0 1) (oddSym_two_three 0 1) (oddSym_two_three 2 0) (by norm_num)
  · exact asymptotic_of_decomp' (oddSym_two_three 0 0) (oddSym_two_three 0 1) (oddSym_two_three 0 1) (oddSym_two_three 2 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero oddSym_zero oddSym_zero (oddSym_two_three 1 1) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero oddSym_zero (oddSym_two_three 0 0) (oddSym_two_three 1 1) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 0 0) (oddSym_two_three 0 0) (oddSym_two_three 1 1) (by norm_num)
  · exact asymptotic_of_decomp' (oddSym_two_three 0 0) (oddSym_two_three 0 0) (oddSym_two_three 0 0) (oddSym_two_three 1 1) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero oddSym_zero (oddSym_two_three 1 0) (oddSym_two_three 1 1) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 0 0) (oddSym_two_three 1 0) (oddSym_two_three 1 1) (by norm_num)
  · exact asymptotic_of_decomp' (oddSym_two_three 0 0) (oddSym_two_three 0 0) (oddSym_two_three 1 0) (oddSym_two_three 1 1) (by norm_num)
  · exact asymptotic_of_decomp' (oddSym_two_three 0 1) (oddSym_two_three 0 1) (oddSym_two_three 0 1) (oddSym_two_three 2 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 1 0) (oddSym_two_three 1 0) (oddSym_two_three 1 1) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero oddSym_zero (oddSym_two_three 0 1) (oddSym_two_three 1 1) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 0 0) (oddSym_two_three 0 1) (oddSym_two_three 1 1) (by norm_num)
  · exact asymptotic_of_decomp' (oddSym_two_three 0 0) (oddSym_two_three 0 0) (oddSym_two_three 0 1) (oddSym_two_three 1 1) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 2 0) (oddSym_two_three 2 0) (oddSym_two_three 2 0) (by norm_num)
  · exact asymptotic_of_decomp' oddSym_zero (oddSym_two_three 1 0) (oddSym_two_three 0 1) (oddSym_two_three 1 1) (by norm_num)
  · exact asymptotic_of_decomp' (oddSym_two_three 0 0) (oddSym_two_three 1 0) (oddSym_two_three 0 1) (oddSym_two_three 1 1) (by norm_num)

/-! ## The odd symmetric pieces: `OddSymmetricSquareWeight p` for every odd prime `p`

Own construction. Let `𝔽 = GF(p³)`, `η` the quadratic character of `ZMod p`, `λ` that of `𝔽`, and
`h x = η (Tr x) · λ x`. Since `[𝔽 : 𝔽_p] = 3` is odd, `λ` restricts to `η` on `𝔽_p`, so `h` is
constant on cosets of `𝔽_pˣ`. Its multiplicative autocorrelation `∑ₓ h x · h (b x)` is
`p²(p - 1)` for `b ∈ 𝔽_pˣ` and `0` otherwise (for `b ∉ 𝔽_p` the map `x ↦ (Tr x, Tr (b x))` is
onto `𝔽_p²` and `∑ η = 0`). Hence `M s t = h̄ (s t)` on `H = 𝔽ˣ / 𝔽_pˣ`, of odd order
`p² + p + 1`, is a symmetric weighing matrix of weight `p²`. -/

namespace SW

/-- Sum of `φ ∘ f` when every fibre of `f` has `k` elements. -/
lemma sum_comp_of_fibers {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β)
    (k : ℕ) (hk : ∀ b, (Finset.univ.filter (fun a => f a = b)).card = k) (φ : β → ℤ) :
    ∑ a, φ (f a) = k * ∑ b, φ b := by
  rw [← Finset.sum_fiberwise Finset.univ f (fun a => φ (f a)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => φ b) (fun a ha => by
    rw [(Finset.mem_filter.mp ha).2]), Finset.sum_const, hk b, nsmul_eq_mul]

lemma card_eq_of_fibers {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β)
    (k : ℕ) (hk : ∀ b, (Finset.univ.filter (fun a => f a = b)).card = k) :
    Fintype.card α = Fintype.card β * k := by
  have := sum_comp_of_fibers f k hk (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this.trans (mul_comm _ _)

/-- Fibres of a surjective additive hom of finite groups all have the size of the kernel. -/
lemma addHom_fibers {G A : Type*} [AddGroup G] [Fintype G] [AddMonoid A] [DecidableEq A]
    (f : G →+ A) (hf : Function.Surjective f) (b : A) :
    (Finset.univ.filter (fun a => f a = b)).card =
      (Finset.univ.filter (fun a => f a = 0)).card :=
  AddMonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf 0)

lemma monoidHom_fibers {G M : Type*} [Group G] [Fintype G] [Monoid M] [DecidableEq M]
    (f : G →* M) (hf : Function.Surjective f) (b : M) :
    (Finset.univ.filter (fun a => f a = b)).card =
      (Finset.univ.filter (fun a => f a = 1)).card :=
  MonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf 1)

variable (p : ℕ) [hp : Fact p.Prime]

local notation "𝔽" => GaloisField p 3

noncomputable local instance instFintypeGF : Fintype 𝔽 := Fintype.ofFinite _
noncomputable local instance instDecEqGF : DecidableEq 𝔽 := Classical.decEq _

lemma card_F : Fintype.card 𝔽 = p ^ 3 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card p 3 (by norm_num)]

/-- The absolute trace `GF(p³) → 𝔽_p`. -/
noncomputable def tr : 𝔽 →ₗ[ZMod p] ZMod p := Algebra.trace (ZMod p) 𝔽

lemma tr_nondeg {a : 𝔽} (h : ∀ x, tr p (a * x) = 0) : a = 0 :=
  (traceForm_nondegenerate (ZMod p) 𝔽).1 a (fun x => by simpa [tr] using h x)



lemma ringChar_F : ringChar 𝔽 = p := ringChar.eq 𝔽 p

lemma tr_surj : Function.Surjective (tr p) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, tr p x ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero (tr_nondeg p (a := 1) (fun x => by rw [one_mul]; exact h x))
  intro c
  refine ⟨(c / tr p x₀) • x₀, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx₀]

/-- Kernel size of the trace: `p²`. -/
lemma tr_fiber (b : ZMod p) :
    (Finset.univ.filter (fun a => tr p a = b)).card = p ^ 2 := by
  have hf := addHom_fibers (tr p).toAddMonoidHom (tr_surj p)
  have hk := card_eq_of_fibers (tr p) _ (fun b => hf b)
  rw [card_F, ZMod.card] at hk
  have : (Finset.univ.filter (fun a => tr p a = 0)).card = p ^ 2 := by
    have hp0 : 0 < p := hp.out.pos
    have : p ^ 3 = p * p ^ 2 := by ring
    rw [this] at hk
    exact (Nat.eq_of_mul_eq_mul_left hp0 hk).symm
  rw [← this]; exact hf b

/-- `η`: the quadratic character of `𝔽_p`; `λ`: that of `GF(p³)`. -/
noncomputable abbrev η : MulChar (ZMod p) ℤ := quadraticChar (ZMod p)
noncomputable abbrev lam : MulChar 𝔽 ℤ := quadraticChar 𝔽

lemma sum_eta_sq : ∑ t : ZMod p, η p t * η p t = p - 1 := by
  have : ∀ t : ZMod p, η p t * η p t = if t = 0 then 0 else 1 := by
    intro t
    split_ifs with ht
    · simp [ht]
    · rw [← sq]; exact quadraticChar_sq_one ht
  simp_rw [this]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.univ.filter (fun t : ZMod p => ¬ t = 0)).card = p - 1 := by
    rw [Finset.filter_ne' Finset.univ (0 : ZMod p), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
  rw [this, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]

lemma sum_eta (hp2 : p ≠ 2) : ∑ t : ZMod p, η p t = 0 :=
  quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2)

/-- The sequence: `h x = η(tr x) · λ(x)`. -/
noncomputable def h (x : 𝔽) : ℤ := η p (tr p x) * lam p x

lemma tern_qc {K : Type*} [Field K] [Fintype K] [DecidableEq K] (a : K) :
    Tern (quadraticChar K a) := by
  by_cases ha : a = 0
  · simp [ha, Tern]
  · rcases quadraticChar_dichotomy ha with h | h <;> simp [h, Tern]

lemma tern_h (x : 𝔽) : Tern (h p x) := tern_mul (tern_qc _) (tern_qc _)

lemma lam_sq {x : 𝔽} (hx : x ≠ 0) : lam p x * lam p x = 1 := by
  rw [← sq]; exact quadraticChar_sq_one hx

/-- Factor `λ(b)` out of the autocorrelation. -/
lemma autocorr_eq (b : 𝔽) :
    ∑ x, h p x * h p (b * x) = lam p b * ∑ x, η p (tr p x) * η p (tr p (b * x)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · simp [hx, h]
  · simp only [h, map_mul]
    have := lam_sq p hx
    linear_combination (η p (tr p x) * η p (tr p (b * x)) * lam p b) * this

/-- On the base field the two characters agree (odd degree). -/
lemma lam_algebraMap (hp2 : p ≠ 2) (c : ZMod p) : lam p (algebraMap (ZMod p) 𝔽 c) = η p c := by
  by_cases hc : c = 0
  · simp [hc]
  have hc' : algebraMap (ZMod p) 𝔽 c ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (algebraMap (ZMod p) 𝔽).injective]
  have hF : ringChar 𝔽 ≠ 2 := by rw [ringChar_F]; exact hp2
  have hZ : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [quadraticChar_eq_pow_of_char_ne_two hF hc', quadraticChar_eq_pow_of_char_ne_two hZ hc]
  have hpow : algebraMap (ZMod p) 𝔽 c ^ (Fintype.card 𝔽 / 2) =
      algebraMap (ZMod p) 𝔽 (c ^ (Fintype.card (ZMod p) / 2)) := by
    rw [← map_pow]
    congr 1
    rw [card_F, ZMod.card]
    have hodd : Odd p := hp.out.odd_of_ne_two hp2
    obtain ⟨m, rfl⟩ := hodd
    have h1 : c ^ (2 * m) = 1 := by
      have := ZMod.pow_card_sub_one_eq_one hc
      simpa using this
    have e1 : (2 * m + 1) ^ 3 / 2 = m + 2 * m * (2 * m ^ 2 + 3 * m + 1) := by
      have : (2 * m + 1) ^ 3 = 2 * (m + 2 * m * (2 * m ^ 2 + 3 * m + 1)) + 1 := by ring
      omega
    have e2 : (2 * m + 1) / 2 = m := by omega
    rw [e1, e2, pow_add, pow_mul, h1, one_pow, mul_one]
  have hone : ∀ y : ZMod p, algebraMap (ZMod p) 𝔽 y = 1 ↔ y = 1 := fun y => by
    rw [← map_one (algebraMap (ZMod p) 𝔽)]; exact (algebraMap (ZMod p) 𝔽).injective.eq_iff
  rw [hpow]
  simp only [hone]


lemma tr_algebraMap_mul (c : ZMod p) (x : 𝔽) :
    tr p (algebraMap (ZMod p) 𝔽 c * x) = c * tr p x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Autocorrelation at a base-field shift. -/
lemma autocorr_base (hp2 : p ≠ 2) {c : ZMod p} (hc : c ≠ 0) :
    ∑ x, h p x * h p (algebraMap (ZMod p) 𝔽 c * x) = (p : ℤ) ^ 2 * (p - 1) := by
  rw [autocorr_eq, lam_algebraMap p hp2]
  simp_rw [tr_algebraMap_mul, map_mul]
  have e : ∀ x : 𝔽, η p (tr p x) * (η p c * η p (tr p x)) =
      η p c * (η p (tr p x) * η p (tr p x)) := fun x => by ring
  simp_rw [e, ← Finset.mul_sum]
  rw [sum_comp_of_fibers (tr p) (p ^ 2) (tr_fiber p) (fun t => η p t * η p t), sum_eta_sq,
    ← mul_assoc, ← map_mul, ← sq, quadraticChar_sq_one' hc]
  push_cast; ring

/-- The pair map `x ↦ (tr x, tr (b x))`. -/
noncomputable def L (b : 𝔽) : 𝔽 →ₗ[ZMod p] ZMod p × ZMod p :=
  LinearMap.prod (tr p) ((tr p).comp (LinearMap.mulLeft (ZMod p) b))

lemma L_surj {b : 𝔽} (hb : b ∉ Set.range (algebraMap (ZMod p) 𝔽)) :
    Function.Surjective (L p b) := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨f, hf0, hfle⟩ :=
    Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  set c₁ := f (1, 0)
  set c₂ := f (0, 1)
  have hf : ∀ a c : ZMod p, f (a, c) = a * c₁ + c * c₂ := by
    intro a c
    have : ((a, c) : ZMod p × ZMod p) = a • (1, 0) + c • (0, 1) := by simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hzero : ∀ x : 𝔽, tr p ((algebraMap (ZMod p) 𝔽 c₁ + algebraMap (ZMod p) 𝔽 c₂ * b) * x)
      = 0 := by
    intro x
    have hx : f (tr p x, tr p (b * x)) = 0 := hfle ⟨x, rfl⟩
    rw [hf] at hx
    rw [add_mul, map_add, mul_assoc, tr_algebraMap_mul, tr_algebraMap_mul]
    linear_combination hx
  have hcomb := tr_nondeg p hzero
  have hc₂ : c₂ = 0 := by
    by_contra h2
    apply hb
    refine ⟨-c₁ / c₂, ?_⟩
    have : algebraMap (ZMod p) 𝔽 c₂ ≠ 0 := by
      rwa [ne_eq, map_eq_zero_iff _ (algebraMap (ZMod p) 𝔽).injective]
    rw [map_div₀, map_neg]
    field_simp
    linear_combination -hcomb
  have hc₁ : c₁ = 0 := by
    rw [hc₂, map_zero, zero_mul, add_zero, map_eq_zero_iff _ (algebraMap (ZMod p) 𝔽).injective]
      at hcomb
    exact hcomb
  apply hf0
  ext <;> simp [c₁, c₂] at hc₁ hc₂ ⊢ <;> assumption

/-- Autocorrelation off the base field vanishes. -/
lemma autocorr_off (hp2 : p ≠ 2) {b : 𝔽} (hb : b ∉ Set.range (algebraMap (ZMod p) 𝔽)) :
    ∑ x, h p x * h p (b * x) = 0 := by
  rw [autocorr_eq]
  have hfib := addHom_fibers (L p b).toAddMonoidHom (L_surj p hb)
  have := sum_comp_of_fibers (L p b) _ (fun y => hfib y) (fun y => η p y.1 * η p y.2)
  have hL : ∀ x, L p b x = (tr p x, tr p (b * x)) := fun x => rfl
  simp only [hL] at this
  rw [this, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_eta p hp2]
  simp


lemma h_zero : h p 0 = 0 := by simp [h]

/-- Sum over `𝔽ˣ` equals sum over `𝔽` for a function vanishing at `0`. -/
lemma sum_units_eq (g : 𝔽 → ℤ) (hg : g 0 = 0) : ∑ u : 𝔽ˣ, g u = ∑ x, g x := by
  rw [Fintype.sum_eq_add_sum_subtype_ne g 0, hg, zero_add]
  exact Fintype.sum_equiv (unitsEquivNeZero) _ _ (fun u => rfl)

/-- The base-field units inside `GF(p³)ˣ`. -/
noncomputable def K : Subgroup 𝔽ˣ := (Units.map (algebraMap (ZMod p) 𝔽).toMonoidHom).range

lemma map_units_injective :
    Function.Injective (Units.map (algebraMap (ZMod p) 𝔽).toMonoidHom) := by
  intro a b hab
  ext
  have := congrArg (fun u : 𝔽ˣ => (u : 𝔽)) hab
  simpa using (algebraMap (ZMod p) 𝔽).injective this

lemma mem_K {u : 𝔽ˣ} : u ∈ K p ↔ (u : 𝔽) ∈ Set.range (algebraMap (ZMod p) 𝔽) := by
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl; simp at hc; exact u.ne_zero hc.symm
    refine ⟨Units.mk0 c hc0, ?_⟩
    ext; simpa using hc

lemma h_mul_K (hp2 : p ≠ 2) (u k : 𝔽ˣ) (hk : k ∈ K p) : h p ((u * k : 𝔽ˣ) : 𝔽) = h p u := by
  obtain ⟨c, hc⟩ := (mem_K p).1 hk
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact k.ne_zero hc.symm
  rw [Units.val_mul, ← hc, mul_comm, h, h, tr_algebraMap_mul, map_mul, map_mul,
    lam_algebraMap p hp2]
  have : η p c * η p c = 1 := by rw [← sq]; exact quadraticChar_sq_one hc0
  linear_combination (η p (tr p u) * lam p u) * this

local notation "H" => 𝔽ˣ ⧸ K p

noncomputable local instance instFintypeH : Fintype H := Fintype.ofFinite _
noncomputable local instance instDecEqH : DecidableEq H := Classical.decEq _

/-- `h` descends to the quotient `GF(p³)ˣ / GF(p)ˣ`. -/
noncomputable def hbar (hp2 : p ≠ 2) (t : H) : ℤ :=
  Quotient.liftOn' t (fun u : 𝔽ˣ => h p u) (fun a b hab => by
    have hab' : a⁻¹ * b ∈ K p := QuotientGroup.leftRel_apply.mp hab
    have : b = a * (a⁻¹ * b) := by group
    rw [this, h_mul_K p hp2 a _ hab'])

lemma hbar_mk (hp2 : p ≠ 2) (u : 𝔽ˣ) : hbar p hp2 (u : H) = h p u := rfl

lemma K_fiber (b : H) :
    (Finset.univ.filter (fun u : 𝔽ˣ => (QuotientGroup.mk' (K p)) u = b)).card = p - 1 := by
  classical
  rw [monoidHom_fibers _ (QuotientGroup.mk'_surjective _) b]
  have : (Finset.univ.filter (fun u : 𝔽ˣ => (QuotientGroup.mk' (K p)) u = 1)) =
      Finset.univ.filter (fun u : 𝔽ˣ => u ∈ K p) := by
    ext u; simp [QuotientGroup.eq_one_iff]
  rw [this, ← Fintype.card_subtype]
  have := Fintype.card_coeSort_range (map_units_injective p)
  rw [ZMod.card_units] at this
  rw [← this]
  exact Fintype.card_congr (Equiv.refl _)

lemma card_H : Fintype.card H = p ^ 2 + p + 1 := by
  have h1 := card_eq_of_fibers (QuotientGroup.mk' (K p)) (p - 1) (K_fiber p)
  rw [Fintype.card_units, card_F] at h1
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have : p ^ 3 - 1 = (p ^ 2 + p + 1) * (p - 1) := by
    zify [hp1, Nat.one_le_pow 3 p hp1]; ring
  rw [this] at h1
  exact (Nat.eq_of_mul_eq_mul_right (by have := hp.out.one_lt; omega) h1).symm

/-- The group-developed matrix on the quotient. -/
noncomputable def Mbar (hp2 : p ≠ 2) : Matrix H H ℤ := Matrix.of fun s t => hbar p hp2 (s * t)

lemma Mbar_autocorr (hp2 : p ≠ 2) (c : H) :
    ∑ r : H, hbar p hp2 r * hbar p hp2 (c * r) = if c = 1 then (p : ℤ) ^ 2 else 0 := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective c
  have key : ((p - 1 : ℕ) : ℤ) * ∑ r : H, hbar p hp2 r * hbar p hp2 ((b : H) * r) =
      ∑ x : 𝔽, h p x * h p ((b : 𝔽) * x) := by
    rw [← sum_comp_of_fibers (QuotientGroup.mk' (K p)) (p - 1) (K_fiber p)
      (fun r => hbar p hp2 r * hbar p hp2 ((b : H) * r))]
    rw [← sum_units_eq p (fun x => h p x * h p ((b : 𝔽) * x)) (by simp [h_zero])]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [QuotientGroup.mk'_apply]
    rw [← QuotientGroup.mk_mul, hbar_mk, hbar_mk, Units.val_mul]
  have hp1 : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by
    have := hp.out.one_lt; exact_mod_cast (by omega : 0 < p - 1)
  split_ifs with hc
  · have hbK : b ∈ K p := (QuotientGroup.eq_one_iff b).mp hc
    obtain ⟨c₀, hc₀⟩ := (mem_K p).1 hbK
    have hc₀0 : c₀ ≠ 0 := by rintro rfl; simp at hc₀; exact b.ne_zero hc₀.symm
    rw [← hc₀, autocorr_base p hp2 hc₀0] at key
    have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      have := hp.out.one_lt; push_cast [Nat.cast_sub this.le]; ring
    rw [this] at key hp1
    have := mul_left_cancel₀ hp1.ne' (key.trans (by ring : (p : ℤ) ^ 2 * (p - 1) = (p - 1) * p ^ 2))
    exact this
  · have hbK : b ∉ K p := fun hb => hc ((QuotientGroup.eq_one_iff b).mpr hb)
    rw [autocorr_off p hp2 (fun hr => hbK ((mem_K p).2 hr))] at key
    exact (mul_eq_zero.mp key).resolve_left hp1.ne'

lemma symWM_Mbar (hp2 : p ≠ 2) : SymWM (p ^ 2) (Mbar p hp2) := by
  refine ⟨?_, fun s t => ?_, ?_⟩
  · ext s t; simp only [Mbar, Matrix.transpose_apply, Matrix.of_apply]; exact congrArg _ (mul_comm t s)
  · obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (s * t)
    simp only [Mbar, Matrix.of_apply, ← hu, hbar_mk]
    exact tern_h p _
  · ext s t
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    simp only [Mbar, Matrix.transpose_apply, Matrix.of_apply]
    have e : ∑ r : H, hbar p hp2 (s * r) * hbar p hp2 (t * r) =
        ∑ r : H, hbar p hp2 r * hbar p hp2 ((t * s⁻¹) * r) := by
      refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ (fun r => ?_)
      simp only [Equiv.coe_mulLeft]
      congr 2
      group
    rw [e, Mbar_autocorr]
    have : t * s⁻¹ = 1 ↔ s = t := by rw [mul_inv_eq_one, eq_comm]
    by_cases hst : s = t <;> simp [hst, this]

/-- **The named input, proved.** For every odd prime `p` there is a symmetric weighing matrix of
odd order `p² + p + 1` and weight `p²`. -/
theorem oddSymmetricSquareWeight_prime (hp2 : p ≠ 2) : OddSymmetricSquareWeight p := by
  have hR := (symWM_Mbar p hp2).reindex ((Fintype.equivFin H).trans (finCongr (card_H p)))
  refine ⟨p ^ 2 + p + 1, ?_, _, hR.1, hR.2⟩
  have : Even (p ^ 2 + p) := by
    have : p ^ 2 + p = p * (p + 1) := by ring
    rw [this]; exact Nat.even_mul_succ_self p
  exact this.add_one

end SW

/-- `OddSymmetricSquareWeight p` holds for every prime `p` (`p = 2` from `CW(7,4)`, odd `p`
from the group-developed matrix on `GF(p³)ˣ / GF(p)ˣ`). -/
theorem oddSymmetricSquareWeight_of_prime (p : ℕ) (hp : p.Prime) : OddSymmetricSquareWeight p := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact oddSym_two
  · have := Fact.mk hp
    exact SW.oddSymmetricSquareWeight_prime p hp2

theorem weighing_matrix_conjecture.variants.asymptotic (w : ℕ) :
    ∀ᶠ m in Filter.atTop, ∃ W, IsWeighingMatrix (n := 4 * m) w W :=
  weighing_matrix_conjecture.variants.asymptotic_of_oddSymmetricSquareWeight
    (fun p hp _ => oddSymmetricSquareWeight_of_prime p hp) w

end WeighingMatrix
