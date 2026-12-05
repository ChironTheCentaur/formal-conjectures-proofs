module

public import Mathlib

/-!
# Asymptotic existence of weighing matrices: reduction to odd symmetric pieces

Upstream: `google-deepmind/formal-conjectures`, `FormalConjectures/Wikipedia/WeighingMatrix.lean`
@ `5df6107b116f`, theorem `WeighingMatrix.weighing_matrix_conjecture.variants.asymptotic`.
The definition `IsWeighingMatrix` is copied verbatim from upstream.

*Status: PARTIAL.* This file proves the upstream statement for every weight `w`, assuming one
named input, `OddSymmetricSquareWeight p` for every prime `p ≥ 5`: a symmetric weighing matrix of
odd order and weight `p²` exists. The cases `p = 2, 3` are proved here from explicit circulant
weighing matrices `CW(7, 4)` and `CW(13, 9)`, so the statement is proved unconditionally for every
`w` that is a sum of four squares of `{2,3}`-smooth numbers (`asymptotic_of_smooth`), in
particular for every `w ≤ 50` (`asymptotic_le_fifty`).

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

end WeighingMatrix
