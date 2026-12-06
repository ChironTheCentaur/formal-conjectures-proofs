module

public import Mathlib

/-!
# Green's Open Problem 27: Bounds on sets without unique sums mod `p`

Upstream: `FormalConjectures/GreensOpenProblems/27.lean` and
`FormalConjecturesForMathlib/Combinatorics/Basic.lean`
(`google-deepmind/formal-conjectures` @ `5df6107b`).

We prove both historical benchmark bounds on $m(p)$:
* `Green27.green_27.variants.previous_lower`: $\log p \ll m(p)$ (Straus 1976), via a minimal
  set $A \subset \mathbb{Z}/p\mathbb{Z}$, a full-rank integer matrix of additive quadruple
  relations, and Hadamard's determinant inequality (`Orientation.abs_volumeForm_apply_le`).
* `Green27.green_27.variants.previous_upper`: $m(p) \ll \sqrt{p}$ (Bedert 2023), via an
  explicit $O(\sqrt{p})$ construction $U \cup V \subset \mathbb{Z}/p\mathbb{Z}$ in which every
  element of $\mathbb{Z}/p\mathbb{Z}$ has at least three ordered representations in $U \times V$
  with pairwise distinct first coordinates.
-/

@[expose] public section

open Asymptotics Filter Set

/--
`allUniqueSums A` is the set of elements in `α` that can be written as the sum of exactly one
unordered pair of elements from `A`.
-/
def allUniqueSums {α : Type*} [AddCommMonoid α] (A : Set α) : Set α :=
  { n | ∃ p : α × α, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n ∧
      ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ + a₂ = n → (a₁ = p.1 ∧ a₂ = p.2) ∨ (a₁ = p.2 ∧ a₂ = p.1) }

/--
A set `A` has no unique representation in its sumset `A + A` if for every pair of elements
`a₁, a₂ ∈ A`, there exist another pair of elements `b₁, b₂ ∈ A` such that `a₁ + a₂ = b₁ + b₂`
and `{a₁, a₂} ≠ {b₁, b₂}`.
-/
def HasNoUniqueRepresentation {α : Type*} [AddCommMonoid α] (A : Finset α) : Prop :=
  allUniqueSums (A : Set α) = ∅

namespace Green27

/--
This is $m(p)$ in [Be23]: the size of the smallest set $A \subset \mathbb{Z} / p\mathbb{Z}$ (with
at least two elements) for which no element in the sumset $A + A$ has a unique representation.
-/
noncomputable def m (p : ℕ) : ℝ :=
  (sInf { (A.card) | (A : Finset (ZMod p)) (_ : 2 ≤ A.card) (_ : HasNoUniqueRepresentation A) } : ℝ)

/-- `atTop` restricted to prime numbers. -/
def primesAtTop : Filter ℕ := atTop ⊓ 𝓟 {p : ℕ | p.Prime}

/-! ### Helper lemmas for `HasNoUniqueRepresentation` and `m` -/

private lemma hasNoUniqueRepresentation_iff {α : Type*} [AddCommMonoid α] (A : Finset α) :
    HasNoUniqueRepresentation A ↔
      ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∃ b₁ ∈ A, ∃ b₂ ∈ A,
        b₁ + b₂ = a₁ + a₂ ∧ ¬ ((b₁ = a₁ ∧ b₂ = a₂) ∨ (b₁ = a₂ ∧ b₂ = a₁)) := by
  unfold HasNoUniqueRepresentation allUniqueSums
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h a₁ ha₁ a₂ ha₂
    have hnot := h (a₁ + a₂)
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_forall] at hnot
    obtain ⟨b₁, hb₁, b₂, hb₂, hsum, hneq⟩ := hnot (a₁, a₂) ha₁ ha₂ rfl
    exact ⟨b₁, hb₁, b₂, hb₂, hsum, hneq⟩
  · intro h n ⟨⟨a₁, a₂⟩, ha₁, ha₂, hsum, huniq⟩
    obtain ⟨b₁, hb₁, b₂, hb₂, hbsum, hneq⟩ := h a₁ ha₁ a₂ ha₂
    exact hneq (huniq b₁ hb₁ b₂ hb₂ (hbsum.trans hsum))

private lemma exists_hasNoUniqueRepresentation {p : ℕ} (hp : 3 ≤ p) :
    ∃ A : Finset (ZMod p), 2 ≤ A.card ∧ HasNoUniqueRepresentation A := by
  have : NeZero p := ⟨by omega⟩
  refine ⟨Finset.univ, by rw [Finset.card_univ, ZMod.card]; omega, ?_⟩
  rw [hasNoUniqueRepresentation_iff]
  intro a₁ _ a₂ _
  have hsub : (Finset.univ \ ({a₁, a₂} : Finset (ZMod p))).Nonempty := by
    rw [← Finset.card_pos]
    have hle : ({a₁, a₂} : Finset (ZMod p)).card ≤ 2 := Finset.card_le_two
    have hcard : (Finset.univ : Finset (ZMod p)).card = p := by rw [Finset.card_univ, ZMod.card]
    have hdiff := Finset.le_card_sdiff ({a₁, a₂} : Finset (ZMod p)) Finset.univ
    omega
  obtain ⟨c, hc⟩ := hsub
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hc
  refine ⟨c, Finset.mem_univ _, a₁ + a₂ - c, Finset.mem_univ _, by abel, ?_⟩
  rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
  · exact hc.1 rfl
  · exact hc.2 rfl

private lemma m_nonneg (p : ℕ) : 0 ≤ m p := by
  unfold m
  exact Real.sInf_nonneg fun x hx => by
    rcases hx with ⟨A, -, -, rfl⟩
    exact Nat.cast_nonneg _

private lemma m_le_card {p : ℕ} {A : Finset (ZMod p)} (h2 : 2 ≤ A.card)
    (hA : HasNoUniqueRepresentation A) : m p ≤ (A.card : ℝ) := by
  unfold m
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro x ⟨B, -, -, rfl⟩
    exact Nat.cast_nonneg _
  · exact ⟨A, h2, hA, rfl⟩

private lemma exists_minimal_set {p : ℕ} (hp : 3 ≤ p) :
    ∃ A : Finset (ZMod p),
      2 ≤ A.card ∧ HasNoUniqueRepresentation A ∧ (A.card : ℝ) = m p ∧
      ∀ B : Finset (ZMod p), 2 ≤ B.card → HasNoUniqueRepresentation B → A.card ≤ B.card := by
  let S : Set ℕ := { k | ∃ A : Finset (ZMod p), 2 ≤ A.card ∧ HasNoUniqueRepresentation A ∧ A.card = k }
  have hS_ne : S.Nonempty := by
    obtain ⟨A, h2, hA⟩ := exists_hasNoUniqueRepresentation hp
    exact ⟨A.card, A, h2, hA, rfl⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hS_ne
  obtain ⟨A, h2, hA, hcard⟩ := hmem
  have hmin : ∀ B : Finset (ZMod p), 2 ≤ B.card → HasNoUniqueRepresentation B → A.card ≤ B.card := by
    intro B hB2 hB
    rw [hcard]
    exact Nat.sInf_le ⟨B, hB2, hB, rfl⟩
  refine ⟨A, h2, hA, ?_, hmin⟩
  apply le_antisymm
  · unfold m
    apply le_csInf
    · exact ⟨(A.card : ℝ), A, h2, hA, rfl⟩
    · rintro x ⟨B, hB2, hB, rfl⟩
      exact_mod_cast hmin B hB2 hB
  · exact m_le_card h2 hA

/-! ### Part 1: Straus's lower bound (`log p ≪ m(p)`) -/

private def quadRowZ {n : ℕ} (q : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (s : Fin (n + 1)) : ℤ :=
  (if s = q.1 then 1 else 0) + (if s = q.2.1 then 1 else 0) -
    (if s = q.2.2.1 then 1 else 0) - (if s = q.2.2.2 then 1 else 0)

private def quadRedRowZ {n : ℕ} (q : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (j : Fin n) : ℤ :=
  quadRowZ q j.succ

private def quadRedRowE {n : ℕ} (q : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n => (quadRedRowZ q j : ℝ))

private lemma sum_quadRowZ_mul {n : ℕ} {R : Type*} [Ring R]
    (q : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) (y : Fin (n + 1) → R) :
    ∑ s : Fin (n + 1), (quadRowZ q s : R) * y s = y q.1 + y q.2.1 - y q.2.2.1 - y q.2.2.2 := by
  have hterm : ∀ s : Fin (n + 1), (quadRowZ q s : R) * y s =
      (if s = q.1 then y s else 0) + (if s = q.2.1 then y s else 0) -
        (if s = q.2.2.1 then y s else 0) - (if s = q.2.2.2 then y s else 0) := by
    intro s
    unfold quadRowZ
    simp only [Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
      sub_mul, add_mul, ite_mul, one_mul, zero_mul]
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private lemma norm_quadRedRowE_le_three {n : ℕ}
    (q : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :
    ‖quadRedRowE q‖ ≤ 3 := by
  have hsq : ‖quadRedRowE q‖ ^ 2 ≤ (3 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hdrop : ∑ j : Fin n, (quadRedRowE q j) ^ 2 ≤ ∑ s : Fin (n + 1), (quadRowZ q s : ℝ) ^ 2 := by
      rw [Fin.sum_univ_succ]
      have h0 : (0 : ℝ) ≤ (quadRowZ q 0 : ℝ) ^ 2 := sq_nonneg _
      have htail : ∑ j : Fin n, (quadRedRowE q j) ^ 2 = ∑ j : Fin n, (quadRowZ q j.succ : ℝ) ^ 2 := by
        rfl
      linarith
    have hfull : ∑ s : Fin (n + 1), (quadRowZ q s : ℝ) ^ 2 ≤ 8 := by
      let f : Fin (n + 1) → ℝ := fun s => (if s = q.1 then 1 else 0) + (if s = q.2.1 then 1 else 0)
      let g : Fin (n + 1) → ℝ := fun s => (if s = q.2.2.1 then 1 else 0) + (if s = q.2.2.2 then 1 else 0)
      have hsub : ∀ s, (quadRowZ q s : ℝ) ^ 2 ≤ (f s) ^ 2 + (g s) ^ 2 := by
        intro s
        have hf0 : 0 ≤ f s := by dsimp [f]; split_ifs <;> norm_num
        have hg0 : 0 ≤ g s := by dsimp [g]; split_ifs <;> norm_num
        have heq : (quadRowZ q s : ℝ) = f s - g s := by
          unfold quadRowZ
          dsimp [f, g]
          push_cast
          split_ifs <;> ring
        rw [heq]
        nlinarith
      have hfsq : ∑ s : Fin (n + 1), (f s) ^ 2 ≤ 4 := by
        have hpt : ∀ s, (f s) ^ 2 ≤ 2 * f s := by
          intro s
          have hf0 : 0 ≤ f s := by dsimp [f]; split_ifs <;> norm_num
          have hf2 : f s ≤ 2 := by dsimp [f]; split_ifs <;> norm_num
          nlinarith
        calc ∑ s : Fin (n + 1), (f s) ^ 2
            ≤ ∑ s : Fin (n + 1), 2 * f s := Finset.sum_le_sum fun s _ => hpt s
          _ = 2 * ∑ s : Fin (n + 1), f s := by rw [← Finset.mul_sum]
          _ = 4 := by
              dsimp [f]
              rw [Finset.sum_add_distrib]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              norm_num
      have hgsq : ∑ s : Fin (n + 1), (g s) ^ 2 ≤ 4 := by
        have hpt : ∀ s, (g s) ^ 2 ≤ 2 * g s := by
          intro s
          have hg0 : 0 ≤ g s := by dsimp [g]; split_ifs <;> norm_num
          have hg2 : g s ≤ 2 := by dsimp [g]; split_ifs <;> norm_num
          nlinarith
        calc ∑ s : Fin (n + 1), (g s) ^ 2
            ≤ ∑ s : Fin (n + 1), 2 * g s := Finset.sum_le_sum fun s _ => hpt s
          _ = 2 * ∑ s : Fin (n + 1), g s := by rw [← Finset.mul_sum]
          _ = 4 := by
              dsimp [g]
              rw [Finset.sum_add_distrib]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              norm_num
      calc ∑ s : Fin (n + 1), (quadRowZ q s : ℝ) ^ 2
          ≤ ∑ s : Fin (n + 1), ((f s) ^ 2 + (g s) ^ 2) := Finset.sum_le_sum fun s _ => hsub s
        _ = (∑ s : Fin (n + 1), (f s) ^ 2) + ∑ s : Fin (n + 1), (g s) ^ 2 := Finset.sum_add_distrib
        _ ≤ 4 + 4 := add_le_add hfsq hgsq
        _ = 8 := by norm_num
    linarith
  nlinarith [norm_nonneg (quadRedRowE q)]

private lemma straus_lower_bound {p : ℕ} (hp : p.Prime) {A : Finset (ZMod p)}
    (h2 : 2 ≤ A.card) (hA : HasNoUniqueRepresentation A)
    (hmin : ∀ B : Finset (ZMod p), 2 ≤ B.card → HasNoUniqueRepresentation B → A.card ≤ B.card) :
    (p : ℝ) ≤ (3 : ℝ) ^ A.card := by
  have : Fact p.Prime := ⟨hp⟩
  set n : ℕ := A.card - 1
  have hk : n + 1 = A.card := by omega
  have hn : 1 ≤ n := by omega
  let e : Fin (n + 1) ≃ A := (Fin.castOrderIso hk).toEquiv.trans A.equivFin.symm
  let a : Fin (n + 1) → ZMod p := fun i => (e i).val
  have ha_inj : Function.Injective a := fun i j hij => e.injective (Subtype.ext hij)
  have ha_mem : ∀ i, a i ∈ A := fun i => (e i).property
  have ha_surj : ∀ x ∈ A, ∃ i, a i = x := fun x hx =>
    ⟨e.symm ⟨x, hx⟩, by simp [a]⟩
  let Rel := { q : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) //
    a q.1 + a q.2.1 = a q.2.2.1 + a q.2.2.2 }
  -- Step 1: Any real vector respecting all additive quadruple relations is constant.
  have hconst : ∀ y : Fin (n + 1) → ℝ,
      (∀ q : Rel, y q.1.1 + y q.1.2.1 = y q.1.2.2.1 + y q.1.2.2.2) →
      ∀ s : Fin (n + 1), y s = y 0 := by
    intro y hy
    by_contra hnc
    push Not at hnc
    obtain ⟨s_max, -, hs_max⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
    let I : Finset (Fin (n + 1)) := Finset.univ.filter (fun s => y s = y s_max)
    let B : Finset (ZMod p) := I.image a
    have hs_max_mem : s_max ∈ I := by simp [I]
    have hI_lt : I.card < n + 1 := by
      have hproper : I ⊂ Finset.univ := by
        rw [Finset.ssubset_univ_iff]
        intro hIuniv
        obtain ⟨s₁, hs₁⟩ := hnc
        have h1 : y s₁ = y s_max := by
          have : s₁ ∈ I := hIuniv ▸ Finset.mem_univ s₁
          simpa [I] using this
        have h0 : y 0 = y s_max := by
          have : (0 : Fin (n + 1)) ∈ I := hIuniv ▸ Finset.mem_univ 0
          simpa [I] using this
        exact hs₁ (h1.trans h0.symm)
      simpa using Finset.card_lt_card hproper
    have hB_card : B.card < A.card := by
      rw [Finset.card_image_of_injective I ha_inj, ← hk]
      exact hI_lt
    have hB_norep_aux : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∃ c₁ ∈ B, ∃ c₂ ∈ B,
        c₁ + c₂ = b₁ + b₂ ∧ ¬ ((c₁ = b₁ ∧ c₂ = b₂) ∨ (c₁ = b₂ ∧ c₂ = b₁)) := by
      intro b₁ hb₁ b₂ hb₂
      rcases Finset.mem_image.mp hb₁ with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hb₂ with ⟨j, hj, rfl⟩
      have hyi : y i = y s_max := (Finset.mem_filter.mp hi).2
      have hyj : y j = y s_max := (Finset.mem_filter.mp hj).2
      obtain ⟨c₁, hc₁A, c₂, hc₂A, hsum, hneq⟩ :=
        (hasNoUniqueRepresentation_iff A).mp hA (a i) (ha_mem i) (a j) (ha_mem j)
      obtain ⟨u, rfl⟩ := ha_surj c₁ hc₁A
      obtain ⟨v, rfl⟩ := ha_surj c₂ hc₂A
      have hrel : a i + a j = a u + a v := hsum.symm
      have hyuv : y i + y j = y u + y v := hy ⟨(i, j, u, v), hrel⟩
      have hle_u : y u ≤ y s_max := hs_max u (Finset.mem_univ u)
      have hle_v : y v ≤ y s_max := hs_max v (Finset.mem_univ v)
      have hyu : y u = y s_max := by linarith
      have hyv : y v = y s_max := by linarith
      exact ⟨a u, Finset.mem_image_of_mem a (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hyu⟩),
        a v, Finset.mem_image_of_mem a (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hyv⟩),
        hsum, hneq⟩
    have hB_norep : HasNoUniqueRepresentation B := (hasNoUniqueRepresentation_iff B).mpr hB_norep_aux
    have hB_ge2 : 2 ≤ B.card := by
      have ha_max_mem : a s_max ∈ B := Finset.mem_image_of_mem a hs_max_mem
      obtain ⟨c₁, hc₁, c₂, hc₂, -, hneq⟩ := hB_norep_aux (a s_max) ha_max_mem (a s_max) ha_max_mem
      have hor : c₁ ≠ a s_max ∨ c₂ ≠ a s_max := by
        by_contra hall
        push Not at hall
        exact hneq (Or.inl hall)
      rcases hor with hc1ne | hc2ne
      · have hsub : ({a s_max, c₁} : Finset (ZMod p)) ⊆ B := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hpair : ({a s_max, c₁} : Finset (ZMod p)).card = 2 := Finset.card_pair hc1ne.symm
        exact hpair ▸ Finset.card_le_card hsub
      · have hsub : ({a s_max, c₂} : Finset (ZMod p)) ⊆ B := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hpair : ({a s_max, c₂} : Finset (ZMod p)).card = 2 := Finset.card_pair hc2ne.symm
        exact hpair ▸ Finset.card_le_card hsub
    exact absurd (hmin B hB_ge2 hB_norep) (not_le_of_gt hB_card)
  -- Step 2: The reduced relation rows span `EuclideanSpace ℝ (Fin n)`.
  let S : Set (EuclideanSpace ℝ (Fin n)) := Set.range (fun q : Rel => quadRedRowE q.1)
  have hspan : Submodule.span ℝ S = ⊤ := by
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ S
    by_contra hne
    have horth_ne : Wᗮ ≠ ⊥ := by
      intro hbot
      exact hne ((Submodule.orthogonal_eq_bot_iff).mp hbot)
    obtain ⟨z, hzW, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    let y : Fin (n + 1) → ℝ := Fin.cons 0 (fun j => z j)
    have hy_rel : ∀ q : Rel, y q.1.1 + y q.1.2.1 = y q.1.2.2.1 + y q.1.2.2.2 := by
      intro q
      have hinner : inner ℝ (quadRedRowE q.1) z = 0 :=
        hzW (quadRedRowE q.1) (Submodule.subset_span ⟨q, rfl⟩)
      have hsum : ∑ s : Fin (n + 1), (quadRowZ q.1 s : ℝ) * y s = 0 := by
        rw [Fin.sum_univ_succ]
        have hy0 : y 0 = 0 := rfl
        rw [hy0, mul_zero, zero_add]
        have heq : ∑ j : Fin n, (quadRowZ q.1 j.succ : ℝ) * y j.succ =
            inner ℝ (quadRedRowE q.1) z := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [quadRedRowE, quadRedRowZ, y, Fin.cons_succ, RCLike.inner_apply,
            conj_trivial, mul_comm]
        rw [heq, hinner]
      rw [sum_quadRowZ_mul] at hsum
      linarith
    have hy_const := hconst y hy_rel
    apply hz_ne
    ext j
    have hj := hy_const j.succ
    simpa [y] using hj
  -- Step 3: Extract `n` linearly independent rows forming a basis of `EuclideanSpace ℝ (Fin n)`.
  obtain ⟨T, hTS, hspanT, hliT⟩ := exists_linearIndependent ℝ S
  have hspanT_top : Submodule.span ℝ T = ⊤ := hspanT.trans hspan
  have hT_fin : T.Finite := (Set.finite_range _).subset hTS
  let : Fintype T := hT_fin.fintype
  let bT : Module.Basis T ℝ (EuclideanSpace ℝ (Fin n)) :=
    Module.Basis.mk hliT (by rw [Subtype.range_coe, hspanT_top])
  have hcardT : Fintype.card T = n := by
    have hfr := Module.finrank_eq_card_basis bT
    rw [finrank_euclideanSpace_fin] at hfr
    exact hfr.symm
  let eT : Fin n ≃ T := (Fintype.equivFinOfCardEq hcardT).symm
  let b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := bT.reindex eT.symm
  have hb_eq : ∀ i : Fin n, b i = (eT i : EuclideanSpace ℝ (Fin n)) := by
    intro i
    simp [b, bT, Module.Basis.reindex_apply, Module.Basis.mk_apply]
  have hb_mem : ∀ i : Fin n, b i ∈ S := fun i => hb_eq i ▸ hTS (eT i).property
  choose qs hqs using hb_mem
  -- Step 4: Build the `n × n` integer matrix `B` and show `B.det ≠ 0` and `(p : ℤ) ∣ B.det`.
  let B : Matrix (Fin n) (Fin n) ℤ := fun i j => quadRedRowZ (qs i).1 j
  let B_R : Matrix (Fin n) (Fin n) ℝ := B.map (Int.cast : ℤ → ℝ)
  let eFun := EuclideanSpace.basisFun (Fin n) ℝ
  have htoMat : eFun.toBasis.toMatrix b = B_R.transpose := by
    ext j i
    rw [Module.Basis.toMatrix_apply, Matrix.transpose_apply]
    change eFun.repr (b i) j = B_R i j
    rw [EuclideanSpace.basisFun_repr, ← hqs i]
    rfl
  have hdet_eq : eFun.toBasis.det b = B_R.det := by
    rw [Module.Basis.det_apply, htoMat, Matrix.det_transpose]
  have hBR_det_ne : B_R.det ≠ 0 := by
    have hmul : (eFun.toBasis.toMatrix b) * (b.toMatrix eFun.toBasis) = 1 :=
      eFun.toBasis.toMatrix_mul_toMatrix_flip b
    have hdmul := congr_arg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one, htoMat, Matrix.det_transpose] at hdmul
    exact left_ne_zero_of_mul_eq_one hdmul
  have hB_det_castR : (B.det : ℝ) = B_R.det :=
    RingHom.map_det (Int.castRingHom ℝ) B
  have hB_det_ne : B.det ≠ 0 := by
    intro h0
    apply hBR_det_ne
    rw [← hB_det_castR, h0, Int.cast_zero]
  have hp_dvd : (p : ℤ) ∣ B.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    let B_p : Matrix (Fin n) (Fin n) (ZMod p) := B.map (Int.cast : ℤ → ZMod p)
    have hB_det_castP : (B.det : ZMod p) = B_p.det :=
      RingHom.map_det (Int.castRingHom (ZMod p)) B
    rw [hB_det_castP]
    let x : Fin n → ZMod p := fun j => a j.succ - a 0
    have hx_ne : x ≠ 0 := by
      intro h0
      let j0 : Fin n := ⟨0, by omega⟩
      have hj0 : a j0.succ - a 0 = 0 := congr_fun h0 j0
      have heq : a j0.succ = a 0 := sub_eq_zero.mp hj0
      exact Fin.succ_ne_zero j0 (ha_inj heq)
    have hmulVec : B_p.mulVec x = 0 := by
      ext i
      let xext : Fin (n + 1) → ZMod p := fun s => a s - a 0
      change ∑ j : Fin n, (quadRedRowZ (qs i).1 j : ZMod p) * x j = 0
      have h0 : (quadRowZ (qs i).1 0 : ZMod p) * xext 0 = 0 := by simp [xext]
      have hsum : ∑ j : Fin n, (quadRedRowZ (qs i).1 j : ZMod p) * x j =
          ∑ s : Fin (n + 1), (quadRowZ (qs i).1 s : ZMod p) * xext s := by
        rw [Fin.sum_univ_succ, h0, zero_add]
        rfl
      rw [hsum, sum_quadRowZ_mul]
      dsimp [xext]
      have hqrel := (qs i).2
      calc (a (qs i).1.1 - a 0) + (a (qs i).1.2.1 - a 0) -
              (a (qs i).1.2.2.1 - a 0) - (a (qs i).1.2.2.2 - a 0)
          = (a (qs i).1.1 + a (qs i).1.2.1) - (a (qs i).1.2.2.1 + a (qs i).1.2.2.2) := by ring
        _ = 0 := sub_eq_zero.mpr hqrel
    have hsmul : B_p.det • x = 0 := by
      have h1 : (B_p.adjugate * B_p).mulVec x = 0 := by
        rw [← Matrix.mulVec_mulVec, hmulVec, Matrix.mulVec_zero]
      rwa [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    by_contra hdet_ne
    exact hx_ne ((smul_eq_zero.mp hsmul).resolve_left hdet_ne)
  -- Step 5: Combine `p ≤ |B.det|` with Hadamard's inequality `|B_R.det| ≤ ∏ ‖b i‖ ≤ 3^n`.
  have hp_le_abs : (p : ℝ) ≤ |B_R.det| := by
    have hp_dvd_abs : (p : ℤ) ∣ |B.det| := by
      rcases abs_choice B.det with h | h <;> rw [h]
      · exact hp_dvd
      · exact hp_dvd.neg_right
    have hpZ : (p : ℤ) ≤ |B.det| := Int.le_of_dvd (abs_pos.mpr hB_det_ne) hp_dvd_abs
    rw [← hB_det_castR]
    exact_mod_cast hpZ
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) :=
    ⟨finrank_euclideanSpace_fin⟩
  let o := eFun.toBasis.orientation
  have hhadamard : |B_R.det| ≤ ∏ i : Fin n, ‖b i‖ := by
    rw [← hdet_eq, ← o.volumeForm_robust' eFun b]
    exact o.abs_volumeForm_apply_le b
  have hprod_le : ∏ i : Fin n, ‖b i‖ ≤ (3 : ℝ) ^ n := by
    calc ∏ i : Fin n, ‖b i‖
        ≤ ∏ _i : Fin n, (3 : ℝ) := by
          gcongr with i
          rw [← hqs i]
          exact norm_quadRedRowE_le_three (qs i).1
      _ = (3 : ℝ) ^ n := by simp
  have hpow_le : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ A.card := by
    rw [← hk]
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
  exact hp_le_abs.trans (hhadamard.trans (hprod_le.trans hpow_le))

/-- Previous best-known lower bound $\log p \ll m(p)$ from [St76]. -/
theorem green_27.variants.previous_lower :
  (fun p ↦ Real.log (p : ℝ)) =O[primesAtTop] m := by
  refine IsBigO.of_bound (Real.log 3) ?_
  rw [primesAtTop, Filter.eventually_inf_principal, Filter.eventually_atTop]
  refine ⟨3, fun p hp hprime => ?_⟩
  obtain ⟨A, h2, hA, hcard_eq, hmin⟩ := exists_minimal_set hp
  have hp_le : (p : ℝ) ≤ (3 : ℝ) ^ A.card := straus_lower_bound hprime h2 hA hmin
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hlog_le : Real.log (p : ℝ) ≤ Real.log 3 * m p := by
    calc Real.log (p : ℝ)
        ≤ Real.log ((3 : ℝ) ^ A.card) := Real.log_le_log hp_pos hp_le
      _ = (A.card : ℝ) * Real.log 3 := Real.log_pow 3 A.card
      _ = Real.log 3 * m p := by rw [hcard_eq, mul_comm]
  rw [Real.norm_of_nonneg (Real.log_nonneg hp_ge1), Real.norm_of_nonneg (m_nonneg p)]
  exact hlog_le

/-! ### Part 2: Elementary upper bound (`m(p) ≪ √p`) -/

private lemma exists_small_hasNoUniqueRepresentation {p : ℕ} (hp : 25 ≤ p) :
    ∃ A : Finset (ZMod p),
      2 ≤ A.card ∧ HasNoUniqueRepresentation A ∧ (A.card : ℝ) ≤ 6 * Real.sqrt (p : ℝ) := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨by omega⟩
  set s : ℕ := Nat.sqrt p
  set k : ℕ := s + 1
  have hsqrt5 : 5 ≤ s := by
    rw [Nat.le_sqrt]
    omega
  have hk6 : 6 ≤ k := by omega
  have hp_lt : p < k * k := by
    simpa [k, s, sq] using Nat.lt_succ_sqrt p
  have hsqrt_le : s * s ≤ p := Nat.sqrt_le p
  have h3k_lt : 3 * k < p := by
    have hk_eq : k = s + 1 := rfl
    nlinarith
  let U : Finset (ZMod p) := (Finset.range (3 * k)).image (Nat.cast : ℕ → ZMod p)
  let V : Finset (ZMod p) := (Finset.range (k + 3)).image (fun j : ℕ => ((j * k : ℕ) : ZMod p))
  let A : Finset (ZMod p) := U ∪ V
  have h0A : (0 : ZMod p) ∈ A := by
    refine Finset.mem_union_left V (Finset.mem_image.mpr ⟨0, ?_, by simp⟩)
    exact Finset.mem_range.mpr (by omega)
  have h1A : (1 : ZMod p) ∈ A := by
    refine Finset.mem_union_left V (Finset.mem_image.mpr ⟨1, ?_, by simp⟩)
    exact Finset.mem_range.mpr (by omega)
  have h2 : 2 ≤ A.card := by
    have hsub : ({(0 : ZMod p), 1} : Finset (ZMod p)) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0A
      · exact h1A
    have hpair : ({(0 : ZMod p), 1} : Finset (ZMod p)).card = 2 := Finset.card_pair zero_ne_one
    exact hpair ▸ Finset.card_le_card hsub
  have hnorep : HasNoUniqueRepresentation A := by
    rw [hasNoUniqueRepresentation_iff]
    intro a₁ _ a₂ _
    set n : ZMod p := a₁ + a₂
    set t : ℕ := n.val
    have ht_lt : t < p := ZMod.val_lt n
    have ht_cast : (t : ZMod p) = n := ZMod.natCast_zmod_val n
    let N : ℕ := if 2 * k ≤ t then t else t + p
    have hN_cast : (N : ZMod p) = n := by
      dsimp [N]
      split_ifs
      · exact ht_cast
      · push_cast
        rw [ht_cast, ZMod.natCast_self, add_zero]
    have hN_ge : 2 * k ≤ N := by
      dsimp [N]
      split_ifs with h
      · exact h
      · omega
    have hN_lt : N < (k + 3) * k := by
      dsimp [N]
      split_ifs with h
      · nlinarith
      · nlinarith
    set q : ℕ := N / k
    set r : ℕ := N % k
    have hr_lt : r < k := Nat.mod_lt N (by omega)
    have hq_ge : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr hN_ge
    have hq_lt : q < k + 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hN_lt
    have hqr : r + q * k = N := by
      simpa [q, r, mul_comm] using Nat.mod_add_div N k
    let u : ℕ → ZMod p := fun j => ((r + j * k : ℕ) : ZMod p)
    let v : ℕ → ZMod p := fun j => (((q - j) * k : ℕ) : ZMod p)
    have hu_mem : ∀ j ≤ 2, u j ∈ A := fun j hj =>
      Finset.mem_union_left V (Finset.mem_image.mpr ⟨r + j * k, Finset.mem_range.mpr (by nlinarith), rfl⟩)
    have hv_mem : ∀ j ≤ 2, v j ∈ A := fun j hj =>
      Finset.mem_union_right U (Finset.mem_image.mpr ⟨q - j, Finset.mem_range.mpr (by omega), rfl⟩)
    have huv_sum : ∀ j ≤ 2, u j + v j = n := by
      intro j hj
      dsimp [u, v]
      rw [← Nat.cast_add, ← hN_cast]
      congr 1
      have hsub : j * k + (q - j) * k = q * k := by
        rw [← add_mul, Nat.add_sub_cancel' (by omega : j ≤ q)]
      omega
    have hu_inj : ∀ j₁ ≤ 2, ∀ j₂ ≤ 2, u j₁ = u j₂ → j₁ = j₂ := by
      intro j₁ hj₁ j₂ hj₂ heq
      have hval := congr_arg ZMod.val heq
      have h1 : r + j₁ * k < p := by nlinarith
      have h2' : r + j₂ * k < p := by nlinarith
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2'] at hval
      nlinarith
    have hex_j : ∃ j ≤ 2, u j ≠ a₁ ∧ u j ≠ a₂ := by
      have h01 : u 0 ≠ u 1 := fun h => by have := hu_inj 0 (by omega) 1 (by omega) h; omega
      have h02 : u 0 ≠ u 2 := fun h => by have := hu_inj 0 (by omega) 2 (by omega) h; omega
      have h12 : u 1 ≠ u 2 := fun h => by have := hu_inj 1 (by omega) 2 (by omega) h; omega
      by_cases h0 : u 0 = a₁
      · by_cases h1 : u 1 = a₂
        · exact ⟨2, by omega, fun h => h02 (h0.trans h.symm), fun h => h12 (h1.trans h.symm)⟩
        · exact ⟨1, by omega, fun h => h01 (h0.trans h.symm), h1⟩
      · by_cases h0' : u 0 = a₂
        · by_cases h1 : u 1 = a₁
          · exact ⟨2, by omega, fun h => h12 (h1.trans h.symm), fun h => h02 (h0'.trans h.symm)⟩
          · exact ⟨1, by omega, h1, fun h => h01 (h0'.trans h.symm)⟩
        · exact ⟨0, by omega, h0, h0'⟩
    obtain ⟨j, hj, hja₁, hja₂⟩ := hex_j
    refine ⟨u j, hu_mem j hj, v j, hv_mem j hj, huv_sum j hj, ?_⟩
    rintro (⟨h1, _⟩ | ⟨h2', _⟩)
    · exact hja₁ h1
    · exact hja₂ h2'
  have hcard_le : (A.card : ℝ) ≤ 6 * Real.sqrt (p : ℝ) := by
    have hcard_nat : A.card ≤ 4 * s + 7 := by
      have hU : U.card ≤ 3 * k := (Finset.card_image_le).trans (by simp)
      have hV : V.card ≤ k + 3 := (Finset.card_image_le).trans (by simp)
      have hUV : A.card ≤ U.card + V.card := Finset.card_union_le U V
      omega
    have hsqrt_cast : (s : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact_mod_cast Nat.sqrt_le' p
    have h5_le : (5 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
      exact_mod_cast (by omega : 25 ≤ p)
    have hcard_real : (A.card : ℝ) ≤ 4 * (s : ℝ) + 7 := by exact_mod_cast hcard_nat
    linarith
  exact ⟨A, h2, hnorep, hcard_le⟩

/-- Previous best-known upper bound $m(p) \ll \sqrt{p}$ from [Be23]. -/
theorem green_27.variants.previous_upper :
  m =O[primesAtTop] (fun p ↦ Real.sqrt (p : ℝ)) := by
  refine IsBigO.of_bound 6 ?_
  rw [primesAtTop, Filter.eventually_inf_principal, Filter.eventually_atTop]
  refine ⟨25, fun p hp _ => ?_⟩
  obtain ⟨A, h2, hA, hcard_le⟩ := exists_small_hasNoUniqueRepresentation hp
  rw [Real.norm_of_nonneg (m_nonneg p), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (m_le_card h2 hA).trans hcard_le

end Green27
