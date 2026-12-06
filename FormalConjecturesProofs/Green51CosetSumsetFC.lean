/-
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
public import FormalConjecturesProofs.Green32DilateGapFC

/-!
# Ben Green's Open Problem 51: cosets in sumsets over `𝔽₂^n`

Standalone proofs of `Green51.green_51.lower` and `Green51.green_51.upper` from
`google-deepmind/formal-conjectures` (`FormalConjectures/GreensOpenProblems/51.lean`).
The definitions `maxCosetDim` and `Green51.guaranteedMaxCosetDim` and both theorem signatures
are copied verbatim from upstream (`𝔽₂` is imported from `Green32DilateGapFC`).

*Proof of `green_51.upper`.* Take the Hamming ball `A ⊆ 𝔽₂^n` of radius `r = ⌊n/2⌋ - ⌈√n⌉`.
Every vector in `A + A` has Hamming weight at most `2r ≤ n - 2√n < n - √n`. By induction on `n`,
every affine subspace `S ⊆ 𝔽₂^n` of dimension `d` contains a vector of Hamming weight at least `d`,
so `maxCosetDim (A + A) ≤ 2r < n - √n`. A direct binomial ratio estimate and Wallis-type central
binomial lower bound show `A.dens ≥ exp(-32) / 4` for all sufficiently large `n`.

*Proof of `green_51.lower`.* By strong induction on the ambient dimension `m`, any nonempty
`A ⊆ 𝔽₂^m` of density `δ` with `m ≥ d + (14 / δ²) (d + 1)` has a `d`-dimensional coset in `A + A`.
If `E = 𝔽₂^m \ (A + A)` has size `< 2^(m - d)`, pigeonhole over a coordinate projection yields a
coset disjoint from `E`. Otherwise, Fourier orthogonality forces `∑_{γ ∈ S} ĥ_A(γ)² ≥ δ² / 2` on
the large spectrum `S` of `E`; Rademacher-style Chang's lemma bounds `r = dim(span S) ≤ 6(d+1)/δ²`,
and Parseval on fibers of `span(S)⊥` finds a coset of dimension `m - r < m` where `A` has density
at least `(3/2) δ`, preserving the dimension budget.
-/

@[expose] public section

set_option autoImplicit false

noncomputable def maxCosetDim (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : Set V) : ℕ :=
  sSup { Module.finrank K S.direction | (S : AffineSubspace K V) (_h : (S : Set V) ⊆ A) }

open Filter Real
open scoped Pointwise

namespace Green51

/-- The largest dimension of a coset guaranteed to be contained in $2A$ for $A \subseteq \mathbb{F}_2^n$ with density $\alpha$. -/
noncomputable def guaranteedMaxCosetDim (n : ℕ) (α : ℝ) : ℕ :=
  sInf { maxCosetDim (ZMod 2) (𝔽₂ n) ↑(A + A) | (A : Finset (𝔽₂ n)) (_h : A.dens ≥ α) }

section Common

private lemma f2_add_self {m : ℕ} (x : 𝔽₂ m) : x + x = 0 := by
  funext i
  change x i + x i = 0
  generalize x i = a
  fin_cases a <;> rfl

private lemma f2_add_eq_zero_iff {m : ℕ} (x y : 𝔽₂ m) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc x = x + (x + y) := by rw [h, add_zero]
      _ = (x + x) + y := (add_assoc x x y).symm
      _ = y := by rw [f2_add_self, zero_add]
  · rintro rfl
    exact f2_add_self x

private lemma card_f2 (m : ℕ) : Fintype.card (𝔽₂ m) = 2 ^ m := by
  simp [𝔽₂, 𝔽, ZMod.card]

private lemma dens_f2_eq {m : ℕ} (A : Finset (𝔽₂ m)) :
    ((A.dens : ℚ≥0) : ℝ) = (A.card : ℝ) / (2 : ℝ) ^ m := by
  rw [Finset.dens_eq_card_div_card, card_f2]
  push_cast
  rfl

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

end Common

/-! ### Part 1: Upper bound (`green_51.upper`) -/
section Upper

private def hammingWt {n : ℕ} (x : 𝔽₂ n) : ℕ :=
  (Finset.univ.filter (fun i => x i ≠ 0)).card

private lemma hammingWt_add_le {n : ℕ} (x y : 𝔽₂ n) :
    hammingWt (x + y) ≤ hammingWt x + hammingWt y := by
  unfold hammingWt
  have hsub : Finset.univ.filter (fun i => (x + y) i ≠ 0) ⊆
      Finset.univ.filter (fun i => x i ≠ 0) ∪ Finset.univ.filter (fun i => y i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_contra h
    push Not at h
    apply hi
    change x i + y i = 0
    rw [h.1, h.2, add_zero]
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma hammingWt_succ {n : ℕ} (x : 𝔽₂ (n + 1)) :
    hammingWt x = (if x 0 ≠ 0 then 1 else 0) + hammingWt (Fin.tail x) := by
  simp only [hammingWt, Finset.card_filter]
  exact Fin.sum_univ_succ (fun i => if x i ≠ 0 then 1 else 0)

private def tailLinMap (n : ℕ) : 𝔽₂ (n + 1) →ₗ[ZMod 2] 𝔽₂ n where
  toFun := Fin.tail
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every affine subspace `v + W` of `𝔽₂^n` contains a vector of Hamming weight at least `dim W`. -/
private lemma exists_pivot_hammingWt :
    ∀ {n : ℕ} (W : Submodule (ZMod 2) (𝔽₂ n)) (v : 𝔽₂ n),
      ∃ w ∈ W, Module.finrank (ZMod 2) W ≤ hammingWt (v + w)
  | 0, W, _ => by
    refine ⟨0, W.zero_mem, ?_⟩
    have : Subsingleton W := inferInstance
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  | n + 1, W, v => by
    let f : W →ₗ[ZMod 2] 𝔽₂ n := (tailLinMap n).domRestrict W
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    have hker_le : Module.finrank (ZMod 2) (LinearMap.ker f) ≤ 1 := by
      let ev0 : LinearMap.ker f →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun x => x.1.1 0
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective ev0 := by
        intro a b hab
        apply Subtype.ext
        apply Subtype.ext
        funext i
        refine Fin.cases hab (fun j => ?_) i
        have ha : Fin.tail a.1.1 = 0 := a.2
        have hb : Fin.tail b.1.1 = 0 := b.2
        have ha' := congr_fun ha j
        have hb' := congr_fun hb j
        simpa [Fin.tail] using ha'.trans hb'.symm
      simpa using LinearMap.finrank_le_finrank_of_injective hinj
    obtain ⟨u, hu, hwt_u⟩ := exists_pivot_hammingWt (LinearMap.range f) (Fin.tail v)
    obtain ⟨⟨w, hwW⟩, hfw⟩ := hu
    have htail : Fin.tail (v + w) = Fin.tail v + u := by
      funext j
      change v j.succ + w j.succ = v j.succ + u j
      rw [← hfw]
      rfl
    by_cases hker : LinearMap.ker f = ⊥
    · refine ⟨w, hwW, ?_⟩
      have hker0 : Module.finrank (ZMod 2) (LinearMap.ker f) = 0 := by
        rw [hker, finrank_bot]
      rw [← hrn, hker0, add_zero, hammingWt_succ, htail]
      omega
    · obtain ⟨⟨e, heW⟩, heker, hene⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      have hetail : Fin.tail e = 0 := heker
      have he0 : e 0 ≠ 0 := by
        intro h0
        apply hene
        apply Subtype.ext
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        simpa [Fin.tail] using congr_fun hetail j
      by_cases hvw0 : (v + w) 0 ≠ 0
      · refine ⟨w, hwW, ?_⟩
        rw [hammingWt_succ, ite_eq_left hvw0, htail]
        omega
      · push Not at hvw0
        refine ⟨w + e, W.add_mem hwW heW, ?_⟩
        have h0' : (v + (w + e)) 0 ≠ 0 := by
          change v 0 + (w 0 + e 0) ≠ 0
          rw [← add_assoc]
          change (v + w) 0 + e 0 ≠ 0
          rw [hvw0, zero_add]
          exact he0
        have htail' : Fin.tail (v + (w + e)) = Fin.tail v + u := by
          funext j
          have hej : e j.succ = 0 := congr_fun hetail j
          change v j.succ + (w j.succ + e j.succ) = v j.succ + u j
          rw [hej, add_zero, ← hfw]
          rfl
        rw [hammingWt_succ, ite_eq_left h0', htail']
        omega

private lemma card_hammingWt_eq (n k : ℕ) :
    (Finset.univ.filter (fun x : 𝔽₂ n => hammingWt x = k)).card = n.choose k := by
  have hbij : (Finset.univ.filter (fun x : 𝔽₂ n => hammingWt x = k)).card =
      ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij (fun x _ => Finset.univ.filter (fun i => x i ≠ 0)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hx.2⟩
    · intro x _ y _ hxy
      funext i
      have hi : (x i ≠ 0) ↔ (y i ≠ 0) := by
        have := Finset.ext_iff.mp hxy i
        simpa using this
      by_cases hx : x i = 0
      · have hy : y i = 0 := by
          by_contra h
          exact (hi.mpr h) hx
        rw [hx, hy]
      · rw [zmod2_eq_one_of_ne_zero hx, zmod2_eq_one_of_ne_zero (hi.mp hx)]
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i => if i ∈ s then 1 else 0, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold hammingWt
        have heq : Finset.univ.filter (fun i : Fin n => (if i ∈ s then (1 : ZMod 2) else 0) ≠ 0) = s := by
          ext i
          simp
        rw [heq, hs.2]
      · ext i
        simp
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

private lemma exp_neg_two_mul_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by
    linarith [Real.add_one_le_exp (2 * u)]
  have h2 : 1 ≤ (1 - u) * (1 + 2 * u) := by nlinarith
  have h3 : 1 ≤ (1 - u) * Real.exp (2 * u) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hpos : 0 < Real.exp (-2 * u) := Real.exp_pos _
  have h4 := mul_le_mul_of_nonneg_right h3 hpos.le
  rw [one_mul, mul_assoc, ← Real.exp_add] at h4
  simpa using h4

private lemma choose_sub_ratio (n m : ℕ) (hm : m ≤ n) :
    ∀ j ≤ m, (n.choose (m - j) : ℝ) =
      (n.choose m : ℝ) * ∏ k ∈ Finset.range j, ((m - k : ℝ) / (n - m + 1 + k : ℝ))
  | 0, _ => by simp
  | j + 1, hj => by
    have hj' : j ≤ m := Nat.le_of_succ_le hj
    have ih := choose_sub_ratio n m hm j hj'
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih]
    have habs : (m - (j + 1) + 1) * n.choose (m - (j + 1) + 1) =
        (n - (m - (j + 1))) * n.choose (m - (j + 1)) := by
      have h2 := Nat.choose_succ_right_eq n (m - (j + 1))
      linarith
    have h1 : m - (j + 1) + 1 = m - j := by omega
    have h2 : n - (m - (j + 1)) = n - m + 1 + j := by omega
    rw [h1, h2] at habs
    have habsR : ((m - j : ℕ) : ℝ) * (n.choose (m - j) : ℝ) =
        ((n - m + 1 + j : ℕ) : ℝ) * (n.choose (m - (j + 1)) : ℝ) := by
      exact_mod_cast habs
    have hm_cast : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub hj']
    have hn_cast : ((n - m + 1 + j : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) + 1 + (j : ℝ) := by
      push_cast [Nat.cast_sub hm]
      ring
    rw [hm_cast, hn_cast] at habsR
    have hden : (n : ℝ) - (m : ℝ) + 1 + (j : ℝ) ≠ 0 := by
      have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hm
      positivity
    field_simp [hden]
    linarith

private lemma two_mul_choose_odd (k : ℕ) :
    2 * (2 * k + 1).choose k = (2 * k + 2).choose (k + 1) := by
  have hsym : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
    have h := Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub] at h
    exact h.symm
  rw [Nat.choose_succ_succ (2 * k + 1) k, hsym, two_mul]

private lemma wallis_central_even :
    ∀ k : ℕ, 16 ^ k ≤ (4 * k + 1) * ((2 * k).choose k) ^ 2
  | 0 => by simp
  | k + 1 => by
    have ih := wallis_central_even k
    have hstep : (k + 1) * (2 * k + 2).choose (k + 1) =
        2 * (2 * k + 1) * (2 * k).choose k := by
      have h1 : (2 * k + 1) * (2 * k).choose k = (2 * k + 1).choose (k + 1) * (k + 1) :=
        Nat.add_one_mul_choose_eq (2 * k) k
      have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        have h := Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega)
        have hsub : 2 * k + 1 - k = k + 1 := by omega
        rwa [hsub] at h
      have h2 : 2 * (2 * k + 1).choose (k + 1) = (2 * k + 2).choose (k + 1) := by
        rw [hsym, two_mul_choose_odd k]
      nlinarith
    have hmul : (k + 1) ^ 2 * 16 ^ (k + 1) ≤
        (k + 1) ^ 2 * ((4 * (k + 1) + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2) := by
      have hsq : (k + 1) ^ 2 * ((2 * k + 2).choose (k + 1)) ^ 2 =
          4 * (2 * k + 1) ^ 2 * ((2 * k).choose k) ^ 2 := by
        have := congr_arg (· ^ 2) hstep
        linarith [this]
      have hpoly : 4 * (k + 1) ^ 2 * (4 * k + 1) ≤ (2 * k + 1) ^ 2 * (4 * k + 5) := by
        nlinarith
      have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2k2]
      calc (k + 1) ^ 2 * 16 ^ (k + 1)
          = 16 * (k + 1) ^ 2 * 16 ^ k := by rw [pow_succ]; ring
        _ ≤ 16 * (k + 1) ^ 2 * ((4 * k + 1) * ((2 * k).choose k) ^ 2) :=
            Nat.mul_le_mul_left _ ih
        _ = 4 * (4 * (k + 1) ^ 2 * (4 * k + 1)) * ((2 * k).choose k) ^ 2 := by ring
        _ ≤ 4 * ((2 * k + 1) ^ 2 * (4 * k + 5)) * ((2 * k).choose k) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hpoly)
        _ = (4 * k + 5) * (4 * (2 * k + 1) ^ 2 * ((2 * k).choose k) ^ 2) := by ring
        _ = (4 * k + 5) * ((k + 1) ^ 2 * ((2 * k + 2).choose (k + 1)) ^ 2) := by rw [← hsq]
        _ = (k + 1) ^ 2 * ((4 * (k + 1) + 1) * ((2 * k + 2).choose (k + 1)) ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma central_choose_lower (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ) ^ n / (4 * Real.sqrt n) ≤ (n.choose (n / 2) : ℝ) := by
  have hnat : 4 ^ n ≤ (16 * n) * (n.choose (n / 2)) ^ 2 := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk : 1 ≤ k := by omega
      have h1 : (2 * k) / 2 = k := by omega
      rw [h1]
      have hw := wallis_central_even k
      have hpow : 4 ^ (2 * k) = 16 ^ k := by
        rw [pow_mul]
        norm_num
      rw [hpow]
      have hle : 4 * k + 1 ≤ 16 * (2 * k) := by omega
      exact hw.trans (Nat.mul_le_mul_right _ hle)
    · have h1 : (2 * k + 1) / 2 = k := by omega
      rw [h1]
      have hw := wallis_central_even (k + 1)
      have hodd := two_mul_choose_odd k
      have h4 : 4 * 4 ^ (2 * k + 1) = 16 ^ (k + 1) := by
        rw [pow_succ, pow_mul, pow_succ]
        norm_num
        ring
      have hsq : ((2 * (k + 1)).choose (k + 1)) ^ 2 = 4 * ((2 * k + 1).choose k) ^ 2 := by
        have : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [this, ← hodd]
        ring
      rw [hsq] at hw
      have hcancel : 4 ^ (2 * k + 1) ≤ (4 * (k + 1) + 1) * ((2 * k + 1).choose k) ^ 2 := by
        have : 4 * 4 ^ (2 * k + 1) ≤ 4 * ((4 * (k + 1) + 1) * ((2 * k + 1).choose k) ^ 2) := by
          rw [h4]
          calc 16 ^ (k + 1) ≤ (4 * (k + 1) + 1) * (4 * ((2 * k + 1).choose k) ^ 2) := hw
            _ = 4 * ((4 * (k + 1) + 1) * ((2 * k + 1).choose k) ^ 2) := by ring
        exact Nat.le_of_mul_le_mul_left this (by norm_num)
      have hle : 4 * (k + 1) + 1 ≤ 16 * (2 * k + 1) := by omega
      exact hcancel.trans (Nat.mul_le_mul_right _ hle)
  have hreal : ((2 : ℝ) ^ n) ^ 2 ≤ ((4 * Real.sqrt n) * (n.choose (n / 2) : ℝ)) ^ 2 := by
    have hnatR : ((4 : ℝ) ^ n) ≤ (16 * (n : ℝ)) * (n.choose (n / 2) : ℝ) ^ 2 := by
      exact_mod_cast hnat
    have h4eq : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h4eq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    linarith
  have hsqrt : (2 : ℝ) ^ n ≤ 4 * Real.sqrt n * (n.choose (n / 2) : ℝ) := by
    by_contra h
    push Not at h
    have hlt : (4 * Real.sqrt n * (n.choose (n / 2) : ℝ)) ^ 2 < ((2 : ℝ) ^ n) ^ 2 :=
      pow_lt_pow_left₀ h (by positivity) (by norm_num)
    linarith
  have hden : 0 < 4 * Real.sqrt n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  exact (div_le_iff₀ hden).mpr (by linarith)

/-- Upper bound for Green's Open Problem 51: a Hamming ball shows `A + A` need not contain a
coset of dimension `n - √n`. -/
theorem green_51.upper :
    ∃ α > 0, α ≤ 1 ∧ ∀ᶠ (n : ℕ) in atTop, (guaranteedMaxCosetDim n α : ℝ) < (n : ℝ) - sqrt n := by
  refine ⟨Real.exp (-32) / 4, by positivity, ?_, ?_⟩
  · have hle : Real.exp (-32) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  · rw [eventually_atTop]
    refine ⟨400, fun n hn => ?_⟩
    set α : ℝ := Real.exp (-32) / 4
    set m : ℕ := n / 2
    set t : ℕ := Nat.ceil (Real.sqrt (n : ℝ))
    set r : ℕ := m - t
    have hnR : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq_ge : (20 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have : (20 : ℝ) = Real.sqrt 400 := by
        rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
      exact Real.sqrt_le_sqrt hnR
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := by linarith
    have ht_ge : Real.sqrt (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
    have ht_lt : (t : ℝ) < Real.sqrt (n : ℝ) + 1 := Nat.ceil_lt_add_one hsq_pos.le
    have hsq_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
    have h2t_le_m : 2 * t ≤ m := by
      have h1 : (2 * t : ℝ) < (m : ℝ) := by
        have hm_ge : ((n : ℝ) - 1) / 2 ≤ (m : ℝ) := by
          have : 2 * m + 1 ≥ n := by omega
          have hR : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast this
          linarith
        nlinarith
      exact_mod_cast h1.le
    have ht_le_m : t ≤ m := by omega
    have hm_le_n : m ≤ n := by omega
    let A : Finset (𝔽₂ n) := Finset.univ.filter (fun x => hammingWt x ≤ r)
    -- Step 1: density lower bound A.dens ≥ α
    have hA_card : α * (2 : ℝ) ^ n ≤ (A.card : ℝ) := by
      have hdisj : Set.PairwiseDisjoint (Finset.Ico t (2 * t) : Set ℕ)
          (fun j => Finset.univ.filter (fun x : 𝔽₂ n => hammingWt x = m - j)) := by
        intro j1 hj1 j2 hj2 hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        simp only [Finset.mem_coe, Finset.mem_Ico] at hj1 hj2
        omega
      have hsub : (Finset.Ico t (2 * t)).biUnion
          (fun j => Finset.univ.filter (fun x : 𝔽₂ n => hammingWt x = m - j)) ⊆ A := by
        intro x hx
        simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ,
          true_and] at hx
        rcases hx with ⟨j, ⟨hj1, _⟩, hwt⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hsum_le : ∑ j ∈ Finset.Ico t (2 * t), (n.choose (m - j) : ℝ) ≤ (A.card : ℝ) := by
        have hnat : ∑ j ∈ Finset.Ico t (2 * t), n.choose (m - j) ≤ A.card := by
          calc ∑ j ∈ Finset.Ico t (2 * t), n.choose (m - j)
              = ∑ j ∈ Finset.Ico t (2 * t),
                  (Finset.univ.filter (fun x : 𝔽₂ n => hammingWt x = m - j)).card := by
                refine Finset.sum_congr rfl fun j _ => (card_hammingWt_eq n (m - j)).symm
            _ = ((Finset.Ico t (2 * t)).biUnion
                  (fun j => Finset.univ.filter (fun x : 𝔽₂ n => hammingWt x = m - j))).card :=
                (Finset.card_biUnion hdisj).symm
            _ ≤ A.card := Finset.card_le_card hsub
        exact_mod_cast hnat
      -- Each term in the sum is at least (n.choose m) * exp(-32)
      have hterm : ∀ j ∈ Finset.Ico t (2 * t),
          (n.choose m : ℝ) * Real.exp (-32) ≤ (n.choose (m - j) : ℝ) := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hjm : j ≤ m := by omega
        rw [choose_sub_ratio n m hm_le_n j hjm]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have hfac : ∀ k ∈ Finset.range j,
            Real.exp (-8 * ((k : ℝ) + 1) / (n : ℝ)) ≤
              ((m : ℝ) - (k : ℝ)) / ((n : ℝ) - (m : ℝ) + 1 + (k : ℝ)) := by
          intro k hk
          rw [Finset.mem_range] at hk
          set u : ℝ := ((n : ℝ) - 2 * (m : ℝ) + 1 + 2 * (k : ℝ)) /
              ((n : ℝ) - (m : ℝ) + 1 + (k : ℝ))
          have hden_ge : (n : ℝ) / 2 ≤ (n : ℝ) - (m : ℝ) + 1 + (k : ℝ) := by
            have : 2 * m ≤ n := by omega
            have hR : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
            linarith [Nat.cast_nonneg (α := ℝ) k]
          have hden_pos : 0 < (n : ℝ) - (m : ℝ) + 1 + (k : ℝ) := by linarith
          have hrew : ((m : ℝ) - (k : ℝ)) / ((n : ℝ) - (m : ℝ) + 1 + (k : ℝ)) = 1 - u := by
            simp only [u]
            field_simp [hden_pos.ne']
            ring
          rw [hrew]
          have hnum_le : (n : ℝ) - 2 * (m : ℝ) + 1 + 2 * (k : ℝ) ≤ 2 * ((k : ℝ) + 1) := by
            have : n ≤ 2 * m + 1 := by omega
            have hR : (n : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast this
            linarith
          have hnum_nn : 0 ≤ (n : ℝ) - 2 * (m : ℝ) + 1 + 2 * (k : ℝ) := by
            have : 2 * m ≤ n := by omega
            have hR : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
            linarith [Nat.cast_nonneg (α := ℝ) k]
          have hu_nn : 0 ≤ u := div_nonneg hnum_nn hden_pos.le
          have hu_le : u ≤ 4 * ((k : ℝ) + 1) / (n : ℝ) := by
            calc u ≤ (2 * ((k : ℝ) + 1)) / ((n : ℝ) / 2) :=
                  div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
              _ = 4 * ((k : ℝ) + 1) / (n : ℝ) := by ring
          have hu_half : u ≤ 1 / 2 := by
            have hk_lt : (k : ℝ) + 1 ≤ 2 * (t : ℝ) := by
              have : k + 1 ≤ 2 * t := by omega
              exact_mod_cast this
            have hbound : 4 * ((k : ℝ) + 1) ≤ (n : ℝ) / 2 := by nlinarith
            calc u ≤ 4 * ((k : ℝ) + 1) / (n : ℝ) := hu_le
              _ ≤ ((n : ℝ) / 2) / (n : ℝ) := div_le_div_of_nonneg_right hbound (by linarith)
              _ = 1 / 2 := by field_simp
          have hexp_mono : Real.exp (-8 * ((k : ℝ) + 1) / (n : ℝ)) ≤ Real.exp (-2 * u) := by
            apply Real.exp_le_exp.mpr
            have hmul2 : -8 * ((k : ℝ) + 1) / (n : ℝ) = -2 * (4 * ((k : ℝ) + 1) / (n : ℝ)) := by ring
            linarith
          exact hexp_mono.trans (exp_neg_two_mul_le hu_nn hu_half)
        have hprod : ∏ k ∈ Finset.range j, Real.exp (-8 * ((k : ℝ) + 1) / (n : ℝ)) ≤
            ∏ k ∈ Finset.range j, ((m : ℝ) - (k : ℝ)) / ((n : ℝ) - (m : ℝ) + 1 + (k : ℝ)) := by
          gcongr with k hk
          exact hfac k hk
        refine le_trans ?_ hprod
        rw [← Real.exp_sum]
        apply Real.exp_le_exp.mpr
        have hsum_k : ∑ k ∈ Finset.range j, ((k : ℝ) + 1) ≤ 4 * (n : ℝ) := by
          have hnat_sum : ∀ l : ℕ, 2 * ∑ k ∈ Finset.range l, (k + 1) = l * (l + 1) := by
            intro l
            induction l with
            | zero => simp
            | succ l ih =>
              rw [Finset.sum_range_succ, mul_add, ih]
              ring
          have hsumR : 2 * ∑ k ∈ Finset.range j, ((k : ℝ) + 1) = (j : ℝ) * ((j : ℝ) + 1) := by
            exact_mod_cast hnat_sum j
          have hj_le : (j : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hj.2.le
          nlinarith
        have hsum_eq : ∑ k ∈ Finset.range j, (-8 * ((k : ℝ) + 1) / (n : ℝ)) =
            (-8 / (n : ℝ)) * ∑ k ∈ Finset.range j, ((k : ℝ) + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hsum_eq]
        have hdiv : (-8 / (n : ℝ)) * (4 * (n : ℝ)) = -32 := by field_simp; ring
        have hnonpos : -8 / (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
        have hmul_le : (-8 / (n : ℝ)) * (4 * (n : ℝ)) ≤
            (-8 / (n : ℝ)) * ∑ k ∈ Finset.range j, ((k : ℝ) + 1) :=
          mul_le_mul_of_nonpos_left hsum_k hnonpos
        linarith
      have hcard_Ico : (Finset.Ico t (2 * t)).card = t := by
        rw [Nat.card_Ico]; omega
      have hch := central_choose_lower n (by omega)
      calc α * (2 : ℝ) ^ n
          = Real.sqrt (n : ℝ) * (((2 : ℝ) ^ n / (4 * Real.sqrt (n : ℝ))) * Real.exp (-32)) := by
            simp only [α]
            field_simp [hsq_pos.ne']
        _ ≤ (t : ℝ) * ((n.choose m : ℝ) * Real.exp (-32)) := by
            apply mul_le_mul ht_ge
              (mul_le_mul_of_nonneg_right hch (Real.exp_pos _).le)
              (by positivity) (by positivity)
        _ = ∑ _j ∈ Finset.Ico t (2 * t), ((n.choose m : ℝ) * Real.exp (-32)) := by
            rw [Finset.sum_const, hcard_Ico, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.Ico t (2 * t), (n.choose (m - j) : ℝ) :=
            Finset.sum_le_sum hterm
        _ ≤ (A.card : ℝ) := hsum_le
    have hA_dens : (A.dens : ℝ) ≥ α := by
      rw [dens_f2_eq]
      exact (le_div_iff₀ (by positivity)).mpr hA_card
    -- Step 2: maxCosetDim (A + A) ≤ 2 * r
    have hmax_le : maxCosetDim (ZMod 2) (𝔽₂ n) ↑(A + A) ≤ 2 * r := by
      unfold maxCosetDim
      apply csSup_le
      · exact ⟨0, ⊥, by simp, by simp⟩
      · rintro d ⟨S, hS, rfl⟩
        rcases eq_bot_or_bot_lt S with rfl | hne
        · rw [AffineSubspace.direction_bot, finrank_bot]
          exact Nat.zero_le _
        · have hne' : (S : Set (𝔽₂ n)).Nonempty := by
            rw [Set.nonempty_iff_ne_empty]
            intro hemp
            exact ne_of_gt hne ((AffineSubspace.coe_eq_bot_iff S).mp hemp)
          obtain ⟨v, hv⟩ := hne'
          obtain ⟨w, hw, hdim_le⟩ := exists_pivot_hammingWt S.direction v
          have hmem : v + w ∈ (S : Set (𝔽₂ n)) := by
            have := AffineSubspace.vadd_mem_of_mem_direction hw hv
            change w + v ∈ S at this
            rwa [add_comm] at this
          have hsum : v + w ∈ A + A := hS hmem
          rw [Finset.mem_add] at hsum
          rcases hsum with ⟨x, hx, y, hy, hxy⟩
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          have hwt : hammingWt (v + w) ≤ 2 * r := by
            rw [← hxy]
            exact (hammingWt_add_le x y).trans (by omega)
          exact hdim_le.trans hwt
    -- Step 3: guaranteedMaxCosetDim n α ≤ 2 * r < n - √n
    have hguar_le : guaranteedMaxCosetDim n α ≤ 2 * r := by
      have h1 : guaranteedMaxCosetDim n α ≤ maxCosetDim (ZMod 2) (𝔽₂ n) ↑(A + A) :=
        Nat.sInf_le ⟨A, hA_dens, rfl⟩
      exact h1.trans hmax_le
    have h2r_lt : ((2 * r : ℕ) : ℝ) < (n : ℝ) - Real.sqrt (n : ℝ) := by
      have hR : ((2 * r : ℕ) : ℝ) + 2 * (t : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show 2 * r + 2 * t ≤ n by omega)
      linarith
    exact lt_of_le_of_lt (Nat.cast_le.mpr hguar_le) h2r_lt

end Upper

/-! ### Part 2: Lower bound (`green_51.lower`) -/
section Lower

private def dot {m : ℕ} (x y : 𝔽₂ m) : ZMod 2 :=
  ∑ i : Fin m, x i * y i

private lemma dot_comm {m : ℕ} (x y : 𝔽₂ m) : dot x y = dot y x := by
  unfold dot
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma dot_add_left {m : ℕ} (x y z : 𝔽₂ m) : dot (x + y) z = dot x z + dot y z := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => add_mul _ _ _

private lemma dot_add_right {m : ℕ} (x y z : 𝔽₂ m) : dot x (y + z) = dot x y + dot x z := by
  rw [dot_comm, dot_add_left, dot_comm y, dot_comm z]

private lemma dot_smul_left {m : ℕ} (a : ZMod 2) (x y : 𝔽₂ m) :
    dot (a • x) y = a * dot x y := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]

private lemma dot_zero_left {m : ℕ} (y : 𝔽₂ m) : dot 0 y = 0 := by
  simp [dot]

private lemma dot_zero_right {m : ℕ} (x : 𝔽₂ m) : dot x 0 = 0 := by
  simp [dot]

private lemma dot_pi_single_right {m : ℕ} (x : 𝔽₂ m) (i : Fin m) :
    dot x (Pi.single i (1 : ZMod 2)) = x i := by
  unfold dot
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma eq_zero_of_dot_eq_zero {m : ℕ} {x : 𝔽₂ m} (h : ∀ y, dot x y = 0) : x = 0 := by
  funext i
  have := h (Pi.single i 1)
  rwa [dot_pi_single_right] at this

private def chi {m : ℕ} (γ x : 𝔽₂ m) : ℝ :=
  if dot γ x = 0 then 1 else -1

private lemma chi_comm {m : ℕ} (γ x : 𝔽₂ m) : chi γ x = chi x γ := by
  simp only [chi, dot_comm]

private lemma chi_zero_left {m : ℕ} (x : 𝔽₂ m) : chi 0 x = 1 := by
  simp [chi, dot_zero_left]

private lemma chi_add_right {m : ℕ} (γ x y : 𝔽₂ m) : chi γ (x + y) = chi γ x * chi γ y := by
  simp only [chi, dot_add_right]
  by_cases ha : dot γ x = 0 <;> by_cases hb : dot γ y = 0
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
  · have ha1 : dot γ x = 1 := zmod2_eq_one_of_ne_zero ha
    have hb1 : dot γ y = 1 := zmod2_eq_one_of_ne_zero hb
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [ha1, hb1, h11]

private lemma chi_add_left {m : ℕ} (γ₁ γ₂ x : 𝔽₂ m) : chi (γ₁ + γ₂) x = chi γ₁ x * chi γ₂ x := by
  rw [chi_comm, chi_add_right, chi_comm, chi_comm x γ₂]

private lemma abs_chi {m : ℕ} (γ x : 𝔽₂ m) : |chi γ x| = 1 := by
  unfold chi
  split_ifs <;> norm_num

private lemma sum_chi {m : ℕ} (γ : 𝔽₂ m) :
    ∑ x : 𝔽₂ m, chi γ x = if γ = 0 then (2 : ℝ) ^ m else 0 := by
  split_ifs with hγ
  · subst hγ
    simp [chi_zero_left]
  · have hex : ∃ i : Fin m, γ i ≠ 0 := by
      by_contra h
      push Not at h
      exact hγ (funext h)
    obtain ⟨i, hi⟩ := hex
    let e : 𝔽₂ m := Pi.single i 1
    have hche : chi γ e = -1 := by
      simp only [chi, e, dot_pi_single_right, ite_eq_right hi]
    have hshift : ∑ x : 𝔽₂ m, chi γ x = ∑ x : 𝔽₂ m, chi γ (x + e) :=
      (Equiv.sum_comp (Equiv.addRight e) (fun x => chi γ x)).symm
    have hneg : ∑ x : 𝔽₂ m, chi γ (x + e) = -(∑ x : 𝔽₂ m, chi γ x) := by
      simp_rw [chi_add_right, hche, mul_neg_one, Finset.sum_neg_distrib]
    linarith

private noncomputable def fHat {m : ℕ} (A : Finset (𝔽₂ m)) (γ : 𝔽₂ m) : ℝ :=
  (∑ x ∈ A, chi γ x) / (2 : ℝ) ^ m

private lemma fHat_zero {m : ℕ} (A : Finset (𝔽₂ m)) :
    fHat A 0 = (A.card : ℝ) / (2 : ℝ) ^ m := by
  simp [fHat, chi_zero_left]

private lemma abs_fHat_le {m : ℕ} (A : Finset (𝔽₂ m)) (γ : 𝔽₂ m) :
    |fHat A γ| ≤ fHat A 0 := by
  rw [fHat, fHat_zero, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc |∑ x ∈ A, chi γ x| ≤ ∑ x ∈ A, |chi γ x| := Finset.abs_sum_le_sum_abs _ _
    _ = (A.card : ℝ) := by simp [abs_chi]

private lemma parseval_fHat {m : ℕ} (A : Finset (𝔽₂ m)) :
    ∑ γ : 𝔽₂ m, (fHat A γ) ^ 2 = (A.card : ℝ) / (2 : ℝ) ^ m := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hsq : ∑ γ : 𝔽₂ m, (fHat A γ) ^ 2 =
      (∑ γ : 𝔽₂ m, (∑ x ∈ A, chi γ x) * (∑ y ∈ A, chi γ y)) / ((2 : ℝ) ^ m) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [fHat, sq, div_mul_div_comm]
  rw [hsq]
  have hswap : ∑ γ : 𝔽₂ m, (∑ x ∈ A, chi γ x) * (∑ y ∈ A, chi γ y) =
      ∑ x ∈ A, ∑ y ∈ A, ∑ γ : 𝔽₂ m, chi (x + y) γ := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [chi_add_left, chi_comm x γ, chi_comm y γ]
  rw [hswap]
  have hinner : ∀ x ∈ A, ∑ y ∈ A, ∑ γ : 𝔽₂ m, chi (x + y) γ = (2 : ℝ) ^ m := by
    intro x hx
    simp_rw [sum_chi, f2_add_eq_zero_iff]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      exact ite_eq_right (Ne.symm hyx)
    · intro h
      exact absurd hx h
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  field_simp [h2pos.ne']

private lemma conv_zero_fHat {m : ℕ} (A : Finset (𝔽₂ m)) :
    ∑ γ : 𝔽₂ m, (fHat A γ) ^ 2 * fHat (Finset.univ \ (A + A)) γ = 0 := by
  set E : Finset (𝔽₂ m) := Finset.univ \ (A + A)
  have hexp : ∑ γ : 𝔽₂ m, (fHat A γ) ^ 2 * fHat E γ =
      (∑ γ : 𝔽₂ m, (∑ a ∈ A, chi γ a) * (∑ b ∈ A, chi γ b) * (∑ e ∈ E, chi γ e)) /
        ((2 : ℝ) ^ m) ^ 3 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [fHat]
    ring
  rw [hexp]
  have hprod3 : ∀ γ : 𝔽₂ m,
      (∑ a ∈ A, chi γ a) * (∑ b ∈ A, chi γ b) * (∑ e ∈ E, chi γ e) =
        ∑ a ∈ A, ∑ b ∈ A, ∑ e ∈ E, chi (a + b + e) γ := by
    intro γ
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [chi_add_left, chi_add_left, chi_comm a γ, chi_comm b γ, chi_comm e γ]
  have hnum : ∑ γ : 𝔽₂ m, (∑ a ∈ A, chi γ a) * (∑ b ∈ A, chi γ b) * (∑ e ∈ E, chi γ e) = 0 := by
    simp_rw [hprod3]
    rw [Finset.sum_comm]
    have h1 : ∀ a ∈ A, ∑ γ : 𝔽₂ m, ∑ b ∈ A, ∑ e ∈ E, chi (a + b + e) γ =
        ∑ b ∈ A, ∑ e ∈ E, ∑ γ : 𝔽₂ m, chi (a + b + e) γ := by
      intro a _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h1]
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb =>
      Finset.sum_eq_zero fun e he => ?_
    rw [sum_chi, ite_eq_right]
    intro h0
    have heq : a + b = e := (f2_add_eq_zero_iff (a + b) e).mp h0
    have hmem : e ∈ A + A := by
      rw [← heq]
      exact Finset.add_mem_add ha hb
    exact (Finset.mem_sdiff.mp he).2 hmem
  rw [hnum, zero_div]

/-- Elementary sub-Gaussian bound `cosh t ≤ exp (t² / 2)` for `t ≥ 0`. -/
private lemma cosh_le_exp_half_sq {t : ℝ} (ht : 0 ≤ t) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  let eNeg : ℝ → ℝ := Real.exp ∘ Neg.neg
  have heNeg : ∀ x : ℝ, HasDerivAt eNeg (-Real.exp (-x)) x := by
    intro x
    have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    convert h using 1
    ring
  let s1 : ℝ → ℝ := Real.exp + eNeg
  let s2 : ℝ → ℝ := Real.exp - eNeg
  have hs1 : ∀ x : ℝ, HasDerivAt s1 (Real.exp x - Real.exp (-x)) x := by
    intro x
    have h := (Real.hasDerivAt_exp x).add (heNeg x)
    convert h using 1
  have hs2 : ∀ x : ℝ, HasDerivAt s2 (Real.exp x + Real.exp (-x)) x := by
    intro x
    have h := (Real.hasDerivAt_exp x).sub (heNeg x)
    convert h using 1
    ring
  let q : ℝ → ℝ := id * s1 - s2
  have hq_val : ∀ x : ℝ, q x = x * (Real.exp x + Real.exp (-x)) - (Real.exp x - Real.exp (-x)) := by
    intro x
    simp only [q, s1, s2, eNeg, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Function.comp_apply, id_eq]
  have hq_deriv : ∀ x : ℝ, HasDerivAt q (x * (Real.exp x - Real.exp (-x))) x := by
    intro x
    have h3 := ((hasDerivAt_id x).mul (hs1 x)).sub (hs2 x)
    convert h3 using 1
    simp only [s1, eNeg, Pi.add_apply, Function.comp_apply, id_eq]
    ring
  have hq_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ q x := by
    have hmono : MonotoneOn q (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun x _ => (hq_deriv x).continuousAt.continuousWithinAt
      · exact fun x _ => (hq_deriv x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici, Set.mem_Ioi] at hx
        rw [(hq_deriv x).deriv]
        have hexp : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
        exact mul_nonneg hx.le (by linarith)
    intro x hx
    have h0 : q 0 = 0 := by rw [hq_val]; simp
    rw [← h0]
    exact hmono Set.self_mem_Ici hx hx
  let p : ℝ → ℝ := -(fun y : ℝ => y ^ 2 / 2)
  let h : ℝ → ℝ := (Real.exp ∘ p) * s1
  have hh_val : ∀ x : ℝ, h x = Real.exp (-(x ^ 2 / 2)) * (Real.exp x + Real.exp (-x)) := by
    intro x
    simp only [h, p, s1, eNeg, Pi.mul_apply, Pi.add_apply, Pi.neg_apply, Function.comp_apply]
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (-Real.exp (-(x ^ 2 / 2)) * q x) x := by
    intro x
    have hpoly : HasDerivAt p (-x) x := by
      have h1 := ((hasDerivAt_pow 2 x).div_const 2).neg
      convert h1 using 1
      ring
    have he1 := (Real.hasDerivAt_exp (p x)).comp x hpoly
    have hprod := he1.mul (hs1 x)
    convert hprod using 1
    rw [hq_val]
    simp only [p, s1, eNeg, Pi.add_apply, Pi.neg_apply, Function.comp_apply]
    ring
  have hanti : AntitoneOn h (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun x _ => (hh_deriv x).continuousAt.continuousWithinAt
    · exact fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      rw [(hh_deriv x).deriv]
      have h1 : 0 ≤ Real.exp (-(x ^ 2 / 2)) := (Real.exp_pos _).le
      have h2 : 0 ≤ q x := hq_nonneg x hx.le
      nlinarith
  have hle : h t ≤ h 0 := hanti Set.self_mem_Ici ht ht
  rw [hh_val, hh_val] at hle
  have h0 : Real.exp (-(0 ^ 2 / 2 : ℝ)) * (Real.exp 0 + Real.exp (-0)) = 2 := by norm_num
  rw [h0] at hle
  have hpos : 0 < Real.exp (t ^ 2 / 2) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hle hpos.le
  rw [← mul_assoc, ← Real.exp_add] at hmul
  have hsum0 : t ^ 2 / 2 + -(t ^ 2 / 2) = 0 := by ring
  rw [hsum0, Real.exp_zero, one_mul] at hmul
  linarith

private def evalMap {m r : ℕ} (v : Fin r → 𝔽₂ m) : 𝔽₂ m →ₗ[ZMod 2] 𝔽₂ r where
  toFun x j := dot (v j) x
  map_add' x y := funext fun j => dot_add_right (v j) x y
  map_smul' a x := funext fun j => by
    change dot (v j) (a • x) = a * dot (v j) x
    rw [dot_comm, dot_smul_left, dot_comm]

private def combMap {m r : ℕ} (v : Fin r → 𝔽₂ m) : 𝔽₂ r →ₗ[ZMod 2] 𝔽₂ m where
  toFun c := ∑ j : Fin r, c j • v j
  map_add' c₁ c₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul, RingHom.id_apply]

private lemma dot_combMap {m r : ℕ} (v : Fin r → 𝔽₂ m) (c : 𝔽₂ r) (x : 𝔽₂ m) :
    dot (combMap v c) x = dot c (evalMap v x) := by
  change dot (∑ j : Fin r, c j • v j) x = ∑ j : Fin r, c j * dot (v j) x
  have hsum : ∀ (s : Finset (Fin r)),
      dot (∑ j ∈ s, c j • v j) x = ∑ j ∈ s, c j * dot (v j) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [dot_zero_left]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, dot_add_left, dot_smul_left, ih]
  exact hsum Finset.univ

private lemma combMap_injective {m r : ℕ} {v : Fin r → 𝔽₂ m}
    (hv : LinearIndependent (ZMod 2) v) : Function.Injective (combMap v) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker] at hc
  exact funext (Fintype.linearIndependent_iff.mp hv c hc)

private lemma evalMap_surjective {m r : ℕ} {v : Fin r → 𝔽₂ m}
    (hv : LinearIndependent (ZMod 2) v) : Function.Surjective (evalMap v) := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  let W := LinearMap.range (evalMap v)
  let k := Module.finrank (ZMod 2) W
  have hk_lt : k < r := by
    have := Submodule.finrank_lt hne
    simpa [k, W, 𝔽₂, 𝔽] using this
  let b := Module.finBasis (ZMod 2) W
  let psi : 𝔽₂ r →ₗ[ZMod 2] 𝔽₂ k :=
    { toFun := fun c j => dot c (b j).1
      map_add' := fun c₁ c₂ => funext fun j => dot_add_left c₁ c₂ (b j).1
      map_smul' := fun a c => funext fun j => dot_smul_left a c (b j).1 }
  have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker psi) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker psi
    have hdom : Module.finrank (ZMod 2) (𝔽₂ r) = r := by simp [𝔽₂, 𝔽]
    have hcod : Module.finrank (ZMod 2) (LinearMap.range psi) ≤ k := by
      have := Submodule.finrank_le (LinearMap.range psi)
      simpa [𝔽₂, 𝔽] using this
    omega
  have hker_ne : LinearMap.ker psi ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hdot_W : ∀ w ∈ W, dot c w = 0 := by
    intro w hw
    have hw_eq : w = ∑ j : Fin k, (b.repr ⟨w, hw⟩ j) • (b j).1 := by
      have hrepr := congr_arg Subtype.val (b.sum_repr ⟨w, hw⟩)
      rw [AddSubmonoidClass.coe_finsetSum] at hrepr
      exact hrepr.symm
    rw [hw_eq]
    have hlin : ∀ (s : Finset (Fin k)),
        dot c (∑ j ∈ s, (b.repr ⟨w, hw⟩ j) • (b j).1) =
          ∑ j ∈ s, (b.repr ⟨w, hw⟩ j) * dot c (b j).1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [dot_zero_right]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, dot_add_right, ih, dot_comm c,
          dot_smul_left, dot_comm]
    rw [hlin Finset.univ]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : dot c (b j).1 = 0 := congr_fun hc_ker j
    rw [hj, mul_zero]
  have hcomb0 : combMap v c = 0 := by
    apply eq_zero_of_dot_eq_zero
    intro x
    rw [dot_combMap]
    exact hdot_W (evalMap v x) ⟨x, rfl⟩
  have hc0 : c = 0 := combMap_injective hv (hcomb0.trans (combMap v).map_zero.symm)
  exact hc_ne hc0

private lemma finrank_ker_evalMap {m r : ℕ} {v : Fin r → 𝔽₂ m}
    (hv : LinearIndependent (ZMod 2) v) :
    Module.finrank (ZMod 2) (LinearMap.ker (evalMap v)) = m - r ∧ r ≤ m := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (evalMap v)
  have hrange : LinearMap.range (evalMap v) = ⊤ :=
    LinearMap.range_eq_top.mpr (evalMap_surjective hv)
  rw [hrange, finrank_top] at hrn
  have hm : Module.finrank (ZMod 2) (𝔽₂ m) = m := by simp [𝔽₂, 𝔽]
  have hr : Module.finrank (ZMod 2) (𝔽₂ r) = r := by simp [𝔽₂, 𝔽]
  rw [hm, hr] at hrn
  exact ⟨by omega, by omega⟩

private lemma card_fiber_evalMap {m r : ℕ} {v : Fin r → 𝔽₂ m}
    (hv : LinearIndependent (ZMod 2) v) (y : 𝔽₂ r) :
    (Finset.univ.filter (fun x : 𝔽₂ m => evalMap v x = y)).card = 2 ^ (m - r) := by
  classical
  obtain ⟨x0, hx0⟩ := evalMap_surjective hv y
  have hbij : (Finset.univ.filter (fun x : 𝔽₂ m => evalMap v x = y)).card =
      Fintype.card (LinearMap.ker (evalMap v)) := by
    symm
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun z _ => x0 + z.1) ?_ ?_ ?_
    · intro z _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add, hx0]
      have hz : evalMap v z.1 = 0 := z.2
      rw [hz, add_zero]
    · intro z1 _ z2 _ h
      apply Subtype.ext
      exact add_left_cancel h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hker : evalMap v (x + x0) = 0 := by
        rw [map_add, hx, hx0, f2_add_self]
      refine ⟨⟨x + x0, hker⟩, Finset.mem_univ _, ?_⟩
      calc x0 + (x + x0) = x + (x0 + x0) := by abel
        _ = x := by rw [f2_add_self, add_zero]
  rw [hbij, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, (finrank_ker_evalMap hv).1]

private lemma sum_comp_evalMap {m r : ℕ} {v : Fin r → 𝔽₂ m}
    (hv : LinearIndependent (ZMod 2) v) (g : 𝔽₂ r → ℝ) :
    (∑ x : 𝔽₂ m, g (evalMap v x)) / (2 : ℝ) ^ m = (∑ y : 𝔽₂ r, g y) / (2 : ℝ) ^ r := by
  have hfib : ∑ x : 𝔽₂ m, g (evalMap v x) =
      ∑ y : 𝔽₂ r, ∑ x ∈ Finset.univ.filter (fun x => evalMap v x = y), g (evalMap v x) :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
  rw [hfib]
  have hconst : ∀ y : 𝔽₂ r,
      ∑ x ∈ Finset.univ.filter (fun x => evalMap v x = y), g (evalMap v x) =
        ((2 : ℝ) ^ (m - r)) * g y := by
    intro y
    have hcongr : ∑ x ∈ Finset.univ.filter (fun x => evalMap v x = y), g (evalMap v x) =
        ∑ _x ∈ Finset.univ.filter (fun x => evalMap v x = y), g y := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, card_fiber_evalMap hv y, nsmul_eq_mul]
    push_cast
    rfl
  simp_rw [hconst, ← Finset.mul_sum]
  have hr_le : r ≤ m := (finrank_ker_evalMap hv).2
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - r) * (2 : ℝ) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hr_le]
  rw [hpow]
  have hpos : (2 : ℝ) ^ (m - r) ≠ 0 := by positivity
  field_simp [hpos]

private lemma exists_fin_basis_of_finset {m : ℕ} (S : Finset (𝔽₂ m)) :
    ∃ (r : ℕ) (v : Fin r → 𝔽₂ m),
      LinearIndependent (ZMod 2) v ∧ (∀ j, v j ∈ S) ∧
        ∀ γ ∈ S, γ ∈ Submodule.span (ZMod 2) (Set.range v) := by
  obtain ⟨B, hBS, hBspan, hBli⟩ := exists_linearIndependent (ZMod 2) (S : Set (𝔽₂ m))
  have hfin : Fintype B := Set.Finite.fintype (Set.toFinite B)
  let r : ℕ := @Fintype.card B hfin
  let eB : B ≃ Fin r := @Fintype.equivFin B hfin
  refine ⟨r, fun j => (eB.symm j).1, hBli.comp eB.symm eB.symm.injective,
    fun j => hBS (eB.symm j).2, ?_⟩
  intro γ hγ
  have hrange : Set.range (fun j : Fin r => (eB.symm j).1) = B := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact (eB.symm j).2
    · intro hx
      exact ⟨eB ⟨x, hx⟩, by simp⟩
  rw [hrange, hBspan]
  exact Submodule.subset_span hγ

/-- Rademacher-style Chang's lemma on `𝔽₂^m`. -/
private lemma chang_bound {m r : ℕ} (E : Finset (𝔽₂ m)) (hE : E.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) {v : Fin r → 𝔽₂ m} (hv : LinearIndependent (ZMod 2) v)
    (hspec : ∀ j : Fin r, (δ / 2) * ((E.card : ℝ) / (2 : ℝ) ^ m) ≤ |fHat E (v j)|) :
    (r : ℝ) * (δ ^ 2 / 8) ≤ Real.log ((2 : ℝ) ^ m / (E.card : ℝ)) := by
  set β : ℝ := (E.card : ℝ) / (2 : ℝ) ^ m
  have hβ_pos : 0 < β := by
    have hEc : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hE.card_pos
    positivity
  set t : ℝ := δ / 2
  have ht_pos : 0 < t := by positivity
  let ε : Fin r → ℝ := fun j => if 0 ≤ fHat E (v j) then 1 else -1
  let g0 : 𝔽₂ r → ℝ := fun y => ∑ j : Fin r, ε j * (if y j = 0 then 1 else -1)
  let f : 𝔽₂ m → ℝ := fun x => g0 (evalMap v x)
  -- Step 1: Exponential moment upper bound via independence of coordinates of `evalMap v`
  have hmom : (∑ x : 𝔽₂ m, Real.exp (t * f x)) / (2 : ℝ) ^ m ≤ Real.exp ((r : ℝ) * t ^ 2 / 2) := by
    have hcomp := sum_comp_evalMap hv (fun y => Real.exp (t * g0 y))
    change (∑ x : 𝔽₂ m, Real.exp (t * g0 (evalMap v x))) / (2 : ℝ) ^ m ≤ _
    rw [hcomp]
    have hprod_sum : ∑ y : 𝔽₂ r, Real.exp (t * g0 y) =
        ∏ j : Fin r, ∑ a : ZMod 2, Real.exp (t * (ε j * (if a = 0 then 1 else -1))) := by
      have hrew : ∀ y : 𝔽₂ r, Real.exp (t * g0 y) =
          ∏ j : Fin r, Real.exp (t * (ε j * (if y j = 0 then 1 else -1))) := by
        intro y
        simp only [g0, Finset.mul_sum, Real.exp_sum]
      simp_rw [hrew]
      exact (Fintype.prod_sum (fun j a => Real.exp (t * (ε j * (if a = 0 then 1 else -1))))).symm
    rw [hprod_sum]
    have hdiv : (∏ j : Fin r, ∑ a : ZMod 2, Real.exp (t * (ε j * (if a = 0 then 1 else -1)))) /
        (2 : ℝ) ^ r =
        ∏ j : Fin r, ((Real.exp t + Real.exp (-t)) / 2) := by
      have h2r : (2 : ℝ) ^ r = ∏ _j : Fin r, (2 : ℝ) := by simp
      rw [h2r, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      have hsum2 : ∑ a : ZMod 2, Real.exp (t * (ε j * (if a = 0 then 1 else -1))) =
          Real.exp t + Real.exp (-t) := by
        rw [huniv2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp only [ε, ite_eq_right h10]
        split_ifs <;> ring_nf
      rw [hsum2]
    rw [hdiv]
    calc ∏ _j : Fin r, ((Real.exp t + Real.exp (-t)) / 2)
        ≤ ∏ _j : Fin r, Real.exp (t ^ 2 / 2) := by
          gcongr
          exact cosh_le_exp_half_sq ht_pos.le
      _ = Real.exp ((r : ℝ) * t ^ 2 / 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1
          ring
  -- Step 2: Lower bound on ∑_{x ∈ E} f x
  have hsum_f : (E.card : ℝ) * (r : ℝ) * t ≤ ∑ x ∈ E, f x := by
    have hf_eq : ∀ x : 𝔽₂ m, f x = ∑ j : Fin r, ε j * chi (v j) x := fun _ => rfl
    simp_rw [hf_eq]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin r, ∑ x ∈ E, ε j * chi (v j) x = (2 : ℝ) ^ m * |fHat E (v j)| := by
      intro j
      rw [← Finset.mul_sum]
      have hmul : ε j * fHat E (v j) = |fHat E (v j)| := by
        simp only [ε]
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · push Not at h
          rw [neg_one_mul, abs_of_neg h]
      rw [← hmul, fHat]
      have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2ne]
    simp_rw [hterm]
    calc (E.card : ℝ) * (r : ℝ) * t
        = ∑ _j : Fin r, (2 : ℝ) ^ m * (t * β) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp only [β]
          have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp [h2ne]
      _ ≤ ∑ j : Fin r, (2 : ℝ) ^ m * |fHat E (v j)| := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (hspec j) (by positivity)
  -- Step 3: Jensen's inequality for `Real.exp` on `E`
  have hE_pos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hE.card_pos
  have hjensen : Real.exp (∑ x ∈ E, (E.card : ℝ)⁻¹ * (t * f x)) ≤
      ∑ x ∈ E, (E.card : ℝ)⁻¹ * Real.exp (t * f x) := by
    simpa [smul_eq_mul] using convexOn_exp.map_sum_le
      (t := E) (w := fun _ => (E.card : ℝ)⁻¹) (p := fun x => t * f x)
      (fun _ _ => inv_nonneg.mpr hE_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hE_pos.ne'])
      (fun _ _ => Set.mem_univ _)
  have havg_ge : (r : ℝ) * t ^ 2 ≤ ∑ x ∈ E, (E.card : ℝ)⁻¹ * (t * f x) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : (E.card : ℝ)⁻¹ * (t * ((E.card : ℝ) * (r : ℝ) * t)) ≤
        (E.card : ℝ)⁻¹ * (t * ∑ x ∈ E, f x) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hE_pos.le)
      exact mul_le_mul_of_nonneg_left hsum_f ht_pos.le
    calc (r : ℝ) * t ^ 2
        = (E.card : ℝ)⁻¹ * (t * ((E.card : ℝ) * (r : ℝ) * t)) := by
          field_simp [hE_pos.ne']
      _ ≤ (E.card : ℝ)⁻¹ * (t * ∑ x ∈ E, f x) := h1
  have hchain : β * Real.exp ((r : ℝ) * t ^ 2) ≤ Real.exp ((r : ℝ) * t ^ 2 / 2) := by
    calc β * Real.exp ((r : ℝ) * t ^ 2)
        ≤ β * Real.exp (∑ x ∈ E, (E.card : ℝ)⁻¹ * (t * f x)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr havg_ge) hβ_pos.le
      _ ≤ β * ∑ x ∈ E, (E.card : ℝ)⁻¹ * Real.exp (t * f x) :=
          mul_le_mul_of_nonneg_left hjensen hβ_pos.le
      _ = (∑ x ∈ E, Real.exp (t * f x)) / (2 : ℝ) ^ m := by
          rw [← Finset.mul_sum]
          simp only [β]
          field_simp [hE_pos.ne']
      _ ≤ (∑ x : 𝔽₂ m, Real.exp (t * f x)) / (2 : ℝ) ^ m := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ => (Real.exp_pos _).le)
      _ ≤ Real.exp ((r : ℝ) * t ^ 2 / 2) := hmom
  have hexp_le : Real.exp ((r : ℝ) * t ^ 2 / 2) ≤ 1 / β := by
    have hsplit : Real.exp ((r : ℝ) * t ^ 2) =
        Real.exp ((r : ℝ) * t ^ 2 / 2) * Real.exp ((r : ℝ) * t ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit] at hchain
    have hpos_e : 0 < Real.exp ((r : ℝ) * t ^ 2 / 2) := Real.exp_pos _
    have h1 : β * Real.exp ((r : ℝ) * t ^ 2 / 2) ≤ 1 := by nlinarith
    exact (le_div_iff₀ hβ_pos).mpr (by linarith)
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp] at hlog
  have h1β : 1 / β = (2 : ℝ) ^ m / (E.card : ℝ) := by
    simp only [β]
    field_simp
  rw [h1β] at hlog
  have ht2 : (r : ℝ) * t ^ 2 / 2 = (r : ℝ) * (δ ^ 2 / 8) := by
    simp only [t]; ring
  linarith

/-- Density increment on a fiber of `evalMap v` when `∑_{γ ∈ S} ĥ_A(γ)² ≥ δ² / 2`. -/
private lemma density_increment {m r : ℕ} (A : Finset (𝔽₂ m)) (hA : A.Nonempty)
    {v : Fin r → 𝔽₂ m} (hv : LinearIndependent (ZMod 2) v)
    (S : Finset (𝔽₂ m)) (hS0 : (0 : 𝔽₂ m) ∉ S)
    (hS_span : ∀ γ ∈ S, γ ∈ Submodule.span (ZMod 2) (Set.range v))
    (hspec : (1 / 2 : ℝ) * ((A.card : ℝ) / (2 : ℝ) ^ m) ^ 2 ≤ ∑ γ ∈ S, (fHat A γ) ^ 2) :
    ∃ y0 : 𝔽₂ r, (3 / 2 : ℝ) * ((A.card : ℝ) / (2 : ℝ) ^ m) * (2 : ℝ) ^ (m - r) ≤
      ((A.filter (fun a => evalMap v a = y0)).card : ℝ) := by
  set δ : ℝ := (A.card : ℝ) / (2 : ℝ) ^ m
  have hδ_pos : 0 < δ := by
    have : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
    positivity
  -- Parseval on fibers: 2^r * ∑ y, |fib y|^2 = 2^(2m) * ∑ c, (fHat A (combMap v c))^2
  have hparseval : (2 : ℝ) ^ r * ∑ y : 𝔽₂ r, ((A.filter (fun a => evalMap v a = y)).card : ℝ) ^ 2 =
      ((2 : ℝ) ^ m) ^ 2 * ∑ c : 𝔽₂ r, (fHat A (combMap v c)) ^ 2 := by
    have hlhs : ∑ y : 𝔽₂ r, ((A.filter (fun a => evalMap v a = y)).card : ℝ) ^ 2 =
        ∑ a ∈ A, ∑ b ∈ A, (if evalMap v a = evalMap v b then (1 : ℝ) else 0) := by
      have h1 : ∀ y : 𝔽₂ r, ((A.filter (fun a => evalMap v a = y)).card : ℝ) ^ 2 =
          ∑ a ∈ A, ∑ b ∈ A, (if evalMap v a = y ∧ evalMap v b = y then (1 : ℝ) else 0) := by
        intro y
        rw [sq]
        have hc : ((A.filter (fun a => evalMap v a = y)).card : ℝ) =
            ∑ a ∈ A, (if evalMap v a = y then (1 : ℝ) else 0) := by
          simp [Finset.sum_boole]
        rw [hc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases h1 : evalMap v a = y <;> by_cases h2 : evalMap v b = y <;> simp [h1, h2]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : evalMap v a = evalMap v b
      · rw [ite_eq_left hab, Finset.sum_eq_single (evalMap v a)]
        · simp [hab]
        · intro y _ hya
          simp [Ne.symm hya]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hab]
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [ite_eq_right]
        rintro ⟨h1, h2⟩
        exact hab (h1.trans h2.symm)
    rw [hlhs, Finset.mul_sum]
    have hmul : ∑ a ∈ A, (2 : ℝ) ^ r * ∑ b ∈ A, (if evalMap v a = evalMap v b then (1 : ℝ) else 0) =
        ∑ a ∈ A, ∑ b ∈ A, ∑ c : 𝔽₂ r, chi (combMap v c) (a + b) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hchi : ∀ c : 𝔽₂ r, chi (combMap v c) (a + b) = chi c (evalMap v (a + b)) := by
        intro c
        simp only [chi, dot_combMap]
      simp_rw [hchi, chi_comm _ (evalMap v (a + b)), sum_chi]
      rw [map_add]
      by_cases hab : evalMap v a = evalMap v b
      · simp [hab, f2_add_eq_zero_iff]
      · simp [hab, f2_add_eq_zero_iff]
    rw [hmul]
    have hswap : ∑ a ∈ A, ∑ b ∈ A, ∑ c : 𝔽₂ r, chi (combMap v c) (a + b) =
        ∑ c : 𝔽₂ r, (∑ a ∈ A, chi (combMap v c) a) * (∑ b ∈ A, chi (combMap v c) b) := by
      have h1 : ∀ a ∈ A, ∑ b ∈ A, ∑ c : 𝔽₂ r, chi (combMap v c) (a + b) =
          ∑ c : 𝔽₂ r, ∑ b ∈ A, chi (combMap v c) a * chi (combMap v c) b := by
        intro a _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
          chi_add_right _ _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [fHat, sq]
    have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [h2ne]
  -- Lower bound ∑ c, (fHat A (combMap v c))^2 ≥ (3/2) * δ^2
  have hspec_all : (3 / 2 : ℝ) * δ ^ 2 ≤ ∑ c : 𝔽₂ r, (fHat A (combMap v c)) ^ 2 := by
    have himg : ∑ c : 𝔽₂ r, (fHat A (combMap v c)) ^ 2 =
        ∑ γ ∈ Finset.univ.image (combMap v), (fHat A γ) ^ 2 := by
      rw [Finset.sum_image (fun c₁ _ c₂ _ h => combMap_injective hv h)]
    rw [himg]
    have hsub : insert (0 : 𝔽₂ m) S ⊆ Finset.univ.image (combMap v) := by
      intro γ hγ
      rw [Finset.mem_image]
      rcases Finset.mem_insert.mp hγ with rfl | hγS
      · exact ⟨0, Finset.mem_univ _, (combMap v).map_zero⟩
      · have hspan := hS_span γ hγS
        rw [Submodule.mem_span_range_iff_exists_fun] at hspan
        obtain ⟨c, hc⟩ := hspan
        exact ⟨c, Finset.mem_univ _, hc⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun γ => (fHat A γ) ^ 2) hsub
      (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_insert hS0, fHat_zero] at hle
    linarith
  -- Pigeonhole: some y0 has |fib y0| ≥ (3/2) * δ * 2^(m - r)
  by_contra hnone
  push Not at hnone
  have hsum_card : ∑ y : 𝔽₂ r, ((A.filter (fun a => evalMap v a = y)).card : ℝ) = (A.card : ℝ) := by
    have hnat : ∑ y : 𝔽₂ r, (A.filter (fun a => evalMap v a = y)).card = A.card := by
      simpa using Finset.sum_card_fiberwise_eq_card_filter (s := A) (t := Finset.univ)
        (g := evalMap v)
    exact_mod_cast hnat
  have hstrict : ∑ y : 𝔽₂ r, ((A.filter (fun a => evalMap v a = y)).card : ℝ) ^ 2 <
      ((3 / 2 : ℝ) * δ * (2 : ℝ) ^ (m - r)) * (A.card : ℝ) := by
    rw [← hsum_card, Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro y _
      have hc_nn : 0 ≤ ((A.filter (fun a => evalMap v a = y)).card : ℝ) := Nat.cast_nonneg _
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hnone y).le hc_nn
    · obtain ⟨a0, ha0⟩ := hA
      refine ⟨evalMap v a0, Finset.mem_univ _, ?_⟩
      have hpos : (0 : ℝ) < ((A.filter (fun a => evalMap v a = evalMap v a0)).card : ℝ) := by
        have hmem : a0 ∈ A.filter (fun a => evalMap v a = evalMap v a0) :=
          Finset.mem_filter.mpr ⟨ha0, rfl⟩
        exact_mod_cast Finset.card_pos.mpr ⟨a0, hmem⟩
      rw [sq]
      exact mul_lt_mul_of_pos_right (hnone (evalMap v a0)) hpos
  have hr_le : r ≤ m := (finrank_ker_evalMap hv).2
  have hmul_strict : (2 : ℝ) ^ r * ∑ y : 𝔽₂ r, ((A.filter (fun a => evalMap v a = y)).card : ℝ) ^ 2 <
      ((2 : ℝ) ^ m) ^ 2 * ((3 / 2 : ℝ) * δ ^ 2) := by
    have hpow : (2 : ℝ) ^ r * (2 : ℝ) ^ (m - r) = (2 : ℝ) ^ m := by
      rw [← pow_add, Nat.add_sub_cancel' hr_le]
    have hrhs : (2 : ℝ) ^ r * (((3 / 2 : ℝ) * δ * (2 : ℝ) ^ (m - r)) * (A.card : ℝ)) =
        ((2 : ℝ) ^ m) ^ 2 * ((3 / 2 : ℝ) * δ ^ 2) := by
      have hAc : (A.card : ℝ) = δ * (2 : ℝ) ^ m := by
        simp only [δ]
        have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [h2ne]
      rw [hAc]
      calc (2 : ℝ) ^ r * ((3 / 2 : ℝ) * δ * (2 : ℝ) ^ (m - r) * (δ * (2 : ℝ) ^ m))
          = ((2 : ℝ) ^ r * (2 : ℝ) ^ (m - r)) * (2 : ℝ) ^ m * ((3 / 2 : ℝ) * δ ^ 2) := by ring
        _ = ((2 : ℝ) ^ m) ^ 2 * ((3 / 2 : ℝ) * δ ^ 2) := by rw [hpow]; ring
    rw [← hrhs]
    exact mul_lt_mul_of_pos_left hstrict (by positivity)
  have hge : ((2 : ℝ) ^ m) ^ 2 * ((3 / 2 : ℝ) * δ ^ 2) ≤
      (2 : ℝ) ^ r * ∑ y : 𝔽₂ r, ((A.filter (fun a => evalMap v a = y)).card : ℝ) ^ 2 := by
    rw [hparseval]
    exact mul_le_mul_of_nonneg_left hspec_all (by positivity)
  linarith

/-- Core inductive theorem: if `m ≥ d + (14 / δ²)(d + 1)`, then `A + A` contains a `d`-coset. -/
private lemma exists_coset_in_sumset :
    ∀ (m : ℕ) (A : Finset (𝔽₂ m)), A.Nonempty → ∀ (d : ℕ),
      (d : ℝ) + (14 / ((A.card : ℝ) / (2 : ℝ) ^ m) ^ 2) * ((d : ℝ) + 1) ≤ (m : ℝ) →
      ∃ S : AffineSubspace (ZMod 2) (𝔽₂ m),
        (S : Set (𝔽₂ m)) ⊆ ↑(A + A) ∧ Module.finrank (ZMod 2) S.direction = d := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A hA d hbudget
    set δ : ℝ := (A.card : ℝ) / (2 : ℝ) ^ m
    have hδ_pos : 0 < δ := by
      have : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
      positivity
    have hd_le_m : d ≤ m := by
      have h1 : (d : ℝ) ≤ (m : ℝ) := by
        have : 0 ≤ (14 / δ ^ 2) * ((d : ℝ) + 1) := by positivity
        linarith
      exact_mod_cast h1
    set E : Finset (𝔽₂ m) := Finset.univ \ (A + A)
    -- Case 1: E is small (|E| < 2^(m - d)), so a coordinate-projection fiber misses E
    by_cases hE_small : E.card < 2 ^ (m - d)
    · let proj : 𝔽₂ m →ₗ[ZMod 2] 𝔽₂ (m - d) :=
        { toFun := fun x j => x ⟨d + j.val, by omega⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hsurj : Function.Surjective proj := by
        intro y
        refine ⟨fun i => if h : d ≤ i.val then y ⟨i.val - d, by omega⟩ else 0, ?_⟩
        funext j
        change (if h : d ≤ d + j.val then y ⟨d + j.val - d, _⟩ else 0) = y j
        rw [dite_eq_left (Nat.le_add_right d j.val)]
        congr 1
        ext
        simp
      have himg_lt : (E.image proj).card < Fintype.card (𝔽₂ (m - d)) := by
        rw [card_f2]
        exact (Finset.card_image_le).trans_lt hE_small
      have hex_y : ∃ y : 𝔽₂ (m - d), y ∉ E.image proj := by
        by_contra h
        push Not at h
        have huniv : Finset.univ ⊆ E.image proj := fun y _ => h y
        have := Finset.card_le_card huniv
        rw [Finset.card_univ] at this
        omega
      obtain ⟨y, hy⟩ := hex_y
      obtain ⟨v, hv⟩ := hsurj y
      let S : AffineSubspace (ZMod 2) (𝔽₂ m) := AffineSubspace.mk' v (LinearMap.ker proj)
      refine ⟨S, ?_, ?_⟩
      · intro z hz
        have hker : z - v ∈ LinearMap.ker proj := by
          simpa [S, AffineSubspace.mem_mk'] using hz
        have hpz : proj z = y := by
          have : proj (z - v) = 0 := hker
          rw [map_sub, sub_eq_zero, hv] at this
          exact this
        have hzE : z ∉ E := by
          intro hmem
          exact hy (Finset.mem_image.mpr ⟨z, hmem, hpz⟩)
        simp only [E, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hzE
        exact hzE
      · change Module.finrank (ZMod 2) (AffineSubspace.mk' v (LinearMap.ker proj)).direction = d
        rw [AffineSubspace.direction_mk']
        have hrn := LinearMap.finrank_range_add_finrank_ker proj
        have hrange : LinearMap.range proj = ⊤ := LinearMap.range_eq_top.mpr hsurj
        rw [hrange, finrank_top] at hrn
        have hm : Module.finrank (ZMod 2) (𝔽₂ m) = m := by simp [𝔽₂, 𝔽]
        have hmd : Module.finrank (ZMod 2) (𝔽₂ (m - d)) = m - d := by simp [𝔽₂, 𝔽]
        have hsum : (m - d) + Module.finrank (ZMod 2) (LinearMap.ker proj) = m := by
          rwa [hm, hmd] at hrn
        omega
    -- Case 2: |E| ≥ 2^(m - d), apply Fourier analysis + Chang's lemma + density increment
    · push Not at hE_small
      have hE_ne : E.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [hemp, Finset.card_empty] at hE_small
        have : 0 < 2 ^ (m - d) := by positivity
        omega
      set β : ℝ := (E.card : ℝ) / (2 : ℝ) ^ m
      have hβ_pos : 0 < β := by
        have : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hE_ne.card_pos
        positivity
      -- Large spectrum of E
      let S : Finset (𝔽₂ m) := (Finset.univ.erase 0).filter (fun γ => (δ / 2) * β ≤ |fHat E γ|)
      have hS0 : (0 : 𝔽₂ m) ∉ S := by
        intro h
        exact (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      -- Lower bound ∑_{γ ∈ S} (fHat A γ)^2 ≥ (1/2) * δ^2
      have hspec_A : (1 / 2 : ℝ) * δ ^ 2 ≤ ∑ γ ∈ S, (fHat A γ) ^ 2 := by
        have hconv := conv_zero_fHat A
        have hsplit := Finset.add_sum_erase Finset.univ (fun γ => (fHat A γ) ^ 2 * fHat E γ)
          (Finset.mem_univ (0 : 𝔽₂ m))
        rw [hconv, fHat_zero, fHat_zero] at hsplit
        have hmain : δ ^ 2 * β ≤ ∑ γ ∈ Finset.univ.erase 0, (fHat A γ) ^ 2 * |fHat E γ| := by
          have heq : δ ^ 2 * β = -(∑ γ ∈ Finset.univ.erase 0, (fHat A γ) ^ 2 * fHat E γ) := by
            simp only [δ, β]
            linarith
          rw [heq, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun γ _ => ?_
          have hneg : -((fHat A γ) ^ 2 * fHat E γ) = (fHat A γ) ^ 2 * (-fHat E γ) := by ring
          rw [hneg]
          exact mul_le_mul_of_nonneg_left (neg_le_abs _) (sq_nonneg _)
        have hpart : ∑ γ ∈ Finset.univ.erase 0, (fHat A γ) ^ 2 * |fHat E γ| =
            ∑ γ ∈ S, (fHat A γ) ^ 2 * |fHat E γ| +
              ∑ γ ∈ (Finset.univ.erase 0) \ S, (fHat A γ) ^ 2 * |fHat E γ| := by
          have hsub : S ⊆ Finset.univ.erase 0 := Finset.filter_subset _ _
          exact (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
        have hsmall : ∑ γ ∈ (Finset.univ.erase 0) \ S, (fHat A γ) ^ 2 * |fHat E γ| ≤
            (1 / 2 : ℝ) * δ ^ 2 * β := by
          calc ∑ γ ∈ (Finset.univ.erase 0) \ S, (fHat A γ) ^ 2 * |fHat E γ|
              ≤ ∑ γ ∈ (Finset.univ.erase 0) \ S, (fHat A γ) ^ 2 * ((δ / 2) * β) := by
                refine Finset.sum_le_sum fun γ hγ => ?_
                have hmem := Finset.mem_sdiff.mp hγ
                have hlt : |fHat E γ| < (δ / 2) * β := by
                  by_contra hge
                  push Not at hge
                  exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hge⟩)
                exact mul_le_mul_of_nonneg_left hlt.le (sq_nonneg _)
            _ = ((δ / 2) * β) * ∑ γ ∈ (Finset.univ.erase 0) \ S, (fHat A γ) ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun γ _ => mul_comm _ _
            _ ≤ ((δ / 2) * β) * ∑ γ : 𝔽₂ m, (fHat A γ) ^ 2 := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
            _ = (1 / 2 : ℝ) * δ ^ 2 * β := by
                rw [parseval_fHat]
                simp only [δ]
                ring
        have hbig : ∑ γ ∈ S, (fHat A γ) ^ 2 * |fHat E γ| ≤ β * ∑ γ ∈ S, (fHat A γ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun γ _ => ?_
          rw [mul_comm β]
          exact mul_le_mul_of_nonneg_left ((abs_fHat_le E γ).trans_eq (fHat_zero E)) (sq_nonneg _)
        have hcomb : (1 / 2 : ℝ) * δ ^ 2 * β ≤ β * ∑ γ ∈ S, (fHat A γ) ^ 2 := by linarith
        nlinarith
      -- Extract an opaque basis `v : Fin r → 𝔽₂ m` of `span S` contained in `S`
      obtain ⟨r, v, hv_li, hv_mem, hS_span⟩ := exists_fin_basis_of_finset S
      -- Show r ≥ 1 (so m - r < m for strong induction)
      have hr_pos : 1 ≤ r := by
        by_contra hr0
        have hr_eq : r = 0 := by omega
        have hS_sub : ∀ γ ∈ S, γ = 0 := by
          intro γ hγ
          have hmem := hS_span γ hγ
          have hrange_empty : Set.range v = ∅ := by
            ext x
            simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
            intro j
            exact absurd j.isLt (by omega)
          rw [hrange_empty, Submodule.span_empty, Submodule.mem_bot] at hmem
          exact hmem
        have hS_empty : S = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro γ hγ
          exact hS0 (hS_sub γ hγ ▸ hγ)
        rw [hS_empty, Finset.sum_empty] at hspec_A
        have : 0 < (1 / 2 : ℝ) * δ ^ 2 := by positivity
        linarith
      -- Chang's lemma gives r ≤ (6 / δ^2) * (d + 1)
      have hr_bound : (r : ℝ) ≤ (6 / δ ^ 2) * ((d : ℝ) + 1) := by
        have hch := chang_bound E hE_ne hδ_pos hv_li (fun j => (Finset.mem_filter.mp (hv_mem j)).2)
        have hratio : (2 : ℝ) ^ m / (E.card : ℝ) ≤ (2 : ℝ) ^ d := by
          have hE_ge : (2 : ℝ) ^ (m - d) ≤ (E.card : ℝ) := by exact_mod_cast hE_small
          have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ d * (2 : ℝ) ^ (m - d) := by
            rw [← pow_add, Nat.add_sub_cancel' hd_le_m]
          rw [hpow]
          have hEc_pos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hE_ne.card_pos
          rw [div_le_iff₀ hEc_pos]
          exact mul_le_mul_of_nonneg_left hE_ge (by positivity)
        have hlog : Real.log ((2 : ℝ) ^ m / (E.card : ℝ)) ≤ (d : ℝ) * Real.log 2 := by
          have hpos1 : 0 < (2 : ℝ) ^ m / (E.card : ℝ) := by
            have : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hE_ne.card_pos
            positivity
          calc Real.log ((2 : ℝ) ^ m / (E.card : ℝ))
              ≤ Real.log ((2 : ℝ) ^ d) := Real.log_le_log hpos1 hratio
            _ = (d : ℝ) * Real.log 2 := Real.log_pow 2 d
        have hlog2 : Real.log 2 ≤ 3 / 4 := by
          have := Real.log_two_lt_d9
          linarith
        have h1 : (r : ℝ) * (δ ^ 2 / 8) ≤ (d : ℝ) * (3 / 4) := by
          calc (r : ℝ) * (δ ^ 2 / 8) ≤ (d : ℝ) * Real.log 2 := hch.trans hlog
            _ ≤ (d : ℝ) * (3 / 4) := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg d)
        have h2 : (r : ℝ) ≤ (6 / δ ^ 2) * (d : ℝ) := by
          have hδ2 : 0 < δ ^ 2 := by positivity
          rw [show (6 / δ ^ 2) * (d : ℝ) = ((d : ℝ) * (3 / 4)) / (δ ^ 2 / 8) by field_simp; ring]
          exact (le_div_iff₀ (by positivity : (0 : ℝ) < δ ^ 2 / 8)).mpr h1
        have h3 : (6 / δ ^ 2) * (d : ℝ) ≤ (6 / δ ^ 2) * ((d : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        exact h2.trans h3
      -- Density increment on a fiber `A.filter (evalMap v · = y0)`
      obtain ⟨y0, hy0⟩ := density_increment A hA hv_li S hS0 hS_span hspec_A
      set F : Finset (𝔽₂ m) := A.filter (fun a => evalMap v a = y0)
      have hF_ne : F.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        rw [hemp, Finset.card_empty, Nat.cast_zero] at hy0
        have : (0 : ℝ) < (3 / 2 : ℝ) * δ * (2 : ℝ) ^ (m - r) := by positivity
        linarith
      obtain ⟨x0, hx0⟩ := hF_ne
      have hx0_eval : evalMap v x0 = y0 := (Finset.mem_filter.mp hx0).2
      -- Transport F shifted by x0 into 𝔽₂ (m - r) via H = ker (evalMap v) ≃ₗ 𝔽₂ (m - r)
      let H : Submodule (ZMod 2) (𝔽₂ m) := LinearMap.ker (evalMap v)
      have hfinH : Module.finrank (ZMod 2) H = m - r := (finrank_ker_evalMap hv_li).1
      have hr_le_m : r ≤ m := (finrank_ker_evalMap hv_li).2
      have hfin_eq : Module.finrank (ZMod 2) H = Module.finrank (ZMod 2) (𝔽₂ (m - r)) := by
        rw [hfinH]
        simp [𝔽₂, 𝔽]
      obtain ⟨eH⟩ : Nonempty (H ≃ₗ[ZMod 2] 𝔽₂ (m - r)) :=
        ⟨LinearEquiv.ofFinrankEq H (𝔽₂ (m - r)) hfin_eq⟩
      have hshift_H : ∀ a ∈ F, a + x0 ∈ H := by
        intro a ha
        change evalMap v (a + x0) = 0
        rw [map_add, (Finset.mem_filter.mp ha).2, hx0_eval, f2_add_self]
      let A' : Finset (𝔽₂ (m - r)) :=
        Finset.univ.filter (fun u : 𝔽₂ (m - r) => (eH.symm u).1 + x0 ∈ F)
      have hA'_card : A'.card = F.card := by
        refine Finset.card_bij (fun u _ => (eH.symm u).1 + x0) ?_ ?_ ?_
        · intro u hu
          exact (Finset.mem_filter.mp hu).2
        · intro u1 _ u2 _ h
          have h1 : (eH.symm u1).1 = (eH.symm u2).1 := add_right_cancel h
          exact eH.symm.injective (Subtype.ext h1)
        · intro a ha
          refine ⟨eH ⟨a + x0, hshift_H a ha⟩, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have heval : (eH.symm (eH ⟨a + x0, hshift_H a ha⟩)).1 = a + x0 := by simp
            rw [heval, add_assoc, f2_add_self, add_zero]
            exact ha
          · have heval : (eH.symm (eH ⟨a + x0, hshift_H a ha⟩)).1 = a + x0 := by simp
            rw [heval, add_assoc, f2_add_self, add_zero]
      have hA'_ne : A'.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hx0⟩⟩
      -- Check new density δ' ≥ (3/2) * δ and new dimension budget
      set δ' : ℝ := (A'.card : ℝ) / (2 : ℝ) ^ (m - r)
      have hδ'_ge : (3 / 2 : ℝ) * δ ≤ δ' := by
        simp only [δ', hA'_card]
        exact (le_div_iff₀ (by positivity)).mpr hy0
      have hbudget' : (d : ℝ) + (14 / δ' ^ 2) * ((d : ℝ) + 1) ≤ ((m - r : ℕ) : ℝ) := by
        have h1 : 14 / δ' ^ 2 ≤ 8 / δ ^ 2 := by
          have hsq : ((3 / 2 : ℝ) * δ) ^ 2 ≤ δ' ^ 2 :=
            pow_le_pow_left₀ (by positivity) hδ'_ge 2
          have hdiv : 14 / δ' ^ 2 ≤ 14 / ((3 / 2 : ℝ) * δ) ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
          have h56 : 14 / ((3 / 2 : ℝ) * δ) ^ 2 ≤ 8 / δ ^ 2 := by
            have hδ2 : 0 < δ ^ 2 := by positivity
            rw [show 14 / ((3 / 2 : ℝ) * δ) ^ 2 = (56 / 9 : ℝ) / δ ^ 2 by field_simp; ring]
            exact div_le_div_of_nonneg_right (by norm_num) hδ2.le
          exact hdiv.trans h56
        have h2 : (14 / δ' ^ 2) * ((d : ℝ) + 1) ≤ (8 / δ ^ 2) * ((d : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        rw [Nat.cast_sub hr_le_m]
        have h3 : (14 / δ ^ 2) * ((d : ℝ) + 1) - (6 / δ ^ 2) * ((d : ℝ) + 1) =
            (8 / δ ^ 2) * ((d : ℝ) + 1) := by ring
        linarith
      -- Apply strong IH at dimension m - r < m
      obtain ⟨S', hS'_sub, hS'_dim⟩ := ih (m - r) (by omega) A' hA'_ne d hbudget'
      let ι : 𝔽₂ (m - r) →ₗ[ZMod 2] 𝔽₂ m := H.subtype.comp eH.symm.toLinearMap
      have hι_inj : Function.Injective ι := H.subtype_injective.comp eH.symm.injective
      refine ⟨S'.map ι.toAffineMap, ?_, ?_⟩
      · rw [AffineSubspace.coe_map]
        rintro z ⟨u, hu, rfl⟩
        have hu_sum : u ∈ A' + A' := hS'_sub hu
        rw [Finset.mem_add] at hu_sum
        rcases hu_sum with ⟨a', ha', b', hb', rfl⟩
        have haF : (eH.symm a').1 + x0 ∈ F := (Finset.mem_filter.mp ha').2
        have hbF : (eH.symm b').1 + x0 ∈ F := (Finset.mem_filter.mp hb').2
        have hsum_eq : ι (a' + b') = ((eH.symm a').1 + x0) + ((eH.symm b').1 + x0) := by
          rw [map_add]
          change (eH.symm a').1 + (eH.symm b').1 = ((eH.symm a').1 + x0) + ((eH.symm b').1 + x0)
          calc (eH.symm a').1 + (eH.symm b').1
              = ((eH.symm a').1 + (eH.symm b').1) + (x0 + x0) := by rw [f2_add_self, add_zero]
            _ = ((eH.symm a').1 + x0) + ((eH.symm b').1 + x0) := by abel
        change ι (a' + b') ∈ (↑(A + A) : Set (𝔽₂ m))
        rw [hsum_eq]
        exact Finset.mem_coe.mpr (Finset.add_mem_add
          (Finset.mem_filter.mp haF).1 (Finset.mem_filter.mp hbF).1)
      · rw [AffineSubspace.map_direction]
        change Module.finrank (ZMod 2) (Submodule.map ι S'.direction) = d
        exact (Submodule.equivMapOfInjective ι hι_inj S'.direction).finrank_eq.symm.trans hS'_dim

/-- Lower bound for Green's Open Problem 51: `A + A` must contain a coset of dimension `≫_α n`. -/
theorem green_51.lower :
    ∀ (α : ℝ), 0 < α → α ≤ 1 →
    ∃ c > 0, ∀ᶠ (n : ℕ) in atTop, c * (n : ℝ) ≤ guaranteedMaxCosetDim n α := by
  intro α hα0 hα1
  set c : ℝ := α ^ 2 / 32
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, ?_⟩
  rw [eventually_atTop]
  refine ⟨Nat.ceil (2 * (1 + 28 / α ^ 2)) + 1, fun n hn => ?_⟩
  set d : ℕ := Nat.ceil (c * (n : ℝ))
  have hd_ge : c * (n : ℝ) ≤ (d : ℝ) := Nat.le_ceil _
  have hd_lt : (d : ℝ) < c * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hnonempty : { maxCosetDim (ZMod 2) (𝔽₂ n) ↑(A + A) |
      (A : Finset (𝔽₂ n)) (_h : A.dens ≥ α) }.Nonempty := by
    let U : Finset (𝔽₂ n) := Finset.univ
    refine ⟨maxCosetDim (ZMod 2) (𝔽₂ n) ↑(U + U), U, ?_, rfl⟩
    rw [dens_f2_eq, Finset.card_univ, card_f2]
    push_cast
    rw [div_self (by positivity)]
    exact hα1
  have hle_guar : d ≤ guaranteedMaxCosetDim n α := by
    unfold guaranteedMaxCosetDim
    apply le_csInf hnonempty
    rintro k ⟨A, hA_dens, rfl⟩
    have hδ_ge : α ≤ (A.card : ℝ) / (2 : ℝ) ^ n := by
      rwa [← dens_f2_eq]
    have hA_ne : A.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div] at hδ_ge
      linarith
    have hbudget : (d : ℝ) + (14 / ((A.card : ℝ) / (2 : ℝ) ^ n) ^ 2) * ((d : ℝ) + 1) ≤ (n : ℝ) := by
      have hdiv_le : 14 / ((A.card : ℝ) / (2 : ℝ) ^ n) ^ 2 ≤ 14 / α ^ 2 := by
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ hα0.le hδ_ge 2)
      have hcoeff : c + (14 / α ^ 2) * c ≤ 1 / 2 := by
        have hα2 : α ^ 2 ≤ 1 := by nlinarith
        have h1 : (14 / α ^ 2) * c = 14 / 32 := by
          simp only [c]
          field_simp [hα0.ne']
        rw [h1]
        simp only [c]
        linarith
      have hconst : 1 + 28 / α ^ 2 ≤ (n : ℝ) / 2 := by
        have hn' : (Nat.ceil (2 * (1 + 28 / α ^ 2)) : ℝ) ≤ (n : ℝ) := by
          have : Nat.ceil (2 * (1 + 28 / α ^ 2)) ≤ n := by omega
          exact_mod_cast this
        have hceil := Nat.le_ceil (2 * (1 + 28 / α ^ 2))
        linarith
      calc (d : ℝ) + (14 / ((A.card : ℝ) / (2 : ℝ) ^ n) ^ 2) * ((d : ℝ) + 1)
          ≤ (d : ℝ) + (14 / α ^ 2) * ((d : ℝ) + 1) := by
            gcongr
        _ ≤ (c * (n : ℝ) + 1) + (14 / α ^ 2) * ((c * (n : ℝ) + 1) + 1) := by
            have h14 : 0 ≤ 14 / α ^ 2 := by positivity
            nlinarith
        _ = (c + (14 / α ^ 2) * c) * (n : ℝ) + (1 + 28 / α ^ 2) := by ring
        _ ≤ (1 / 2) * (n : ℝ) + (n : ℝ) / 2 := by
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            nlinarith
        _ = (n : ℝ) := by ring
    obtain ⟨S, hS_sub, hS_dim⟩ := exists_coset_in_sumset n A hA_ne d hbudget
    unfold maxCosetDim
    apply le_csSup
    · refine ⟨Module.finrank (ZMod 2) (𝔽₂ n), ?_⟩
      rintro _ ⟨S', _, rfl⟩
      exact Submodule.finrank_le S'.direction
    · exact ⟨S, hS_sub, hS_dim⟩
  exact hd_ge.trans (Nat.cast_le.mpr hle_guar)

end Lower

end Green51
