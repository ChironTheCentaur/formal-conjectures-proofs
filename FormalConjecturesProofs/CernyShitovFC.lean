/-
Copyright 2026 The Formal Conjectures Authors.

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
# Černý conjecture: Shitov's upper bound `(7/48 + 2·15625/1597536) n³ + o(n³)`

We prove `CernyConjecture.shitov_upper_bound` (statement verbatim from
`google-deepmind/formal-conjectures` @ `5df6107b`, `Wikipedia/CernyConjecture.lean`), with the
explicit error term `f n = 3 n²`. The auxiliary predicates `DFA.IsSynchronizingWord` and
`DFA.IsSynchronizing` are copied verbatim from `FormalConjecturesForMathlib/Computability/DFA.lean`.

Route (own clean-room Lean; sources: Y. Shitov, JALC 24 (2019) 367–373, arXiv:1901.06542, and
M. Szykuła, STACS 2018, arXiv:1702.05455):

* **Pin–Frankl step** (`pin_frankl`): a `k`-set of a synchronizing automaton is compressed by a
  word of length `≤ C(n-k+2, 2)`. Shortest compressing words give a skew set-pair system of
  pairs, bounded by `C(b+2, 2)` via the polynomial method (`skew_pairs`: the symmetric products
  `P_i(x) P_i(y)` are linearly independent in a space of dimension `C(b+2, 2)`).
* **Szykuła's Lemma 2** (`szykula_lemma2`): the span chain of the vectors `[S][w]`.
* **Shitov's Theorem 2** (`shitov_thm2`) with Szykuła's Lemma 7 (`card_single`).
* These give two facts about `lam i`, the least length of a word of corank `≥ i`
  (`lam_F1`, `lam_F2`); everything after that is a pure inequality (`seq_bound`).
* **Shitov's Proposition 7** is replaced by an explicit LP-dual certificate (`core_bound`):
  weights `t²/(r(r+1))` and `t²/(K-1)` against the count of short gaps (`dual_count`), telescoping
  sums (`P_sum`, `Q_sum`), and the choice `t = clamp(2γ - 4ρ, 0, γ)`, `γ = √(2H)`, reducing all
  cases to the cubic `γ² n/4 - 129 γ³/375 ≤ (2·15625/1597536) n³` (`cubic`), tight at
  `γ = 125 n/258`, Shitov's extremal point.
-/

@[expose] public section

namespace DFA

variable {α : Type*} {σ : Type*}

/-- A word `w` is a **synchronizing word** (or reset word) for a DFA `M` if reading `w` from
any state leads to the same single state. -/
def IsSynchronizingWord (M : DFA α σ) (w : List α) : Prop :=
  ∃ p : σ, ∀ q : σ, M.evalFrom q w = p

/-- A DFA `M` is **synchronizing** if it has at least one synchronizing word. -/
def IsSynchronizing (M : DFA α σ) : Prop :=
  ∃ w : List α, M.IsSynchronizingWord w

end DFA

namespace CernyShitovFC

open Finset Polynomial

/-! ### Skew Bollobás bound for pairs (polynomial method) -/

section Skew

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- index set `{(s, r) : r ≤ s ≤ b}` -/
def symIdx (b : ℕ) : Finset (Σ _ : ℕ, ℕ) := (range (b + 1)).sigma (fun s => range (s + 1))

lemma card_symIdx (b : ℕ) : (symIdx b).card = (b + 2) * (b + 1) / 2 := by
  rw [symIdx, card_sigma]
  simp only [card_range]
  have h : ∑ i ∈ range (b + 1), (i + 1) = ∑ i ∈ range (b + 2), i := by
    rw [sum_range_succ' (fun i => i) (b + 1)]; simp
  rw [h]
  have := Finset.sum_range_id_mul_two (b + 2)
  rw [show b + 2 - 1 = b + 1 by omega] at this
  omega

theorem skew_pairs (k m : ℕ) (A : Fin m → Finset ι) (hA : ∀ i, (A i).card = k)
    (x y : Fin m → ι) (hin : ∀ i, x i ∈ A i ∧ y i ∈ A i)
    (hskew : ∀ i j, i < j → ¬ (x j ∈ A i ∧ y j ∈ A i)) :
    m ≤ (Fintype.card ι - k + 2) * (Fintype.card ι - k + 1) / 2 := by
  classical
  set b := Fintype.card ι - k with hb
  let e := Fintype.equivFin ι
  let t : ι → ℚ := fun z => ((e z : ℕ) : ℚ)
  have ht : Function.Injective t := by
    intro a a' h
    have : ((e a : ℕ) : ℚ) = ((e a' : ℕ) : ℚ) := h
    exact e.injective (Fin.ext (by exact_mod_cast this))
  let P : Fin m → ℚ[X] := fun i => ∏ z ∈ univ \ A i, (X - C (t z))
  have hPdeg : ∀ i, (P i).natDegree < b + 1 := by
    intro i
    have h1 : (P i).natDegree = (univ \ A i).card := by
      simp only [P]
      rw [natDegree_prod_of_monic _ _ (fun z _ => monic_X_sub_C (t z))]
      simp
    have h2 : (univ \ A i).card = b := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hA]
    omega
  have hPeval : ∀ i z, (P i).eval (t z) = 0 ↔ z ∉ A i := by
    intro i z
    simp only [P, eval_prod, eval_sub, eval_X, eval_C]
    rw [prod_eq_zero_iff]
    constructor
    · rintro ⟨z', hz', h0⟩
      have : z = z' := ht (sub_eq_zero.mp h0)
      subst this
      simpa using hz'
    · intro hz
      exact ⟨z, by simpa using hz, sub_self _⟩
  let Φ : Fin m → (ι × ι → ℚ) := fun i p => (P i).eval (t p.1) * (P i).eval (t p.2)
  let g : (Σ _ : ℕ, ℕ) → (ι × ι → ℚ) := fun sr p =>
    t p.1 ^ sr.2 * t p.2 ^ sr.1 + t p.1 ^ sr.1 * t p.2 ^ sr.2
  let V := Submodule.span ℚ ((symIdx b).image g : Set (ι × ι → ℚ))
  have hmem : ∀ i, Φ i ∈ V := by
    intro i
    have hg : ∀ r s, (fun p : ι × ι => t p.1 ^ r * t p.2 ^ s + t p.1 ^ s * t p.2 ^ r)
        = g ⟨max r s, min r s⟩ := by
      intro r s
      funext p
      simp only [g]
      rcases le_total r s with h | h
      · rw [max_eq_right h, min_eq_left h]
      · rw [max_eq_left h, min_eq_right h]; ring
    have hgmem : ∀ r < b + 1, ∀ s < b + 1, g ⟨max r s, min r s⟩ ∈ V := by
      intro r hr s hs
      apply Submodule.subset_span
      simp only [coe_image, Set.mem_image, mem_coe]
      refine ⟨⟨max r s, min r s⟩, ?_, rfl⟩
      simp only [symIdx, mem_sigma, mem_range]
      constructor
      · exact max_lt hr hs
      · exact Nat.lt_succ_of_le (min_le_max)
    have hΦ : Φ i = ∑ r ∈ range (b + 1), ∑ s ∈ range (b + 1),
        ((P i).coeff r * (P i).coeff s / 2) • g ⟨max r s, min r s⟩ := by
      funext p
      simp only [Φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [eval_eq_sum_range' (hPdeg i), eval_eq_sum_range' (hPdeg i)]
      simp_rw [← hg]
      simp only [mul_add, sum_add_distrib]
      rw [sum_mul_sum]
      have hc : ∑ r ∈ range (b + 1), ∑ s ∈ range (b + 1),
          (P i).coeff r * (P i).coeff s / 2 * (t p.1 ^ s * t p.2 ^ r) =
          ∑ r ∈ range (b + 1), ∑ s ∈ range (b + 1),
          (P i).coeff r * (P i).coeff s / 2 * (t p.1 ^ r * t p.2 ^ s) := by
        rw [sum_comm]
        apply sum_congr rfl; intro r _; apply sum_congr rfl; intro s _; ring
      rw [hc, ← sum_add_distrib]
      apply sum_congr rfl; intro r _
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro s _
      ring
    rw [hΦ]
    exact Submodule.sum_mem _ fun r hr => Submodule.sum_mem _ fun s hs =>
      Submodule.smul_mem _ _ (hgmem r (mem_range.mp hr) s (mem_range.mp hs))
  have hli : LinearIndependent ℚ Φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    simp only [not_forall] at hne
    set S := univ.filter (fun i => c i ≠ 0) with hS
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hne; exact ⟨i, by simp [hS, hi]⟩
    set i0 := S.max' hSne
    have hi0 : c i0 ≠ 0 := by
      have := S.max'_mem hSne; simpa [hS] using this
    have hev := congrFun hc (x i0, y i0)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    rw [sum_eq_single i0] at hev
    · have h1 : (P i0).eval (t (x i0)) ≠ 0 := fun h => ((hPeval _ _).mp h) (hin i0).1
      have h2 : (P i0).eval (t (y i0)) ≠ 0 := fun h => ((hPeval _ _).mp h) (hin i0).2
      simp only [Φ] at hev
      exact mul_ne_zero hi0 (mul_ne_zero h1 h2) hev
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with h | h
      · have := hskew i i0 h
        simp only [Φ]
        by_cases hx : x i0 ∈ A i
        · have hy : y i0 ∉ A i := fun hy => this ⟨hx, hy⟩
          rw [(hPeval i (y i0)).mpr hy]; ring
        · rw [(hPeval i (x i0)).mpr hx]; ring
      · have : c i = 0 := by
          by_contra hci
          have hiS : i ∈ S := by simp [hS, hci]
          exact absurd (S.le_max' i hiS) (not_le.mpr h)
        rw [this, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  let Φ' : Fin m → V := fun i => ⟨Φ i, hmem i⟩
  have hli' : LinearIndependent ℚ Φ' := LinearIndependent.of_comp V.subtype hli
  have h1 := hli'.fintype_card_le_finrank
  have h2 : Module.finrank ℚ V ≤ ((symIdx b).image g).card := finrank_span_finset_le_card _
  have h3 : ((symIdx b).image g).card ≤ (symIdx b).card := card_image_le
  rw [card_symIdx] at h3
  simp only [Fintype.card_fin] at h1
  omega

end Skew

/-! ### Images of sets under words -/

section Img

variable {α : Type*} {σ : Type*} [DecidableEq σ]

/-- The image `S · w` of a set of states under a word. -/
def img (M : DFA α σ) (S : Finset σ) (w : List α) : Finset σ := S.image (fun q => M.evalFrom q w)

lemma img_append (M : DFA α σ) (S : Finset σ) (u v : List α) :
    img M S (u ++ v) = img M (img M S u) v := by
  simp only [img, Finset.image_image, DFA.evalFrom_of_append, Function.comp_def]

@[simp] lemma img_nil (M : DFA α σ) (S : Finset σ) : img M S [] = S := by simp [img]

lemma card_img_le (M : DFA α σ) (S : Finset σ) (w : List α) : (img M S w).card ≤ S.card :=
  card_image_le

lemma img_mono (M : DFA α σ) {S T : Finset σ} (h : S ⊆ T) (w : List α) :
    img M S w ⊆ img M T w := image_subset_image h

lemma mem_img (M : DFA α σ) (S : Finset σ) (w : List α) (q : σ) :
    q ∈ img M S w ↔ ∃ s ∈ S, M.evalFrom s w = q := by simp [img]

/-- a pair of distinct states with the same image is compressed -/
lemma card_img_lt_of_pair (M : DFA α σ) (S : Finset σ) (w : List α) {x y : σ}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (he : M.evalFrom x w = M.evalFrom y w) :
    (img M S w).card < S.card := by
  have : img M S w = img M (S.erase y) w := by
    apply le_antisymm
    · intro q hq
      rw [mem_img] at hq ⊢
      obtain ⟨s, hs, rfl⟩ := hq
      by_cases hsy : s = y
      · subst hsy; exact ⟨x, mem_erase.mpr ⟨hne, hx⟩, he⟩
      · exact ⟨s, mem_erase.mpr ⟨hsy, hs⟩, rfl⟩
    · exact img_mono M (erase_subset _ _) w
  rw [this]
  calc (img M (S.erase y) w).card ≤ (S.erase y).card := card_img_le _ _ _
    _ < S.card := card_erase_lt_of_mem hy

/-- a synchronizing word maps every set into a single state -/
lemma img_sync (M : DFA α σ) {z : List α} (hz : M.IsSynchronizingWord z) (S : Finset σ) :
    (img M S z).card ≤ 1 := by
  obtain ⟨p, hp⟩ := hz
  apply card_le_one.mpr
  intro a ha b hb
  rw [mem_img] at ha hb
  obtain ⟨s, -, rfl⟩ := ha
  obtain ⟨s', -, rfl⟩ := hb
  rw [hp, hp]

end Img

/-! ### The Pin–Frankl step -/

section PinFrankl

variable {α : Type*} {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem pin_frankl (M : DFA α σ) (hM : M.IsSynchronizing) (T : Finset σ) (hT : 2 ≤ T.card) :
    ∃ w : List α, (img M T w).card < T.card ∧
      w.length ≤ (Fintype.card σ - T.card + 2) * (Fintype.card σ - T.card + 1) / 2 := by
  classical
  have hex : ∃ m, ∃ w : List α, w.length = m ∧ (img M T w).card < T.card := by
    obtain ⟨z, hz⟩ := hM
    exact ⟨z.length, z, rfl, lt_of_le_of_lt (img_sync M hz T) (by omega)⟩
  set m := Nat.find hex with hm
  obtain ⟨w, hwl, hwc⟩ := Nat.find_spec hex
  rw [← hm] at hwl
  have hmin : ∀ v : List α, v.length < m → T.card ≤ (img M T v).card := by
    intro v hv
    by_contra h
    exact Nat.find_min hex hv ⟨v, rfl, not_le.mp h⟩
  set k := T.card
  let A : Fin m → Finset σ := fun i => img M T (w.take i)
  have hA : ∀ i, (A i).card = k := by
    intro i
    apply le_antisymm (card_img_le _ _ _)
    apply hmin
    simp only [List.length_take]
    exact lt_of_le_of_lt (min_le_left _ _) i.2
  have hsplit : ∀ i : Fin m, img M (A i) (w.drop i) = img M T w := by
    intro i
    simp only [A]
    rw [← img_append, List.take_append_drop]
  have hpair : ∀ i : Fin m, ∃ x y, x ∈ A i ∧ y ∈ A i ∧ x ≠ y ∧
      M.evalFrom x (w.drop i) = M.evalFrom y (w.drop i) := by
    intro i
    have hlt : (img M (A i) (w.drop i)).card < (A i).card := by rw [hsplit, hA]; exact hwc
    obtain ⟨x, hx, y, hy, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (f := fun q => M.evalFrom q (w.drop i)) (by
        intro q hq
        simp only [mem_coe, mem_img]
        exact ⟨q, hq, rfl⟩)
    exact ⟨x, y, hx, hy, hne, he⟩
  choose x y hx hy hne he using hpair
  have hskew : ∀ i j : Fin m, i < j → ¬ (x j ∈ A i ∧ y j ∈ A i) := by
    intro i j hij ⟨hxi, hyi⟩
    have hc : (img M (A i) (w.drop j)).card < (A i).card :=
      card_img_lt_of_pair M (A i) (w.drop j) hxi hyi (hne j) (he j)
    have hlen : (w.take i ++ w.drop j).length < m := by
      simp only [List.length_append, List.length_take, List.length_drop, hwl]
      have := i.2; have := j.2; have : (i : ℕ) < j := hij
      omega
    have := hmin _ hlen
    rw [img_append] at this
    simp only [A] at hc
    rw [hA] at hc
    omega
  exact ⟨w, hwc, hwl ▸ skew_pairs k m A hA x y (fun i => ⟨hx i, hy i⟩) hskew⟩

end PinFrankl

end CernyShitovFC

namespace CernyShitovFC

open Finset

section Szykula

variable {α : Type*} {σ : Type*} [DecidableEq σ]

/-- `vec M S w q` = number of states of `S` sent to `q` by `w`. -/
def vec (M : DFA α σ) (S : Finset σ) (w : List α) : σ → ℚ :=
  fun q => ((S.filter (fun s => M.evalFrom s w = q)).card : ℚ)

/-- action of a letter on vectors -/
def act [Fintype σ] (M : DFA α σ) (a : α) : (σ → ℚ) →ₗ[ℚ] (σ → ℚ) where
  toFun v q := ∑ p ∈ univ.filter (fun p => M.step p a = q), v p
  map_add' v v' := by funext q; simp [sum_add_distrib]
  map_smul' c v := by funext q; simp [mul_sum]

lemma vec_append_letter [Fintype σ] (M : DFA α σ) (S : Finset σ) (w : List α) (a : α) :
    vec M S (w ++ [a]) = act M a (vec M S w) := by
  funext q
  simp only [vec, act, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Nat.cast_sum]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := fun s => M.evalFrom s w)
    (t := univ.filter (fun p => M.step p a = q))]
  · apply sum_congr rfl
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    congr 1
    ext s
    simp only [mem_filter, DFA.evalFrom_of_append, DFA.evalFrom_singleton]
    constructor
    · rintro ⟨⟨hs, -⟩, h⟩; exact ⟨hs, h⟩
    · rintro ⟨hs, h⟩; exact ⟨⟨hs, by rw [h, hp]⟩, h⟩
  · intro s hs
    simp only [coe_filter, Set.mem_ofPred_eq, DFA.evalFrom_of_append,
      DFA.evalFrom_singleton] at hs
    simp [hs.2]

lemma sum_vec [Fintype σ] (M : DFA α σ) (S : Finset σ) (w : List α) :
    ∑ q, vec M S w q = S.card := by
  simp only [vec]
  rw [← Nat.cast_sum]
  congr 1
  exact (card_eq_sum_card_fiberwise (fun s _ => mem_univ _)).symm

lemma vec_nonneg (M : DFA α σ) (S : Finset σ) (w : List α) (q : σ) : 0 ≤ vec M S w q := by
  simp [vec]

lemma vec_eq_zero_iff (M : DFA α σ) (S : Finset σ) (w : List α) (q : σ) :
    vec M S w q = 0 ↔ q ∉ img M S w := by
  simp only [vec, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff, mem_img, not_exists,
    not_and]

/-- span of the vectors of words of length `≤ i` -/
def L (M : DFA α σ) (S : Finset σ) (i : ℕ) : Submodule ℚ (σ → ℚ) :=
  Submodule.span ℚ (vec M S '' {w | w.length ≤ i})

lemma L_mono (M : DFA α σ) (S : Finset σ) {i j : ℕ} (h : i ≤ j) : L M S i ≤ L M S j :=
  Submodule.span_mono (Set.image_mono fun _ hw => le_trans hw h)

lemma vec_mem_L (M : DFA α σ) (S : Finset σ) (w : List α) : vec M S w ∈ L M S w.length :=
  Submodule.subset_span (Set.mem_image_of_mem _ (show w.length ≤ w.length from le_rfl))

lemma map_act_le [Fintype σ] (M : DFA α σ) (S : Finset σ) (i : ℕ) (a : α) :
    (L M S i).map (act M a) ≤ L M S (i + 1) := by
  rw [L, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  rw [← vec_append_letter]
  apply Submodule.subset_span
  refine Set.mem_image_of_mem _ (show (w ++ [a]).length ≤ i + 1 from ?_)
  have hw' : w.length ≤ i := hw
  simp only [List.length_append, List.length_singleton]
  omega

lemma L_stab_step [Fintype σ] (M : DFA α σ) (S : Finset σ) (i : ℕ) (h : L M S (i + 1) ≤ L M S i) :
    L M S (i + 2) ≤ L M S (i + 1) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, hw, rfl⟩
  have hw : w.length ≤ i + 2 := hw
  by_cases hwl : w.length ≤ i + 1
  · exact vec_mem_L M S w |> fun h' => L_mono M S hwl h'
  · have hne : w ≠ [] := by intro h0; simp [h0] at hwl
    rw [← List.dropLast_append_getLast hne, vec_append_letter]
    have h1 : vec M S w.dropLast ∈ L M S i := by
      apply h
      apply L_mono M S (j := i + 1) (by simp; omega) (vec_mem_L M S _)
    exact map_act_le M S i _ (Submodule.mem_map_of_mem h1)

lemma L_stab [Fintype σ] (M : DFA α σ) (S : Finset σ) (i : ℕ) (h : L M S (i + 1) ≤ L M S i) :
    ∀ N, L M S N ≤ L M S i := by
  have key : ∀ d, L M S (i + d + 1) ≤ L M S (i + d) := by
    intro d
    induction d with
    | zero => simpa using h
    | succ d ih =>
      have := L_stab_step M S (i + d) ih
      simpa [add_assoc] using this
  have key2 : ∀ d, L M S (i + d) ≤ L M S i := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => exact le_trans (by simpa [add_assoc] using key d) ih
  intro N
  rcases le_total N i with hN | hN
  · exact L_mono M S hN
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
    exact key2 d

theorem szykula_lemma2 [Fintype σ] (M : DFA α σ) (S A : Finset σ) (hA0 : A.Nonempty) (hAS : A ⊂ S)
    (hav : ∃ w : List α, ¬ A ⊆ img M S w) :
    ∃ w : List α, w.length ≤ Fintype.card σ - A.card ∧
      (¬ A ⊆ img M S w ∨ (img M S w).card < S.card) := by
  classical
  by_contra hcon
  simp only [not_exists, not_and, not_or, not_not, not_lt] at hcon
  set D := Fintype.card σ - A.card with hD
  have hAlt : A.card < S.card := card_lt_card hAS
  have hSn : S.card ≤ Fintype.card σ := card_le_univ S
  have hSne : S.Nonempty := hA0.mono hAS.subset
  -- the relation subspace
  let K : Submodule ℚ (σ → ℚ) :=
    { carrier := {v | ∀ a ∈ A, ((S.card : ℚ) - A.card) * v a = ∑ p ∈ univ \ A, v p}
      add_mem' := by
        intro v v' hv hv' a ha
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at hv hv' ⊢
        rw [mul_add, hv a ha, hv' a ha, sum_add_distrib]
      zero_mem' := by intro a _; simp
      smul_mem' := by
        intro c v hv a ha
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hv ⊢
        rw [← mul_sum, ← hv a ha]; ring }
  have hgen : ∀ w : List α, w.length ≤ D → vec M S w ∈ K := by
    intro w hw
    obtain ⟨hsub, hcard⟩ := hcon w hw
    have hinj : Set.InjOn (fun s => M.evalFrom s w) S := by
      have : (img M S w).card = S.card := le_antisymm (card_img_le _ _ _) hcard
      exact card_image_iff.mp this
    have hone : ∀ a ∈ A, vec M S w a = 1 := by
      intro a ha
      obtain ⟨s, hs, hsa⟩ := (mem_img M S w a).mp (hsub ha)
      simp only [vec]
      have : S.filter (fun s' => M.evalFrom s' w = a) = {s} := by
        ext s'
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hs', h⟩; exact hinj hs' hs (h.trans hsa.symm)
        · rintro rfl; exact ⟨hs, hsa⟩
      rw [this]; simp
    intro a ha
    have hsum := sum_vec M S w
    rw [← sum_sdiff (subset_univ A)] at hsum
    rw [sum_congr rfl hone] at hsum
    simp only [sum_const, nsmul_eq_mul, mul_one] at hsum
    rw [hone a ha]
    linarith
  have hLK : L M S D ≤ K := by
    rw [L, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    exact hgen w hw
  -- dimension of K
  have hKdim : Module.finrank ℚ K ≤ D := by
    let restr : (σ → ℚ) →ₗ[ℚ] (↥(univ \ A) → ℚ) := LinearMap.funLeft ℚ ℚ Subtype.val
    have hinj : Function.Injective (restr.comp K.subtype) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      apply Subtype.ext
      funext q
      have hv' : ∀ p ∉ A, (v : σ → ℚ) p = 0 := by
        intro p hp
        have := congrFun hv ⟨p, by simp [hp]⟩
        simpa [restr, LinearMap.funLeft] using this
      by_cases hq : q ∈ A
      · have h1 := v.2 q hq
        rw [sum_eq_zero (fun p hp => hv' p (mem_sdiff.mp hp).2)] at h1
        have hne : ((S.card : ℚ) - A.card) ≠ 0 := by
          have : (A.card : ℚ) < S.card := by exact_mod_cast hAlt
          linarith
        simpa using (mul_eq_zero.mp h1).resolve_left hne
      · simpa using hv' q hq
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
    rw [card_sdiff_of_subset (subset_univ _), card_univ] at this
    exact this
  -- dimension growth
  have h0 : 1 ≤ Module.finrank ℚ (L M S 0) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro h
    have hm : vec M S [] ∈ L M S 0 := vec_mem_L M S []
    rw [h] at hm
    have := sum_vec M S []
    rw [(Submodule.mem_bot ℚ).mp hm] at this
    simp only [Pi.zero_apply, sum_const_zero] at this
    have : (0 : ℚ) < S.card := by exact_mod_cast hSne.card_pos
    linarith
  have hstab : ∃ j < D, L M S (j + 1) ≤ L M S j := by
    by_contra hns
    simp only [not_exists, not_and] at hns
    have grow : ∀ j ≤ D, j + 1 ≤ Module.finrank ℚ (L M S j) := by
      intro j
      induction j with
      | zero => intro _; simpa using h0
      | succ j ih =>
        intro hj
        have hlt : L M S j < L M S (j + 1) :=
          lt_of_le_of_ne (L_mono M S (Nat.le_succ j)) (fun heq => hns j (by omega) heq.ge)
        have := Submodule.finrank_lt_finrank_of_lt hlt
        have := ih (by omega)
        omega
    have := grow D le_rfl
    have := Submodule.finrank_mono hLK
    omega
  obtain ⟨j, hjD, hj⟩ := hstab
  obtain ⟨w0, hw0⟩ := hav
  have hmem : vec M S w0 ∈ K :=
    hLK (L_mono M S (le_of_lt hjD) (L_stab M S j hj w0.length (vec_mem_L M S w0)))
  obtain ⟨a0, ha0A, ha0⟩ := not_subset.mp hw0
  have hz : vec M S w0 a0 = 0 := (vec_eq_zero_iff M S w0 a0).mpr ha0
  have h1 := hmem a0 ha0A
  rw [hz, mul_zero] at h1
  have hout : ∀ p ∈ univ \ A, vec M S w0 p = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun p _ => vec_nonneg M S w0 p)).mp h1.symm
  have hne : ((S.card : ℚ) - A.card) ≠ 0 := by
    have : (A.card : ℚ) < S.card := by exact_mod_cast hAlt
    linarith
  have hin : ∀ a ∈ A, vec M S w0 a = 0 := by
    intro a ha
    have := hmem a ha
    rw [sum_eq_zero hout] at this
    exact (mul_eq_zero.mp this).resolve_left hne
  have hsum := sum_vec M S w0
  rw [← sum_sdiff (subset_univ A), sum_eq_zero hout, sum_eq_zero hin] at hsum
  have : (0 : ℚ) < S.card := by exact_mod_cast hSne.card_pos
  linarith

end Szykula

end CernyShitovFC

namespace CernyShitovFC

open Finset

section Automaton

variable {α : Type*} {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Szykuła's Lemma 7 (`g = 1`): the states whose fibre under `u` is a singleton. -/
def single (M : DFA α σ) (u : List α) : Finset σ :=
  univ.filter (fun s => ∀ s', M.evalFrom s' u = M.evalFrom s u → s' = s)

lemma card_single (M : DFA α σ) (u : List α) (r : ℕ)
    (hr : (img M univ u).card + r = Fintype.card σ) :
    Fintype.card σ ≤ (single M u).card + 2 * r := by
  classical
  set A := single M u
  set B := univ \ A
  have hsplit : img M univ u ⊆ img M A u ∪ img M B u := by
    intro q hq
    obtain ⟨s, -, rfl⟩ := (mem_img M univ u q).mp hq
    by_cases hs : s ∈ A
    · exact mem_union_left _ ((mem_img M A u _).mpr ⟨s, hs, rfl⟩)
    · exact mem_union_right _ ((mem_img M B u _).mpr ⟨s, by simp [B, hs], rfl⟩)
  have hA : (img M A u).card ≤ A.card := card_img_le _ _ _
  have hB : 2 * (img M B u).card ≤ B.card := by
    rw [card_eq_sum_card_fiberwise (f := fun s => M.evalFrom s u) (s := B) (t := img M B u)
      (fun s hs => (mem_img M B u _).mpr ⟨s, hs, rfl⟩), mul_comm, ← smul_eq_mul,
      ← sum_const]
    apply sum_le_sum
    intro q hq
    obtain ⟨s, hsB, rfl⟩ := (mem_img M B u q).mp hq
    have hsA : s ∉ A := (mem_sdiff.mp hsB).2
    simp only [A, single, mem_filter, mem_univ, true_and, not_forall] at hsA
    obtain ⟨s', hs'e, hs'ne⟩ := hsA
    have hs'B : s' ∈ B := by
      simp only [B, A, single, mem_sdiff, mem_univ, mem_filter, true_and, not_forall]
      exact ⟨s, hs'e.symm, fun h => hs'ne h.symm⟩
    have : ({s, s'} : Finset σ) ⊆ B.filter (fun x => M.evalFrom x u = M.evalFrom s u) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨hsB, rfl⟩
      · exact mem_filter.mpr ⟨hs'B, hs'e⟩
    have h2 := card_le_card this
    rw [card_pair (fun h => hs'ne h.symm)] at h2
    simpa using h2
  have hAB : A.card + B.card = Fintype.card σ := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    have := card_le_univ A
    omega
  have := card_le_card hsplit
  have := card_union_le (img M A u) (img M B u)
  omega

lemma img_univ_nonempty [Nonempty σ] (M : DFA α σ) (w : List α) : (img M univ w).Nonempty :=
  (univ_nonempty).image _

omit [Fintype σ] in
/-- A word that fixes a set under every letter fixes it under every word. -/
lemma exists_letter_move (M : DFA α σ) (hM : M.IsSynchronizing) (A : Finset σ)
    (hA : 2 ≤ A.card) : ∃ b : α, ¬ A ⊆ img M A [b] := by
  by_contra h
  simp only [not_exists, not_not] at h
  have hfix : ∀ b, img M A [b] = A := fun b =>
    (eq_of_subset_of_card_le (h b) (card_img_le _ _ _)).symm
  have hall : ∀ z : List α, img M A z = A := by
    intro z
    induction z with
    | nil => simp
    | cons b z ih =>
      rw [show b :: z = [b] ++ z from rfl, img_append, hfix, ih]
  obtain ⟨z, hz⟩ := hM
  have := img_sync M hz A
  rw [hall] at this
  omega

/-- Shitov's Theorem 2. -/
theorem shitov_thm2 (M : DFA α σ) (hM : M.IsSynchronizing) (u v : List α) (r : ℕ)
    (hr1 : 1 ≤ r) (hrn : 2 * r + 2 ≤ Fintype.card σ)
    (hu : (img M univ u).card + r = Fintype.card σ)
    (hv : ∀ v' : List α, v'.length ≤ v.length + 2 * r →
      (img M univ v).card ≤ (img M univ v').card) :
    ∃ x : List α, x.length ≤ u.length + v.length + 2 * r ∧
      (img M univ x).card + r + 1 ≤ Fintype.card σ := by
  classical
  set A := single M u with hAdef
  have hAc : Fintype.card σ ≤ A.card + 2 * r := card_single M u r hu
  have hA2 : 2 ≤ A.card := by omega
  set S := img M univ v with hSdef
  have hw : ∃ w : List α, w.length ≤ 2 * r ∧ ¬ A ⊆ img M S w := by
    by_cases hAS : A ⊆ S
    · by_cases hSA : S ⊆ A
      · have hSeq : S = A := subset_antisymm hSA hAS
        obtain ⟨b, hb⟩ := exists_letter_move M hM A hA2
        exact ⟨[b], by simp; omega, by rw [hSeq]; exact hb⟩
      · have hss : A ⊂ S := ssubset_of_subset_of_ne hAS (fun h => hSA (h ▸ subset_refl _))
        have hav : ∃ w : List α, ¬ A ⊆ img M S w := by
          obtain ⟨z, hz⟩ := hM
          refine ⟨z, fun hsub => ?_⟩
          have := card_le_card hsub
          have := img_sync M ⟨_, hz.choose_spec⟩ S
          omega
        obtain ⟨w, hwl, hwc⟩ := szykula_lemma2 M S A (card_pos.mp (by omega)) hss hav
        have hwl' : w.length ≤ 2 * r := by
          have := card_le_univ A
          omega
        rcases hwc with h | h
        · exact ⟨w, hwl', h⟩
        · exfalso
          have := hv (v ++ w) (by simp; omega)
          rw [img_append, ← hSdef] at this
          omega
    · exact ⟨[], by simp, by simpa using hAS⟩
  obtain ⟨w, hwl, hwA⟩ := hw
  obtain ⟨a, haA, haS⟩ := not_subset.mp hwA
  refine ⟨v ++ w ++ u, by simp; omega, ?_⟩
  have hsub : img M univ (v ++ w ++ u) ⊆ (img M univ u).erase (M.evalFrom a u) := by
    intro q hq
    rw [img_append] at hq
    obtain ⟨b, hb, rfl⟩ := (mem_img M _ u q).mp hq
    refine mem_erase.mpr ⟨?_, (mem_img M univ u _).mpr ⟨b, mem_univ _, rfl⟩⟩
    intro he
    have hba : b = a := by
      have := (mem_filter.mp haA).2 b he
      exact this
    rw [hba, img_append] at hb
    exact haS hb
  have := card_le_card hsub
  have hmem : M.evalFrom a u ∈ img M univ u := (mem_img M univ u _).mpr ⟨a, mem_univ _, rfl⟩
  rw [card_erase_of_mem hmem] at this
  omega

/-! ### The length function `lam` -/

/-- `lam M i` = least length of a word of corank at least `i`. -/
noncomputable def lam (M : DFA α σ) (i : ℕ) : ℕ :=
  sInf {L | ∃ w : List α, w.length = L ∧ (img M univ w).card + i ≤ Fintype.card σ}

lemma lam_le (M : DFA α σ) {i : ℕ} (w : List α)
    (hw : (img M univ w).card + i ≤ Fintype.card σ) : lam M i ≤ w.length :=
  Nat.sInf_le ⟨w, rfl, hw⟩

lemma lam_spec (M : DFA α σ) (hM : M.IsSynchronizing) {i : ℕ} (hi : i + 1 ≤ Fintype.card σ) :
    ∃ w : List α, w.length = lam M i ∧ (img M univ w).card + i ≤ Fintype.card σ := by
  have hne : {L | ∃ w : List α, w.length = L ∧ (img M univ w).card + i
      ≤ Fintype.card σ}.Nonempty := by
    obtain ⟨z, hz⟩ := hM
    exact ⟨z.length, z, rfl, by have := img_sync M hz univ; omega⟩
  exact Nat.sInf_mem hne

lemma lam_zero (M : DFA α σ) : lam M 0 = 0 :=
  Nat.eq_zero_of_le_zero (lam_le M [] (by simp [card_univ]))

lemma lam_mono (M : DFA α σ) (hM : M.IsSynchronizing) {i : ℕ}
    (hi : i + 2 ≤ Fintype.card σ) : lam M i ≤ lam M (i + 1) := by
  obtain ⟨w, hwl, hwc⟩ := lam_spec M hM (i := i + 1) (by omega)
  rw [← hwl]
  exact lam_le M w (by omega)

/-- F1: the Pin–Frankl step. -/
lemma lam_F1 (M : DFA α σ) (hM : M.IsSynchronizing) {r : ℕ} (hr : r + 2 ≤ Fintype.card σ) :
    lam M (r + 1) ≤ lam M r + (r + 1) * (r + 2) / 2 := by
  obtain ⟨u, hul, huc⟩ := lam_spec M hM (i := r) (by omega)
  by_cases h : (img M univ u).card + (r + 1) ≤ Fintype.card σ
  · have := lam_le M u h; omega
  · have heq : (img M univ u).card + r = Fintype.card σ := by omega
    obtain ⟨w, hwc, hwl⟩ := pin_frankl M hM (img M univ u) (by omega)
    have h1 := lam_le M (u ++ w) (i := r + 1) (by rw [img_append]; omega)
    have h2 : Fintype.card σ - (img M univ u).card = r := by omega
    rw [h2] at hwl
    simp only [List.length_append] at h1
    have : (r + 2) * (r + 1) = (r + 1) * (r + 2) := by ring
    rw [this] at hwl
    omega

/-- F2: Shitov's Theorem 5 step. -/
lemma lam_F2 (M : DFA α σ) (hM : M.IsSynchronizing) {r τ : ℕ} (hr1 : 1 ≤ r)
    (hrn : 2 * r + 2 ≤ Fintype.card σ) (hτ : τ + 1 ≤ Fintype.card σ)
    (hgap : τ + 1 = Fintype.card σ ∨ lam M τ + 2 * r < lam M (τ + 1)) :
    lam M (r + 1) ≤ lam M r + lam M τ + 2 * r := by
  obtain ⟨u, hul, huc⟩ := lam_spec M hM (i := r) (by omega)
  by_cases h : (img M univ u).card + (r + 1) ≤ Fintype.card σ
  · have := lam_le M u h; omega
  · have heq : (img M univ u).card + r = Fintype.card σ := by omega
    obtain ⟨v, hvl, hvc⟩ := lam_spec M hM hτ
    have hne : Nonempty σ := by
      obtain ⟨z, p, _⟩ := hM; exact ⟨p⟩
    have hv : ∀ v' : List α, v'.length ≤ v.length + 2 * r →
        (img M univ v).card ≤ (img M univ v').card := by
      intro v' hv'
      by_contra hlt
      simp only [not_le] at hlt
      rcases hgap with hg | hg
      · have := (img_univ_nonempty M v').card_pos
        omega
      · have := lam_le M v' (i := τ + 1) (by omega)
        omega
    obtain ⟨x, hxl, hxc⟩ := shitov_thm2 M hM u v r hr1 hrn heq hv
    have := lam_le M x (i := r + 1) (by omega)
    omega

/-- the reset word of length `lam (n - 1)` -/
lemma lam_sync (M : DFA α σ) (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length = lam M (Fintype.card σ - 1) := by
  have hne : Nonempty σ := by
    obtain ⟨z, p, _⟩ := hM; exact ⟨p⟩
  have hpos : 0 < Fintype.card σ := Fintype.card_pos
  obtain ⟨w, hwl, hwc⟩ := lam_spec M hM (i := Fintype.card σ - 1) (by omega)
  refine ⟨w, ?_, hwl⟩
  have h1 : (img M univ w).card = 1 := by
    have := (img_univ_nonempty M w).card_pos; omega
  obtain ⟨p, hp⟩ := card_eq_one.mp h1
  refine ⟨p, fun q => ?_⟩
  have : M.evalFrom q w ∈ img M univ w := (mem_img M univ w _).mpr ⟨q, mem_univ _, rfl⟩
  rw [hp] at this
  simpa using this

end Automaton

end CernyShitovFC

namespace CernyShitovFC

open Finset

/-! ### The optimisation (replaces Shitov's Proposition 7 by an explicit LP dual) -/

/-- `Fsum d ρ r = ∑_{j < ρ, d j ≤ 2 r} d j`. -/
noncomputable def Fsum (d : ℕ → ℕ) (ρ r : ℕ) : ℝ :=
  ∑ j ∈ range ρ, if d j ≤ 2 * r then (d j : ℝ) else 0

lemma Fsum_nonneg (d : ℕ → ℕ) (ρ r : ℕ) : 0 ≤ Fsum d ρ r :=
  sum_nonneg fun j _ => by split_ifs <;> positivity

lemma Fsum_mono (d : ℕ → ℕ) (ρ : ℕ) {r r' : ℕ} (h : r ≤ r') : Fsum d ρ r ≤ Fsum d ρ r' := by
  apply sum_le_sum
  intro j _
  by_cases h1 : d j ≤ 2 * r
  · have h2 : d j ≤ 2 * r' := by omega
    simp [h1, h2]
  · simp only [h1, ite_false]; split_ifs <;> positivity

lemma dual_one (c : ℝ) (hc : 0 ≤ c) (D ρ : ℕ) (hρ : 1 ≤ ρ) (m : ℕ) (hm : ρ ≤ m) :
    ∑ r ∈ Ico ρ m, c / ((r : ℝ) * (r + 1)) * (if D ≤ 2 * r then (D : ℝ) else 0)
      + c / m * (if D ≤ 2 * m then (D : ℝ) else 0) ≤ 2 * c := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Ico_self, sum_empty, zero_add]
    split_ifs with h
    · have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
      have hD : (D : ℝ) ≤ 2 * ρ := by exact_mod_cast h
      rw [div_mul_eq_mul_div, div_le_iff₀ hρ']
      nlinarith
    · linarith
  | succ m hm ih =>
    rw [sum_Ico_succ_top hm]
    have hm0 : (0 : ℝ) < m := by have : 1 ≤ m := le_trans hρ hm; exact_mod_cast this
    by_cases h : D ≤ 2 * m
    · have h' : D ≤ 2 * (m + 1) := by omega
      simp only [h, h', ite_true] at ih ⊢
      have key : c / ((m : ℝ) * (m + 1)) * D + c / ((m + 1 : ℕ) : ℝ) * D = c / m * D := by
        push_cast
        field_simp
        ring
      linarith
    · have hz : ∑ r ∈ Ico ρ m, c / ((r : ℝ) * (r + 1)) * (if D ≤ 2 * r then (D : ℝ) else 0)
          = 0 := by
        apply sum_eq_zero
        intro r hr
        have : ¬ D ≤ 2 * r := by simp only [mem_Ico] at hr; omega
        simp [this]
      rw [hz]
      simp only [h, ite_false, mul_zero, add_zero, zero_add]
      split_ifs with h2
      · have hD : (D : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast h2
        have hp : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hp]
        nlinarith
      · linarith

lemma dual_count (c : ℝ) (hc : 0 ≤ c) (d : ℕ → ℕ) (ρ m : ℕ) (hρ : 1 ≤ ρ) (hm : ρ ≤ m) :
    ∑ r ∈ Ico ρ m, c / ((r : ℝ) * (r + 1)) * Fsum d ρ r + c / m * Fsum d ρ m ≤ 2 * c * ρ := by
  simp only [Fsum, mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  calc _ ≤ ∑ _j ∈ range ρ, 2 * c := sum_le_sum fun j _ => dual_one c hc (d j) ρ hρ m hm
    _ = 2 * c * ρ := by simp; ring

/-- telescoping upper bound -/
lemma tele (f : ℕ → ℝ) (U : ℝ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x < b → f x ≤ U ((x : ℝ) + 1) - U x) :
    ∑ x ∈ Ico a b, f x ≤ U b - U a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ico_succ_top hb]
    have h1 := ih (fun x hx hxb => h x hx (by omega))
    have h2 := h b hb (by omega)
    push_cast
    linarith

/-- the cubic antiderivative used for the `x^2/2` part -/
noncomputable def V (t x : ℝ) : ℝ := x ^ 3 / 6 - x ^ 2 / 4 + x / 12 - t ^ 2 * x / 2

lemma P_sum (a b : ℕ) (t : ℝ) (ht : 0 ≤ t) (hab : a ≤ b) (htb : t ≤ b) :
    ∑ x ∈ Ico a b, max 0 (((x : ℝ) ^ 2 - t ^ 2) / 2) ≤ V t b - V t (max a t) + (2 * t + 1) / 4 := by
  set c := max a ⌈t⌉₊ with hc
  have hcb : c ≤ b := max_le hab (Nat.ceil_le.mpr htb)
  have hac : a ≤ c := le_max_left _ _
  rw [← sum_Ico_consecutive _ hac hcb]
  have h1 : ∑ x ∈ Ico a c, max 0 (((x : ℝ) ^ 2 - t ^ 2) / 2) = 0 := by
    apply sum_eq_zero
    intro x hx
    simp only [mem_Ico] at hx
    have hx1 : x < ⌈t⌉₊ := by
      rcases le_total a ⌈t⌉₊ with h | h
      · rw [hc, max_eq_right h] at hx; exact hx.2
      · rw [hc, max_eq_left h] at hx; omega
    have hxt : (x : ℝ) < t := Nat.lt_ceil.mp hx1
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    apply max_eq_left
    nlinarith
  have h2 : ∑ x ∈ Ico c b, max 0 (((x : ℝ) ^ 2 - t ^ 2) / 2) ≤ V t b - V t c := by
    apply tele _ _ c b hcb
    intro x hx _
    have hxt : t ≤ (x : ℝ) := by
      have : ⌈t⌉₊ ≤ x := le_trans (le_max_right _ _) hx
      exact Nat.ceil_le.mp this
    rw [max_eq_right (by nlinarith)]
    simp only [V]; ring_nf; linarith
  have h3 : V t (max a t) - (2 * t + 1) / 4 ≤ V t c := by
    rcases le_or_gt t a with hta | hta
    · have hca : c = a := by
        rw [hc]; exact max_eq_left (Nat.ceil_le.mpr hta)
      rw [hca, max_eq_left hta]; linarith
    · have hca : c = ⌈t⌉₊ := by
        rw [hc]; apply max_eq_right
        exact le_of_lt (Nat.lt_ceil.mpr hta)
      rw [hca, max_eq_right (le_of_lt hta)]
      have hc1 : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
      have hc2 : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one ht
      set u := (⌈t⌉₊ : ℝ) - t with hu
      have hu0 : 0 ≤ u := by linarith
      have hu1 : u ≤ 1 := by linarith
      have : (⌈t⌉₊ : ℝ) = t + u := by linarith
      rw [this]
      simp only [V]
      nlinarith [mul_nonneg hu0 ht, mul_nonneg (mul_nonneg hu0 hu0) ht,
        mul_nonneg (mul_nonneg hu0 hu0) hu0, mul_nonneg hu0 (sub_nonneg.mpr hu1),
        mul_nonneg (mul_nonneg hu0 ht) (sub_nonneg.mpr hu1)]
  rw [h1, zero_add]
  linarith

lemma Q_sum (s K : ℕ) (t H : ℝ) (hH : 0 ≤ H) (hs1 : 1 ≤ s) (hts : t ≤ s) (ht : 0 ≤ t)
    (hsK : s ≤ K) :
    ∑ x ∈ Ico s K, H * max 0 (1 - t ^ 2 / (x : ℝ) ^ 2)
      ≤ (H * K + H * t ^ 2 / K) - (H * s + H * t ^ 2 / s) := by
  have := tele (fun x => H * max 0 (1 - t ^ 2 / (x : ℝ) ^ 2))
    (fun y => H * y + H * t ^ 2 / y) s K hsK ?_
  · simpa using this
  intro x hx _
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast le_trans hs1 hx
  have hxt : t ≤ (x : ℝ) := le_trans hts (by exact_mod_cast hx)
  have hx0 : (0 : ℝ) < x := by linarith
  have hsq : t ^ 2 ≤ (x : ℝ) ^ 2 := by nlinarith
  rw [max_eq_right (by rw [sub_nonneg, div_le_one (by positivity)]; exact hsq)]
  have key : t ^ 2 / ((x : ℝ) * (x + 1)) ≤ t ^ 2 / (x : ℝ) ^ 2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity); nlinarith
  have e : H * ((x : ℝ) + 1) + H * t ^ 2 / ((x : ℝ) + 1) - (H * x + H * t ^ 2 / x)
      = H * (1 - t ^ 2 / ((x : ℝ) * (x + 1))) := by
    field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) hH

lemma termG (t : ℝ) (r : ℕ) (hr : 1 ≤ r) (G H : ℝ) (hG0 : 0 ≤ G) (hGr : G ≤ (r : ℝ) ^ 2 / 2)
    (hGH : G ≤ H) :
    (1 - t ^ 2 / ((r : ℝ) * (r + 1))) * G ≤ max 0 ((((r + 1 : ℕ) : ℝ) ^ 2 - t ^ 2) / 2) ∧
    (1 - t ^ 2 / ((r : ℝ) * (r + 1))) * G ≤ H * max 0 (1 - t ^ 2 / ((r + 1 : ℕ) : ℝ) ^ 2) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hrr : (0 : ℝ) < r * (r + 1) := by positivity
  push_cast
  rcases le_or_gt (1 - t ^ 2 / ((r : ℝ) * (r + 1))) 0 with hw | hw
  · have : (1 - t ^ 2 / ((r : ℝ) * (r + 1))) * G ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hw hG0
    exact ⟨le_trans this (le_max_left _ _),
      le_trans this (mul_nonneg (le_trans hG0 hGH) (le_max_left _ _))⟩
  · have htr : t ^ 2 < (r : ℝ) * (r + 1) := by
      rw [sub_pos, div_lt_one hrr] at hw; exact hw
    constructor
    · apply le_trans _ (le_max_right _ _)
      calc (1 - t ^ 2 / ((r : ℝ) * (r + 1))) * G
          ≤ (1 - t ^ 2 / ((r : ℝ) * (r + 1))) * ((r : ℝ) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hGr hw.le
        _ = ((r : ℝ) ^ 2 - t ^ 2 * r / (r + 1)) / 2 := by field_simp
        _ ≤ (((r : ℝ) + 1) ^ 2 - t ^ 2) / 2 := by
            have : t ^ 2 / ((r : ℝ) + 1) ≤ r := by
              rw [div_le_iff₀ (by positivity)]; nlinarith
            have e : t ^ 2 * r / ((r : ℝ) + 1) = t ^ 2 - t ^ 2 / (r + 1) := by
              field_simp; ring
            rw [e]; nlinarith
    · have h1 : t ^ 2 / (((r : ℝ) + 1) ^ 2) ≤ t ^ 2 / ((r : ℝ) * (r + 1)) := by
        apply div_le_div_of_nonneg_left (by positivity) hrr; nlinarith
      calc (1 - t ^ 2 / ((r : ℝ) * (r + 1))) * G ≤ (1 - t ^ 2 / ((r : ℝ) * (r + 1))) * H :=
            mul_le_mul_of_nonneg_left hGH hw.le
        _ ≤ (1 - t ^ 2 / (((r : ℝ) + 1) ^ 2)) * H := by
            apply mul_le_mul_of_nonneg_right (by linarith) (le_trans hG0 hGH)
        _ ≤ H * max 0 (1 - t ^ 2 / (((r : ℝ) + 1) ^ 2)) := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (le_max_right _ _) (le_trans hG0 hGH)

/-- The constant `2 · 15625 / 1597536`. -/
noncomputable def Tc : ℝ := 2 * 15625 / 1597536

lemma cubic (g n : ℝ) (hg : 0 ≤ g) (hn : 0 ≤ n) :
    g ^ 2 * n / 4 - 129 * g ^ 3 / 375 ≤ Tc * n ^ 3 := by
  simp only [Tc]
  nlinarith [mul_nonneg (sq_nonneg (g - 125 * n / 258)) (by positivity : 0 ≤ g + 125 * n / 516)]

end CernyShitovFC

namespace CernyShitovFC

open Finset

noncomputable def V0 (t x : ℝ) : ℝ := x ^ 3 / 6 - t ^ 2 * x / 2

lemma V0_mono (t y0 y1 : ℝ) (ht : 0 ≤ t) (h0 : t ≤ y0) (h01 : y0 ≤ y1) : V0 t y0 ≤ V0 t y1 := by
  simp only [V0]
  have : 0 ≤ (y1 - y0) * ((y1 ^ 2 + y1 * y0 + y0 ^ 2) / 6 - t ^ 2 / 2) := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_le_mul h0 h0 ht (by linarith), mul_le_mul (le_trans h0 h01) h0 ht (by linarith),
      mul_le_mul (le_trans h0 h01) (le_trans h0 h01) ht (by linarith)]
  nlinarith

lemma V_low (t y0 y1 : ℝ) (ht : 0 ≤ t) (h0 : t ≤ y0) (h01 : y0 ≤ y1) :
    V0 t y0 - y1 ^ 2 / 4 ≤ V t y1 := by
  have := V0_mono t y0 y1 ht h0 h01
  simp only [V0, V] at this ⊢
  nlinarith

lemma V_high (t g s : ℝ) (ht : 0 ≤ t) (htg : t ≤ g) (hgs : g ≤ s) (hs : s ≤ g + 1) :
    V t s ≤ V0 t g + s ^ 2 / 2 + s / 12 := by
  simp only [V0, V]
  have hg : 0 ≤ g := le_trans ht htg
  have hb : (s - g) * ((s ^ 2 + s * g + g ^ 2) / 6 - t ^ 2 / 2) ≤ s ^ 2 / 2 := by
    rcases le_or_gt ((s ^ 2 + s * g + g ^ 2) / 6 - t ^ 2 / 2) 0 with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgs) h]
    · have h1 : (s - g) * ((s ^ 2 + s * g + g ^ 2) / 6 - t ^ 2 / 2)
          ≤ 1 * ((s ^ 2 + s * g + g ^ 2) / 6 - t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) h.le
      nlinarith [mul_le_mul hgs hgs hg (by linarith), mul_le_mul hgs (le_refl s) (by linarith)
        (by linarith)]
  nlinarith

/-- the three cases of the dual choice -/
lemma Bc_le (ρ g n : ℝ) (hρ : 0 ≤ ρ) (hg : 0 < g) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ g ∧
      2 * t ^ 2 * ρ + V0 t g - V0 t (max ρ t) + g ^ 2 / 2 * (n / 2 - g) - g * t ^ 2 / 2
        ≤ g ^ 2 * n / 4 - 129 * g ^ 3 / 375 := by
  rcases le_or_gt (2 * g) (5 * ρ) with hA | hA
  · refine ⟨0, le_refl _, hg.le, ?_⟩
    rw [max_eq_left hρ]
    simp only [V0]
    have : 2 * g / 5 ≤ ρ := by linarith
    have h3 : (2 * g / 5) ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ (by positivity) this 3
    nlinarith
  · rcases le_or_gt (2 * g) (8 * ρ) with hB | hB
    · refine ⟨2 * g - 4 * ρ, by linarith, by linarith, ?_⟩
      rw [max_eq_right (by linarith)]
      simp only [V0]
      have ht : 2 * g / 5 ≤ 2 * g - 4 * ρ := by linarith
      have h3 : (2 * g / 5) ^ 3 ≤ (2 * g - 4 * ρ) ^ 3 := pow_le_pow_left₀ (by positivity) ht 3
      nlinarith
    · refine ⟨g, hg.le, le_refl _, ?_⟩
      rw [max_eq_right (by linarith)]
      simp only [V0]
      have : ρ ≤ g / 4 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * g ^ 2),
        pow_pos hg 3]

theorem core_bound (n ρ K : ℕ) (hK : 2 * K ≤ n) (d : ℕ → ℕ) :
    ∑ r ∈ Ico ρ K, min ((r : ℝ) ^ 2 / 2) (Fsum d ρ r) ≤ Tc * n ^ 3 + n ^ 2 := by
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hKn : 2 * (K : ℝ) ≤ n := by exact_mod_cast hK
  set G : ℕ → ℝ := fun r => min ((r : ℝ) ^ 2 / 2) (Fsum d ρ r) with hGdef
  have hG0 : ∀ r, 0 ≤ G r := fun r => le_min (by positivity) (Fsum_nonneg d ρ r)
  have hGr : ∀ r, G r ≤ (r : ℝ) ^ 2 / 2 := fun r => min_le_left _ _
  have hGF : ∀ r, G r ≤ Fsum d ρ r := fun r => min_le_right _ _
  have hTc : 0 ≤ Tc * (n : ℝ) ^ 3 := by simp only [Tc]; positivity
  show ∑ r ∈ Ico ρ K, G r ≤ _
  rcases Nat.eq_zero_or_pos ρ with hρ0 | hρ1
  · have : ∀ r, G r = 0 := by
      intro r; simp only [hGdef, hρ0, Fsum, range_zero, sum_empty]
      exact min_eq_right (by positivity)
    simp only [this, sum_const_zero]; positivity
  by_cases hρK : ρ + 2 ≤ K
  swap
  · have hcard : (Ico ρ K).card ≤ 1 := by simp; omega
    calc ∑ r ∈ Ico ρ K, G r ≤ ∑ _r ∈ Ico ρ K, (K : ℝ) ^ 2 / 2 := by
          apply sum_le_sum; intro r hr
          simp only [mem_Ico] at hr
          have : (r : ℝ) ≤ K := by exact_mod_cast hr.2.le
          have := hGr r; nlinarith [Nat.cast_nonneg (α := ℝ) r]
      _ = (Ico ρ K).card * ((K : ℝ) ^ 2 / 2) := by simp
      _ ≤ 1 * ((K : ℝ) ^ 2 / 2) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ Tc * n ^ 3 + n ^ 2 := by nlinarith
  -- main case
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  have hρm : ρ + 1 ≤ m := by omega
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hmn : 2 * (m : ℝ) + 2 ≤ n := by push_cast at hKn; linarith
  have hn6 : (6 : ℝ) ≤ n := by
    have : (ρ : ℝ) ≥ 1 := by exact_mod_cast hρ1
    have : (ρ : ℝ) + 1 ≤ m := by exact_mod_cast hρm
    linarith
  set H := G m with hHdef
  have hH0 : 0 ≤ H := hG0 m
  have hHm : H ≤ (m : ℝ) ^ 2 / 2 := hGr m
  have hGH : ∀ r, r ≤ m → G r ≤ H := by
    intro r hr
    exact le_min (le_trans (hGr r) (by
      have : (r : ℝ) ≤ m := by exact_mod_cast hr
      nlinarith [Nat.cast_nonneg (α := ℝ) r]))
      (le_trans (hGF r) (Fsum_mono d ρ hr)) |> fun h => le_trans (le_refl _) (by
        simp only [hHdef, hGdef]
        apply min_le_min _ (Fsum_mono d ρ hr)
        have : (r : ℝ) ≤ m := by exact_mod_cast hr
        nlinarith [Nat.cast_nonneg (α := ℝ) r])
  -- the generic dual bound
  have generic : ∀ t : ℝ, 0 ≤ t → ∀ s : ℕ, ρ + 1 ≤ s → s ≤ m + 1 → t ≤ s →
      ∑ r ∈ Ico ρ (m + 1), G r ≤ 2 * t ^ 2 * ρ + (V t s - V t (max ((ρ + 1 : ℕ) : ℝ) t)
        + (2 * t + 1) / 4) + (H * (m + 1 : ℕ) - H * s - H * t ^ 2 / s) + H := by
    intro t ht s hs1 hs2 hts
    have hdual := dual_count (t ^ 2) (by positivity) d ρ m hρ1 (by omega)
    rw [sum_Ico_succ_top (by omega)]
    have hw : ∀ r ∈ Ico ρ m, G r ≤ (1 - t ^ 2 / ((r : ℝ) * (r + 1))) * G r
        + t ^ 2 / ((r : ℝ) * (r + 1)) * Fsum d ρ r := by
      intro r _
      have : t ^ 2 / ((r : ℝ) * (r + 1)) * G r ≤ t ^ 2 / ((r : ℝ) * (r + 1)) * Fsum d ρ r :=
        mul_le_mul_of_nonneg_left (hGF r) (by positivity)
      nlinarith
    have hwm : G m ≤ (1 - t ^ 2 / (m : ℝ)) * H + t ^ 2 / m * Fsum d ρ m := by
      have : t ^ 2 / (m : ℝ) * G m ≤ t ^ 2 / m * Fsum d ρ m :=
        mul_le_mul_of_nonneg_left (hGF m) (by positivity)
      simp only [hHdef]; nlinarith
    have hsum1 := sum_le_sum hw
    rw [sum_add_distrib] at hsum1
    -- the (1 - w) G part
    set φ : ℕ → ℝ := fun x => if x < s then max 0 (((x : ℝ) ^ 2 - t ^ 2) / 2)
      else H * max 0 (1 - t ^ 2 / (x : ℝ) ^ 2) with hφ
    have hterm : ∀ r ∈ Ico ρ m, (1 - t ^ 2 / ((r : ℝ) * (r + 1))) * G r ≤ φ (r + 1) := by
      intro r hr
      simp only [mem_Ico] at hr
      have h := termG t r (by omega) (G r) H (hG0 r) (hGr r) (hGH r (by omega))
      simp only [hφ]
      split_ifs
      · exact h.1
      · exact h.2
    have hφsum : ∑ r ∈ Ico ρ m, φ (r + 1) = ∑ x ∈ Ico (ρ + 1) s, max 0 (((x : ℝ) ^ 2 - t ^ 2) / 2)
        + ∑ x ∈ Ico s (m + 1), H * max 0 (1 - t ^ 2 / (x : ℝ) ^ 2) := by
      rw [sum_Ico_add' φ ρ m 1, ← sum_Ico_consecutive _ hs1 hs2]
      congr 1
      · apply sum_congr rfl; intro x hx; simp only [mem_Ico] at hx; simp [hφ, hx.2]
      · apply sum_congr rfl; intro x hx; simp only [mem_Ico] at hx
        simp [hφ, not_lt.mpr hx.1]
    have hP := P_sum (ρ + 1) s t ht hs1 hts
    have hQ := Q_sum s (m + 1) t H hH0 (by omega) hts ht hs2
    have hKm : H * t ^ 2 / ((m + 1 : ℕ) : ℝ) ≤ H * t ^ 2 / m := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      push_cast; linarith
    have hsumφ := sum_le_sum hterm
    rw [hφsum] at hsumφ
    have : t ^ 2 / (m : ℝ) * H = H * t ^ 2 / m := by ring
    nlinarith
  -- choose parameters
  set g := Real.sqrt (2 * H) with hg
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have hHg : H = g ^ 2 / 2 := by rw [hg, Real.sq_sqrt (by positivity)]; ring
  have hgm : g ≤ m := by
    rw [hg, show (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hρr : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
  have hρm' : (ρ : ℝ) + 1 ≤ m := by exact_mod_cast hρm
  have hcub := cubic g n hg0 hn0
  rcases le_or_gt g ((ρ : ℝ) + 1) with hC3 | hC3
  · have := generic 0 (le_refl _) (ρ + 1) le_rfl (by omega) (by positivity)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      zero_div, sub_zero, zero_add] at this
    rw [max_eq_left (by positivity)] at this
    have hK' : ((m + 1 : ℕ) : ℝ) - ((ρ + 1 : ℕ) : ℝ) ≤ n / 2 - g := by push_cast; linarith
    have hH' : H * (((m + 1 : ℕ) : ℝ) - ((ρ + 1 : ℕ) : ℝ)) ≤ g ^ 2 / 2 * (n / 2 - g) := by
      rw [hHg]; exact mul_le_mul_of_nonneg_left hK' (by positivity)
    have hgcube : 0 ≤ g ^ 3 := by positivity
    nlinarith
  · have hgpos : 0 < g := by linarith
    obtain ⟨t, ht0, htg, hBc⟩ := Bc_le ρ g n (by positivity) hgpos
    set s := ⌈g⌉₊ with hs
    have hgs : g ≤ s := Nat.le_ceil g
    have hsg : (s : ℝ) < g + 1 := Nat.ceil_lt_add_one hg0
    have hs1 : ρ + 1 ≤ s := by
      have : ((ρ + 1 : ℕ) : ℝ) < s := by push_cast; linarith
      exact_mod_cast this.le
    have hs2 : s ≤ m + 1 := by
      have : s ≤ m := Nat.ceil_le.mpr hgm
      omega
    have hgen := generic t ht0 s hs1 hs2 (le_trans htg hgs)
    have hVh := V_high t g s ht0 htg hgs hsg.le
    have hVl := V_low t (max (ρ : ℝ) t) (max ((ρ + 1 : ℕ) : ℝ) t) ht0 (le_max_right _ _)
      (by push_cast; exact max_le_max (by linarith) le_rfl)
    have hspos : (0 : ℝ) < s := by linarith
    have hHs : -(H * t ^ 2 / s) ≤ -(g * t ^ 2 / 2) + t ^ 2 / 2 := by
      rw [hHg]
      have h1 : g ^ 2 / 2 * t ^ 2 / s ≥ g ^ 2 / 2 * t ^ 2 / (g + 1) := by
        apply div_le_div_of_nonneg_left (by positivity) hspos hsg.le
      have h2 : g ^ 2 / 2 * t ^ 2 / (g + 1) ≥ g * t ^ 2 / 2 - t ^ 2 / 2 := by
        rw [ge_iff_le, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg t]
      linarith
    have hHK : H * ((m + 1 : ℕ) : ℝ) - H * s ≤ g ^ 2 / 2 * (n / 2 - g) := by
      rw [hHg, ← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      push_cast; linarith
    have hmax : max ((ρ + 1 : ℕ) : ℝ) t ≤ n / 2 := by
      push_cast; apply max_le <;> linarith
    have hmax0 : 0 ≤ max ((ρ + 1 : ℕ) : ℝ) t := le_trans ht0 (le_max_right _ _)
    have hsn : (s : ℝ) ≤ n / 2 := by
      have : (s : ℝ) ≤ m + 1 := by exact_mod_cast hs2
      linarith
    have hn2 : (0 : ℝ) ≤ n / 2 := by linarith
    have hm2 : max ((ρ + 1 : ℕ) : ℝ) t ^ 2 ≤ (n / 2) ^ 2 := pow_le_pow_left₀ hmax0 hmax 2
    have hs2' : (s : ℝ) ^ 2 ≤ (n / 2) ^ 2 := pow_le_pow_left₀ hspos.le hsn 2
    have ht2 : t ^ 2 ≤ (n / 2) ^ 2 := pow_le_pow_left₀ ht0 (by linarith) 2
    have hmm : (m : ℝ) ^ 2 ≤ (n / 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h6n : 6 * (n : ℝ) ≤ n ^ 2 := by
      calc 6 * (n : ℝ) ≤ n * n := mul_le_mul_of_nonneg_right hn6 hn0
        _ = n ^ 2 := by ring
    have hsq : (n / 2 : ℝ) ^ 2 = n ^ 2 / 4 := by ring
    rw [hsq] at hm2 hs2' ht2 hmm
    linarith only [hgen, hVh, hVl, hHK, hHs, hBc, hcub, hm2, hs2', ht2, hmm, h6n, hHm, hsn, htg,
      hgm, hmn, hspos, ht0, hH0]

end CernyShitovFC

namespace CernyShitovFC

open Finset

lemma tail_cubic (n K : ℕ) (hn : 2 ≤ n) (hK : n ≤ 2 * K + 1) :
    ((n - 1 : ℕ) : ℝ) * ((n - 1 : ℕ) + 1) * ((n - 1 : ℕ) + 2) / 6
      - (K : ℝ) * (K + 1) * (K + 2) / 6 ≤ 7 / 48 * (n : ℝ) ^ 3 := by
  have h1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [h1]
  have hK' : ((n : ℝ) - 1) / 2 ≤ K := by
    have : (n : ℝ) ≤ 2 * K + 1 := by exact_mod_cast hK
    linarith
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set y := ((n : ℝ) - 1) / 2
  have hy0 : 0 ≤ y := by simp only [y]; linarith
  have hQ : y * (y + 1) * (y + 2) ≤ (K : ℝ) * (K + 1) * (K + 2) := by
    apply mul_le_mul (mul_le_mul hK' (by linarith) (by positivity) (by positivity))
      (by linarith) (by positivity) (by positivity)
  have : (n : ℝ) - 1 = 2 * y := by simp only [y]; ring
  rw [this] at ⊢
  have hn2 : (n : ℝ) = 2 * y + 1 := by linarith
  rw [hn2]
  nlinarith

theorem seq_bound (n : ℕ) (hn : 2 ≤ n) (lam : ℕ → ℕ) (h0 : lam 0 = 0)
    (hmono : ∀ i, i + 2 ≤ n → lam i ≤ lam (i + 1))
    (hF1 : ∀ r, r + 2 ≤ n → lam (r + 1) ≤ lam r + (r + 1) * (r + 2) / 2)
    (hF2 : ∀ r τ, 1 ≤ r → 2 * r + 2 ≤ n → τ + 1 ≤ n →
      (τ + 1 = n ∨ lam τ + 2 * r < lam (τ + 1)) → lam (r + 1) ≤ lam r + lam τ + 2 * r) :
    (lam (n - 1) : ℝ) ≤ (7 / 48 + Tc) * (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 := by
  classical
  set δ : ℕ → ℕ := fun j => lam (j + 1) - lam j with hδ
  have hstep : ∀ j, j + 2 ≤ n → lam (j + 1) = lam j + δ j := by
    intro j hj; have := hmono j hj; simp only [hδ]; omega
  have hsum : ∀ a b, a ≤ b → b + 1 ≤ n → lam b = lam a + ∑ j ∈ Ico a b, δ j := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; simp
    | succ b hab ih =>
      intro hb
      rw [sum_Ico_succ_top hab, hstep b (by omega), ih (by omega)]
      ring
  have hP : ∃ j, j + 1 = n ∨ n < δ j := ⟨n - 1, Or.inl (by omega)⟩
  set ρ := Nat.find hP with hρdef
  have hρspec : ρ + 1 = n ∨ n < δ ρ := Nat.find_spec hP
  have hρle : ρ ≤ n - 1 := Nat.find_min' hP (Or.inl (by omega))
  have hbefore : ∀ j < ρ, δ j ≤ n := by
    intro j hj
    have := Nat.find_min hP hj
    simp only [not_or, not_lt] at this
    exact this.2
  have hlamρ : (lam ρ : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h := hsum 0 ρ (Nat.zero_le _) (by omega)
    rw [h0, zero_add] at h
    have : lam ρ ≤ ρ * n := by
      rw [h]
      calc ∑ j ∈ Ico 0 ρ, δ j ≤ ∑ _j ∈ Ico 0 ρ, n :=
            sum_le_sum fun j hj => hbefore j (mem_Ico.mp hj).2
        _ = ρ * n := by simp
    have h2 : ρ * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    have : (lam ρ : ℝ) ≤ n * n := by exact_mod_cast le_trans this h2
    nlinarith
  -- per-step bounds
  have hA : ∀ r, r + 2 ≤ n → (δ r : ℝ) ≤ ((r : ℝ) + 1) * (r + 2) / 2 := by
    intro r hr
    have h1 := hF1 r hr
    have h2 : δ r ≤ (r + 1) * (r + 2) / 2 := by simp only [hδ]; omega
    have h3 : (((r + 1) * (r + 2) / 2 : ℕ) : ℝ) ≤ (((r + 1) * (r + 2) : ℕ) : ℝ) / 2 :=
      Nat.cast_div_le
    have : (δ r : ℝ) ≤ (((r + 1) * (r + 2) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    linarith
  have hB : ∀ r, ρ ≤ r → 1 ≤ r → 2 * r + 2 ≤ n → (δ r : ℝ) ≤ Fsum δ ρ r + 2 * r := by
    intro r hρr hr1 hrn
    have hτ : ∃ j, j + 1 = n ∨ 2 * r < δ j := ⟨n - 1, Or.inl (by omega)⟩
    set τ := Nat.find hτ with hτdef
    have hτspec : τ + 1 = n ∨ 2 * r < δ τ := Nat.find_spec hτ
    have hτρ : τ ≤ ρ := by
      apply Nat.find_min' hτ
      rcases hρspec with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hgap : τ + 1 = n ∨ lam τ + 2 * r < lam (τ + 1) := by
      rcases hτspec with h | h
      · exact Or.inl h
      · by_cases hτn : τ + 1 = n
        · exact Or.inl hτn
        · right; rw [hstep τ (by omega)]; omega
    have hF := hF2 r τ hr1 hrn (by omega) hgap
    have hd : δ r ≤ lam τ + 2 * r := by simp only [hδ]; omega
    have hlτ : lam τ = ∑ j ∈ range τ, δ j := by
      rw [hsum 0 τ (Nat.zero_le _) (by omega), h0, zero_add, range_eq_Ico]
    have hle : (lam τ : ℝ) ≤ Fsum δ ρ r := by
      rw [hlτ, Fsum]
      push_cast
      calc ∑ j ∈ range τ, (δ j : ℝ) = ∑ j ∈ range τ, if δ j ≤ 2 * r then (δ j : ℝ) else 0 := by
            apply sum_congr rfl
            intro j hj
            have := Nat.find_min hτ (mem_range.mp hj)
            simp only [not_or, not_lt] at this
            simp [this.2]
        _ ≤ ∑ j ∈ range ρ, if δ j ≤ 2 * r then (δ j : ℝ) else 0 := by
            apply sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hτρ)
            intro j _ _; split_ifs <;> positivity
    have : (δ r : ℝ) ≤ lam τ + 2 * r := by exact_mod_cast hd
    linarith
  set K := n / 2 with hK
  have hKn : 2 * K ≤ n := Nat.mul_div_le n 2
  have hKn' : n ≤ 2 * K + 1 := by omega
  have hmid : ∀ r ∈ Ico ρ K, (δ r : ℝ) ≤ min ((r : ℝ) ^ 2 / 2) (Fsum δ ρ r) + (2 * r + 1) := by
    intro r hr
    simp only [mem_Ico] at hr
    have ha := hA r (by omega)
    have hF0 := Fsum_nonneg δ ρ r
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, mul_zero, zero_add] at ha ⊢
      rw [min_eq_left hF0]; linarith
    · have hb := hB r hr.1 h (by omega)
      rcases le_total ((r : ℝ) ^ 2 / 2) (Fsum δ ρ r) with hm | hm
      · rw [min_eq_left hm]; nlinarith
      · rw [min_eq_right hm]; linarith
  have hsplit : ρ ≤ max ρ K ∧ max ρ K ≤ n - 1 := ⟨le_max_left _ _, max_le hρle (by omega)⟩
  have hIco : Ico ρ (max ρ K) = Ico ρ K := by
    rcases le_total ρ K with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, Ico_self, Ico_eq_empty_of_le h]
  have htot := hsum ρ (n - 1) hρle (by omega)
  rw [← sum_Ico_consecutive _ hsplit.1 hsplit.2, hIco] at htot
  have hcast : (lam (n - 1) : ℝ) = lam ρ + ∑ r ∈ Ico ρ K, (δ r : ℝ)
      + ∑ r ∈ Ico (max ρ K) (n - 1), (δ r : ℝ) := by
    rw [htot]; push_cast; ring
  have hmidsum : ∑ r ∈ Ico ρ K, (δ r : ℝ) ≤ Tc * n ^ 3 + n ^ 2 + (n : ℝ) ^ 2 := by
    calc ∑ r ∈ Ico ρ K, (δ r : ℝ)
        ≤ ∑ r ∈ Ico ρ K, (min ((r : ℝ) ^ 2 / 2) (Fsum δ ρ r) + (2 * r + 1)) := sum_le_sum hmid
      _ = ∑ r ∈ Ico ρ K, min ((r : ℝ) ^ 2 / 2) (Fsum δ ρ r) + ∑ r ∈ Ico ρ K, (2 * (r : ℝ) + 1) :=
          sum_add_distrib
      _ ≤ (Tc * n ^ 3 + n ^ 2) + (n : ℝ) ^ 2 := by
          apply add_le_add (core_bound n ρ K hKn δ)
          calc ∑ r ∈ Ico ρ K, (2 * (r : ℝ) + 1) ≤ ∑ _r ∈ Ico ρ K, (n : ℝ) := by
                apply sum_le_sum; intro r hr; simp only [mem_Ico] at hr
                have : (2 * r + 1 : ℝ) ≤ n := by
                  have : 2 * r + 1 ≤ n := by omega
                  exact_mod_cast this
                exact this
            _ = (Ico ρ K).card * (n : ℝ) := by simp
            _ ≤ (n : ℝ) * n := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                have : (Ico ρ K).card ≤ n := by simp; omega
                exact_mod_cast this
            _ = (n : ℝ) ^ 2 := by ring
  have htail : ∑ r ∈ Ico (max ρ K) (n - 1), (δ r : ℝ) ≤ 7 / 48 * (n : ℝ) ^ 3 := by
    have h1 := tele (fun r => (δ r : ℝ)) (fun x : ℝ => x * (x + 1) * (x + 2) / 6)
      (max ρ K) (n - 1) hsplit.2 (by
        intro x _ hx
        have := hA x (by omega)
        show (δ x : ℝ) ≤ ((x : ℝ) + 1) * ((x : ℝ) + 1 + 1) * ((x : ℝ) + 1 + 2) / 6
          - (x : ℝ) * ((x : ℝ) + 1) * ((x : ℝ) + 2) / 6
        nlinarith)
    have h2 : (K : ℝ) * (K + 1) * (K + 2) / 6
        ≤ ((max ρ K : ℕ) : ℝ) * (((max ρ K : ℕ) : ℝ) + 1) * (((max ρ K : ℕ) : ℝ) + 2) / 6 := by
      have : (K : ℝ) ≤ ((max ρ K : ℕ) : ℝ) := by exact_mod_cast le_max_right ρ K
      have hK0 : (0 : ℝ) ≤ K := by positivity
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply mul_le_mul (mul_le_mul this (by linarith) (by positivity) (by positivity))
        (by linarith) (by positivity) (by positivity)
    have h3 := tail_cubic n K hn hKn'
    linarith
  rw [hcast]
  have hTc : 0 ≤ Tc := by simp only [Tc]; norm_num
  nlinarith

end CernyShitovFC

namespace CernyShitovFC

open Finset

/-- the explicit error term -/
lemma error_isLittleO : (fun x : ℝ => 3 * x ^ 2) =o[Filter.atTop] (fun x : ℝ => x ^ 3) :=
  (Asymptotics.isLittleO_pow_pow_atTop_of_lt (by norm_num : 2 < 3)).const_mul_left 3

theorem main_bound {α : Type*} {σ : Type*} [Fintype σ] (M : DFA α σ) (hM : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      (w.length : ℝ) ≤ (7 / 48 + 2 * 15625 / 1597536) * (Fintype.card σ : ℝ) ^ 3
        + 3 * (Fintype.card σ : ℝ) ^ 2 := by
  classical
  obtain ⟨w, hw, hwl⟩ := lam_sync M hM
  refine ⟨w, hw, ?_⟩
  rw [hwl]
  have hne : Nonempty σ := by
    obtain ⟨z, p, _⟩ := hM; exact ⟨p⟩
  have hpos : 0 < Fintype.card σ := Fintype.card_pos
  rcases Nat.lt_or_ge (Fintype.card σ) 2 with h1 | h2
  · have : Fintype.card σ - 1 = 0 := by omega
    rw [this, lam_zero]
    simp only [CharP.cast_eq_zero]
    positivity
  · have := seq_bound (Fintype.card σ) h2 (lam M) (lam_zero M)
      (fun i hi => lam_mono M hM hi) (fun r hr => lam_F1 M hM hr)
      (fun r τ hr1 hrn hτ hgap => lam_F2 M hM hr1 hrn hτ hgap)
    simpa [Tc] using this

end CernyShitovFC

namespace CernyConjecture

open Filter

set_option linter.unusedVariables false in
/-- **Shitov's bound (2019)**: Every synchronizing DFA with $n$ states admits a synchronizing
word of length at most $\left(\frac{7}{48} + \frac{2 \cdot 15625}{1597536}\right) n^3 + o(n^3)$,
where the $o(n^3)$ term is uniform over all alphabets. This is the best known upper bound
towards the Černý conjecture.
-/
theorem shitov_upper_bound :
    ∃ f : ℝ → ℝ, f =o[atTop] (fun n : ℝ => n ^ 3) ∧
    ∀ {α : Type*} {σ : Type*} [Fintype σ] (M : DFA α σ) (hM : M.IsSynchronizing) ,
    ∃ w : List α, M.IsSynchronizingWord w ∧
    (w.length : ℝ) ≤ (7 / 48 + 2 * 15625 / 1597536) * (Fintype.card σ : ℝ) ^ 3
      + f (Fintype.card σ : ℝ) := by
  exact ⟨fun x => 3 * x ^ 2, CernyShitovFC.error_isLittleO,
    fun M hM => CernyShitovFC.main_bound M hM⟩

end CernyConjecture

