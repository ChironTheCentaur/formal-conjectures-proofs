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
# Ohba's conjecture (Noel, Reed and Wu 2015)

Statement verbatim from `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/Wikipedia/OhbaConjecture.lean`: every graph on at most `2χ(G) + 1` vertices is
`χ(G)`-choosable.

The proof follows Noel, Reed and Wu, *A proof of a conjecture of Ohba*, J. Graph Theory 79 (2015)
(arXiv:1211.1999), written here from scratch on finite vertex sets with part labels. One step is
restructured: their Lemma 3.1 (a sorted three-phase greedy colouring) is replaced by an extremal
choice of the second phase, which needs only that every part coloured there has at least two
uncoloured vertices.

Set-up: `S : Finset V` is the vertex set, `p : V → ℕ` labels the parts of a complete multipartite
graph, `L : V → Finset ℕ` are the lists. `Good p L S` says there is a colouring from the lists in
which vertices of different parts get different colours.
-/

@[expose] public section

open Finset

namespace OhbaFC

variable {V : Type*} [DecidableEq V]

/-- An acceptable colouring of the complete multipartite graph on `S` with parts `p`. -/
def Good (p : V → ℕ) (L : V → Finset ℕ) (S : Finset V) : Prop :=
  ∃ c : V → ℕ, (∀ v ∈ S, c v ∈ L v) ∧ ∀ u ∈ S, ∀ v ∈ S, p u ≠ p v → c u ≠ c v

/-- Ohba's statement for vertex sets of size at most `n` with at most `k` parts. -/
def OhbaLE (V : Type*) [DecidableEq V] (n : ℕ) : Prop :=
  ∀ (S : Finset V) (p : V → ℕ) (L : V → Finset ℕ) (k : ℕ), S.card ≤ n →
    (S.image p).card ≤ k → S.card ≤ 2 * k + 1 → (∀ v ∈ S, k ≤ (L v).card) → Good p L S

/-! ### Hall's theorem for finset-indexed families -/

/-- Hall's marriage theorem, indexed by a finset. -/
theorem hall_finset {α β : Type*} [DecidableEq α] [DecidableEq β] [hb : Nonempty β] (D : Finset α)
    (t : α → Finset β) (h : ∀ s ⊆ D, s.card ≤ (s.biUnion t).card) :
    ∃ f : α → β, Set.InjOn f D ∧ ∀ x ∈ D, f x ∈ t x := by
  classical
  have key : ∀ s : Finset D, s.card ≤ (s.biUnion fun x => t x).card := by
    intro s
    have h1 := h (s.map (Function.Embedding.subtype _)) (by
      intro x hx
      simp only [mem_map, Function.Embedding.coe_subtype] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact y.2)
    rw [card_map] at h1
    refine h1.trans (le_of_eq ?_)
    congr 1
    ext b
    simp
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 key
  refine ⟨fun x => if hx : x ∈ D then f ⟨x, hx⟩ else Classical.choice hb, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [dite_eq_left (show x ∈ D from hx), dite_eq_left (show y ∈ D from hy)] at hxy
    exact congrArg Subtype.val (hf hxy)
  · intro x hx
    simp only [dite_eq_left hx]
    exact hft ⟨x, hx⟩

/-- Distinct representatives when every list is at least as long as the index set. -/
theorem exists_injOn_choice {α : Type*} [DecidableEq α] (S : Finset α) (L : α → Finset ℕ)
    (h : ∀ v ∈ S, S.card ≤ (L v).card) :
    ∃ c : α → ℕ, (∀ v ∈ S, c v ∈ L v) ∧ Set.InjOn c S := by
  obtain ⟨f, hf, hfL⟩ := hall_finset S L fun s hs => by
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    exact (card_le_card hs).trans
      ((h x (hs hx)).trans (card_le_card (subset_biUnion_of_mem _ hx)))
  exact ⟨f, hfL, hf⟩

omit [DecidableEq V] in
/-- An injective colouring is proper. -/
theorem good_of_injOn {p : V → ℕ} {L : V → Finset ℕ} {S : Finset V} (c : V → ℕ)
    (hc : ∀ v ∈ S, c v ∈ L v) (hinj : Set.InjOn c S) : Good p L S :=
  ⟨c, hc, fun u hu v hv hp he => hp (by rw [hinj hu hv he])⟩

omit [DecidableEq V] in
/-- Good colourings are inherited by coarser partitions. -/
theorem Good.mono {p p' : V → ℕ} {L : V → Finset ℕ} {S : Finset V} (h : Good p' L S)
    (hpp : ∀ u ∈ S, ∀ v ∈ S, p u ≠ p v → p' u ≠ p' v) : Good p L S := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, hc, fun u hu v hv h => hp u hu v hv (hpp u hu v hv h)⟩

/-- A partition with fewer than `k ≤ |S|` parts can be refined to exactly `k` parts. -/
theorem exists_refine (S : Finset V) (k : ℕ) (hkS : k ≤ S.card) :
    ∀ (m : ℕ) (p : V → ℕ), (S.image p).card + m = k →
      ∃ p' : V → ℕ, (S.image p').card = k ∧ ∀ u ∈ S, ∀ v ∈ S, p u ≠ p v → p' u ≠ p' v := by
  intro m
  induction m with
  | zero => intro p hp; exact ⟨p, by simpa using hp, fun _ _ _ _ h => h⟩
  | succ m ih =>
    intro p hp
    have hlt : (S.image p).card < S.card := by omega
    obtain ⟨x, hx, y, hy, hxy, hpxy⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to hlt (f := p) (fun a ha => mem_image_of_mem p ha)
    set M := (S.image p).sup id + 1 with hM
    have hMn : M ∉ S.image p := by
      intro hm
      have := le_sup (f := id) hm
      simp only [id] at this
      omega
    set q := Function.update p x M with hq
    have himg : S.image q = insert M (S.image p) := by
      ext a
      simp only [mem_image, mem_insert, hq]
      constructor
      · rintro ⟨v, hv, rfl⟩
        by_cases hvx : v = x
        · subst hvx; left; simp
        · right; exact ⟨v, hv, by simp [hvx]⟩
      · rintro (rfl | ⟨v, hv, rfl⟩)
        · exact ⟨x, hx, by simp⟩
        · by_cases hvx : v = x
          · subst hvx
            exact ⟨y, hy, by simp [Ne.symm hxy, hpxy]⟩
          · exact ⟨v, hv, by simp [hvx]⟩
    have hcard : (S.image q).card + m = k := by
      rw [himg, card_insert_of_notMem hMn]; omega
    obtain ⟨p', hp'k, hp'⟩ := ih q hcard
    refine ⟨p', hp'k, fun u hu v hv huv => hp' u hu v hv ?_⟩
    simp only [hq, Function.update_apply]
    have hpu : p u ∈ S.image p := mem_image_of_mem p hu
    have hpv : p v ∈ S.image p := mem_image_of_mem p hv
    split_ifs with h1 h2 h2
    · subst h1; subst h2; exact absurd rfl huv
    · intro h; exact hMn (h ▸ hpv)
    · intro h; exact hMn (h ▸ hpu)
    · exact huv

/-- Using the induction hypothesis: colour a nonempty `A ⊆ S` by `g`, then the rest by
minimality (NRW (1.1)-(1.3)). -/
theorem good_of_extend {n : ℕ} (IH : OhbaLE V n) {S A : Finset V} {p : V → ℕ}
    {L : V → Finset ℕ} {k ℓ : ℕ} (g : V → ℕ) (hA : A ⊆ S) (hAne : A.Nonempty)
    (hS : S.card ≤ n + 1) (hgL : ∀ v ∈ A, g v ∈ L v)
    (hgp : ∀ u ∈ A, ∀ v ∈ A, p u ≠ p v → g u ≠ g v)
    (h1 : (S \ A).card ≤ 2 * (k - ℓ) + 1) (h2 : ((S \ A).image p).card ≤ k - ℓ)
    (h3 : ∀ v ∈ S \ A, k - ℓ ≤ (L v \ A.image g).card) : Good p L S := by
  have hlt : (S \ A).card ≤ n := by
    have := card_sdiff_add_card_inter S A
    rw [inter_eq_right.2 hA] at this
    have := hAne.card_pos
    omega
  obtain ⟨c, hc, hcp⟩ := IH (S \ A) p (fun v => L v \ A.image g) (k - ℓ) hlt h2 h1 h3
  refine ⟨fun v => if v ∈ A then g v else c v, ?_, ?_⟩
  · intro v hv
    by_cases hvA : v ∈ A
    · simp [hvA, hgL v hvA]
    · simp only [hvA, ite_false]
      exact (mem_sdiff.1 (hc v (mem_sdiff.2 ⟨hv, hvA⟩))).1
  · intro u hu v hv huv
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;> simp only [huA, hvA, ite_true, ite_false]
    · exact hgp u huA v hvA huv
    · intro h
      have := hc v (mem_sdiff.2 ⟨hv, hvA⟩)
      exact (mem_sdiff.1 this).2 (mem_image.2 ⟨u, huA, h⟩)
    · intro h
      have := hc u (mem_sdiff.2 ⟨hu, huA⟩)
      exact (mem_sdiff.1 this).2 (mem_image.2 ⟨v, hvA, h.symm⟩)
    · exact hcp u (mem_sdiff.2 ⟨hu, huA⟩) v (mem_sdiff.2 ⟨hv, hvA⟩) huv

/-- A counterexample to Ohba's statement on `S` (with exactly `k` parts) that is minimal: Ohba
holds for every vertex set of size at most `n` and `|S| ≤ n + 1`. -/
structure Bad (n : ℕ) (S : Finset V) (p : V → ℕ) (L : V → Finset ℕ) (k : ℕ) : Prop where
  ih : OhbaLE V n
  card_le : S.card ≤ n + 1
  parts : (S.image p).card = k
  small : S.card ≤ 2 * k + 1
  lists : ∀ v ∈ S, k ≤ (L v).card
  bad : ¬ Good p L S

namespace Bad

variable {n : ℕ} {S : Finset V} {p : V → ℕ} {L : V → Finset ℕ} {k : ℕ}

theorem nonempty (H : Bad n S p L k) : S.Nonempty := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · exact (H.bad ⟨fun _ => 0, by simp, by simp⟩).elim
  · exact h

theorem k_pos (H : Bad n S p L k) : 0 < k := by
  obtain ⟨x, hx⟩ := H.nonempty
  rw [← H.parts]
  exact card_pos.2 ⟨p x, mem_image_of_mem p hx⟩

/-- **NRW Lemma 1.5.** A part with two vertices has no common colour. -/
theorem no_common (H : Bad n S p L k) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hp : p x = p y) (a : ℕ) : ¬ ∀ v ∈ S, p v = p x → a ∈ L v := by
  intro ha
  set A := S.filter (fun v => p v = p x) with hA
  have hxA : x ∈ A := by simp [hA, hx]
  have hyA : y ∈ A := by simp [hA, hy, hp]
  have hk := H.k_pos
  have hAcard : 2 ≤ A.card := by
    have : ({x, y} : Finset V) ⊆ A := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have h2 := card_le_card this
    rwa [card_pair hxy] at h2
  have hAS : A ⊆ S := filter_subset _ _
  have hsd : (S \ A).card + A.card = S.card := card_sdiff_add_card_eq_card hAS
  refine H.bad (good_of_extend (ℓ := 1) (k := k) H.ih (fun _ => a) hAS ⟨x, hxA⟩ H.card_le
    (fun v hv => ha v (hAS hv) (mem_filter.1 hv).2) (fun u hu v hv h => ?_) ?_ ?_ ?_)
  · exact (h (by rw [(mem_filter.1 hu).2, (mem_filter.1 hv).2])).elim
  · have := H.small; omega
  · have hsub : (S \ A).image p ⊆ (S.image p).erase (p x) := by
      intro b hb
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hb
      rw [mem_sdiff] at hv
      refine mem_erase.2 ⟨fun h => hv.2 (mem_filter.2 ⟨hv.1, h⟩), mem_image_of_mem p hv.1⟩
    refine (card_le_card hsub).trans ?_
    rw [card_erase_of_mem (mem_image_of_mem p hx), H.parts]
  · intro v hv
    have himg : A.image (fun _ => a) = {a} := by
      ext b; simp only [mem_image, mem_singleton]
      exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨x, hxA, h.symm⟩⟩
    rw [himg]
    have := H.lists v (mem_sdiff.1 hv).1
    have := card_sdiff_add_card_inter (L v) {a}
    have : (L v ∩ {a}).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
    omega

/-- **NRW Proposition 1.7.** There is an injection `h` from the colours into the vertices with
`c ∈ L (h c)`. -/
theorem exists_colour_matching (H : Bad n S p L k) :
    ∃ h : ℕ → V, (∀ c ∈ S.biUnion L, h c ∈ S ∧ c ∈ L (h c)) ∧ Set.InjOn h (S.biUnion L) := by
  set C := S.biUnion L with hC
  have hV : Nonempty V := ⟨H.nonempty.choose⟩
  set t : ℕ → Finset V := fun c => S.filter (fun v => c ∈ L v) with ht
  suffices hall : ∀ s ⊆ C, s.card ≤ (s.biUnion t).card by
    obtain ⟨h, hinj, hh⟩ := hall_finset C t hall
    exact ⟨h, fun c hc => by simpa [ht] using hh c hc, hinj⟩
  by_contra hcon
  push Not at hcon
  -- a minimal violator
  obtain ⟨T, hT, hTmin⟩ :=
    (C.powerset.filter (fun s => (s.biUnion t).card < s.card)).exists_min_image
    card (by
      obtain ⟨s, hs, hs'⟩ := hcon
      exact ⟨s, mem_filter.2 ⟨mem_powerset.2 hs, hs'⟩⟩)
  rw [mem_filter, mem_powerset] at hT
  obtain ⟨hTC, hTlt⟩ := hT
  have hTne : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with rfl | h
    · simp at hTlt
    · exact h
  obtain ⟨c, hcT⟩ := hTne
  set T' := T.erase c with hT'
  have hT'card : T'.card + 1 = T.card := card_erase_add_one hcT
  have hT'hall : ∀ s ⊆ T', s.card ≤ (s.biUnion t).card := by
    intro s hs
    by_contra hlt
    push Not at hlt
    have := hTmin s (mem_filter.2 ⟨mem_powerset.2 ((hs.trans (erase_subset _ _)).trans hTC), hlt⟩)
    have := card_le_card hs
    omega
  obtain ⟨m, hminj, hm⟩ := hall_finset T' t hT'hall
  set A := T'.biUnion t with hA
  have hAT : A ⊆ T.biUnion t := biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  have hAcard : T'.card ≤ A.card := hT'hall T' subset_rfl
  have hAcard' : A.card ≤ T'.card := by
    have := card_le_card hAT; omega
  -- `m` maps `T'` onto `A`
  have hmA : ∀ x ∈ T', m x ∈ A := fun x hx => mem_biUnion.2 ⟨x, hx, hm x hx⟩
  have himg : T'.image m = A := by
    apply eq_of_subset_of_card_le
    · intro v hv; obtain ⟨x, hx, rfl⟩ := mem_image.1 hv; exact hmA x hx
    · rw [card_image_of_injOn hminj]; omega
  have hApos : 0 < A.card := by
    have : 0 < (T.biUnion t).card ∨ True := Or.inr trivial
    have h1 : 0 < T'.card := by
      have hTt : (T.biUnion t).Nonempty := by
        have hcC := hTC hcT
        rw [hC, mem_biUnion] at hcC
        obtain ⟨v, hv, hcv⟩ := hcC
        exact ⟨v, mem_biUnion.2 ⟨c, hcT, mem_filter.2 ⟨hv, hcv⟩⟩⟩
      have := hTt.card_pos
      omega
    omega
  -- colour `A` by the inverse of `m`
  have hinv : ∀ v ∈ A, ∃ x ∈ T', m x = v := fun v hv => by
    rw [← himg] at hv; simpa using hv
  choose! g hgT hgm using hinv
  have hAS : A ⊆ S := by
    intro v hv
    obtain ⟨x, -, hx⟩ := mem_biUnion.1 hv
    exact (mem_filter.1 hx).1
  refine H.bad (good_of_extend (ℓ := 0) (k := k) H.ih g hAS (card_pos.1 hApos) H.card_le
    (fun v hv => ?_) (fun u hu v hv _ h => ?_) ?_ ?_ ?_)
  · have := hm (g v) (hgT v hv)
    rw [hgm v hv] at this
    exact (mem_filter.1 this).2
  · have := congrArg m h
    rw [hgm u hu, hgm v hv] at this
    exact ‹p u ≠ p v› (by rw [this])
  · have := H.small
    have := card_le_card (sdiff_subset (s := S) (t := A))
    omega
  · rw [Nat.sub_zero, ← H.parts]
    exact card_le_card (image_subset_image sdiff_subset)
  · intro v hv
    rw [mem_sdiff] at hv
    have hdisj : L v ∩ A.image g = ∅ := by
      ext a
      simp only [mem_inter, mem_image, notMem_empty, iff_false, not_and, not_exists]
      intro ha w hw hgw
      apply hv.2
      exact mem_biUnion.2 ⟨g w, hgT w hw, mem_filter.2 ⟨hv.1, hgw ▸ ha⟩⟩
    rw [Nat.sub_zero, Finset.sdiff_eq_self_iff_disjoint.2 (disjoint_iff_inter_eq_empty.2 hdisj)]
    exact H.lists v hv.1

/-- **NRW Corollary 1.9.** Fewer colours than vertices. -/
theorem card_cols_lt (H : Bad n S p L k) : (S.biUnion L).card < S.card := by
  obtain ⟨h, hh, hinj⟩ := H.exists_colour_matching
  by_contra hle
  push Not at hle
  have himg : (S.biUnion L).image h = S := by
    refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · obtain ⟨c, hc, rfl⟩ := mem_image.1 hv; exact (hh c hc).1
    · rw [card_image_of_injOn hinj]; exact hle
  have : ∀ v ∈ S, ∃ c ∈ S.biUnion L, h c = v := fun v hv => by
    rw [← himg] at hv; simpa using hv
  choose! c hcC hch using this
  refine H.bad (good_of_injOn c (fun v hv => ?_) ?_)
  · have := (hh (c v) (hcC v hv)).2; rwa [hch v hv] at this
  · intro u hu v hv huv; rw [← hch u hu, ← hch v hv, huv]

omit [DecidableEq V] in
theorem lists_sub (v : V) (hv : v ∈ S) : L v ⊆ S.biUnion L := subset_biUnion_of_mem L hv

/-- **NRW Corollary 1.10.** Two disjoint lists cover all colours, and there are `2k` colours. -/
theorem disjoint_lists (H : Bad n S p L k) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (hd : Disjoint (L u) (L v)) :
    (S.biUnion L).card = 2 * k ∧ L u ∪ L v = S.biUnion L := by
  have h1 : 2 * k ≤ (L u ∪ L v).card := by
    rw [card_union_of_disjoint hd]; have := H.lists u hu; have := H.lists v hv; omega
  have hsub : L u ∪ L v ⊆ S.biUnion L := union_subset (lists_sub u hu) (lists_sub v hv)
  have h2 := card_le_card hsub
  have h3 := H.card_cols_lt
  have h4 := H.small
  refine ⟨by omega, eq_of_subset_of_card_le hsub (by omega)⟩

/-- The two lists of a part of size two are disjoint. -/
theorem disjoint_of_pair (H : Bad n S p L k) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hp : p x = p y) (h2 : (S.filter (fun v => p v = p x)).card = 2) :
    Disjoint (L x) (L y) := by
  rw [disjoint_left]
  intro a hax hay
  refine H.no_common hx hy hxy hp a fun v hv hpv => ?_
  have hsub : ({x, y} : Finset V) ⊆ S.filter (fun v => p v = p x) := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · simp [hx]
    · simp [hy, hp]
  have heq := eq_of_subset_of_card_le hsub (by rw [h2, card_pair hxy])
  have hvF : v ∈ S.filter (fun v => p v = p x) := mem_filter.2 ⟨hv, hpv⟩
  rw [← heq] at hvF
  simp only [mem_insert, mem_singleton] at hvF
  rcases hvF with rfl | rfl <;> assumption

end Bad

/-- The singletons: vertices alone in their part. -/
def sing (p : V → ℕ) (S : Finset V) : Finset V :=
  S.filter (fun x => ∀ y ∈ S, p y = p x → y = x)

omit [DecidableEq V] in
/-- Every fibre has at least `m` vertices ⇒ `m · #parts ≤ |S|`. -/
theorem mul_parts_le (p : V → ℕ) (S : Finset V) (m : ℕ)
    (h : ∀ b ∈ S.image p, m ≤ (S.filter (fun v => p v = b)).card) :
    m * (S.image p).card ≤ S.card := by
  rw [card_eq_sum_card_fiberwise (f := p) (t := S.image p) (fun a ha => mem_image_of_mem p ha)]
  calc m * (S.image p).card = ∑ _b ∈ S.image p, m := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := sum_le_sum h

namespace Bad

variable {n : ℕ} {S : Finset V} {p : V → ℕ} {L : V → Finset ℕ} {k : ℕ}

/-- **NRW Corollary 1.12.** `|S| = 2k + 1`. -/
theorem card_eq (H : Bad n S p L k) : S.card = 2 * k + 1 := by
  by_contra hne
  have hle : S.card ≤ 2 * k := by have := H.small; omega
  have hk := H.k_pos
  by_cases hs : ∃ x ∈ S, ∀ y ∈ S, p y = p x → y = x
  · obtain ⟨x, hx, hxs⟩ := hs
    obtain ⟨a, ha⟩ : (L x).Nonempty := card_pos.1 (lt_of_lt_of_le hk (H.lists x hx))
    have hA : ({x} : Finset V) ⊆ S := singleton_subset_iff.2 hx
    refine H.bad (good_of_extend (ℓ := 1) (k := k) H.ih (fun _ => a) hA ⟨x, mem_singleton_self x⟩
      H.card_le (fun v hv => by rw [mem_singleton.1 hv]; exact ha)
      (fun u hu v hv h => by rw [mem_singleton.1 hu, mem_singleton.1 hv] at h; exact (h rfl).elim)
      ?_ ?_ ?_)
    · rw [card_sdiff_of_subset hA, card_singleton]; omega
    · have hsub : (S \ {x}).image p ⊆ (S.image p).erase (p x) := by
        intro b hb
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hb
        rw [mem_sdiff, mem_singleton] at hv
        exact mem_erase.2 ⟨fun h => hv.2 (hxs v hv.1 h), mem_image_of_mem p hv.1⟩
      refine (card_le_card hsub).trans ?_
      rw [card_erase_of_mem (mem_image_of_mem p hx), H.parts]
    · intro v hv
      rw [image_singleton]
      have := H.lists v (mem_sdiff.1 hv).1
      have := card_sdiff_add_card_inter (L v) {a}
      have : (L v ∩ {a}).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
      omega
  · push Not at hs
    -- every part has at least two vertices
    have h2 : ∀ b ∈ S.image p, 2 ≤ (S.filter (fun v => p v = b)).card := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
      obtain ⟨y, hy, hpy, hyx⟩ := hs x hx
      have : ({x, y} : Finset V) ⊆ S.filter (fun v => p v = p x) := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · simp [hx]
        · simp [hy, hpy]
      have := card_le_card this
      rwa [card_pair (Ne.symm hyx)] at this
    have hsum := mul_parts_le p S 2 h2
    rw [H.parts] at hsum
    -- hence every part has exactly two vertices
    obtain ⟨x, hx⟩ := H.nonempty
    have hx2 : (S.filter (fun v => p v = p x)).card = 2 := by
      by_contra hne2
      have h3 : 3 ≤ (S.filter (fun v => p v = p x)).card := by
        have := h2 (p x) (mem_image_of_mem p hx); omega
      have hsplit := card_eq_sum_card_fiberwise (f := p) (s := S) (t := S.image p)
        (fun a ha => mem_image_of_mem p ha)
      rw [← add_sum_erase _ _ (mem_image_of_mem p hx)] at hsplit
      have hrest : 2 * ((S.image p).erase (p x)).card ≤
          ∑ b ∈ (S.image p).erase (p x), (S.filter (fun v => p v = b)).card := by
        calc 2 * ((S.image p).erase (p x)).card = ∑ _b ∈ (S.image p).erase (p x), 2 := by
              rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum fun b hb => h2 b (mem_of_mem_erase hb)
      rw [card_erase_of_mem (mem_image_of_mem p hx), H.parts] at hrest
      omega
    obtain ⟨y, hy, hpy, hyx⟩ := hs x hx
    have hd := H.disjoint_of_pair hx hy (Ne.symm hyx) hpy.symm hx2
    have := (H.disjoint_lists hx hy hd).1
    have := H.card_cols_lt
    omega

end Bad

/-- `f` is a proper colouring of the complete multipartite graph on `S`. -/
def Prp (p : V → ℕ) (S : Finset V) (f : V → ℕ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, p u ≠ p v → f u ≠ f v

namespace Bad

variable {n : ℕ} {S : Finset V} {p : V → ℕ} {L : V → Finset ℕ} {k : ℕ}

/-- **NRW Proposition 1.13** (with the invariant made explicit). A proper colouring into the
colours can be made surjective, changing only vertices that then get a colour from their list. -/
theorem surjectivise (H : Bad n S p L k) (f₀ : V → ℕ) (hf₀C : ∀ v ∈ S, f₀ v ∈ S.biUnion L)
    (hf₀ : Prp p S f₀) :
    ∃ g : V → ℕ, (∀ v ∈ S, g v ∈ S.biUnion L) ∧ Prp p S g ∧
      (∀ c ∈ S.biUnion L, ∃ v ∈ S, g v = c) ∧
      ∀ v ∈ S, g v ∈ L v ∨ (g v = f₀ v ∧ ∀ w ∈ S, g w = g v → f₀ w = f₀ v) := by
  set C := S.biUnion L with hC
  obtain ⟨h, hh, hinj⟩ := H.exists_colour_matching
  let Inv : (V → ℕ) → Prop := fun g => (∀ v ∈ S, g v ∈ C) ∧ Prp p S g ∧
    ∀ v ∈ S, g v ∈ L v ∨ (g v = f₀ v ∧ ∀ w ∈ S, g w = g v → f₀ w = f₀ v)
  let ag : (V → ℕ) → ℕ := fun g => (C.filter (fun c => g (h c) = c)).card
  -- one step: a non-surjective `g` can be improved
  have step : ∀ g, Inv g → ¬ (∀ c ∈ C, ∃ v ∈ S, g v = c) → ∃ g', Inv g' ∧ ag g < ag g' := by
    intro g ⟨hgC, hgp, hgi⟩ hns
    push Not at hns
    obtain ⟨c', hc'C, hc'⟩ := hns
    obtain ⟨hx, hcx⟩ := hh c' hc'C
    set x := h c' with hxdef
    set g' := Function.update g x c' with hg'
    have hg'x : g' x = c' := by simp [hg']
    have hg'o : ∀ v, v ≠ x → g' v = g v := fun v hv => by simp [hg', hv]
    refine ⟨g', ⟨fun v hv => ?_, fun u hu v hv huv => ?_, fun v hv => ?_⟩, ?_⟩
    · by_cases hvx : v = x
      · rw [hvx, hg'x]; exact hc'C
      · rw [hg'o v hvx]; exact hgC v hv
    · by_cases hux : u = x <;> by_cases hvx : v = x
      · subst hux; subst hvx; exact absurd rfl huv
      · rw [hux, hg'x, hg'o v hvx]; exact fun h => hc' v hv h.symm
      · rw [hvx, hg'x, hg'o u hux]; exact fun h => hc' u hu h
      · rw [hg'o u hux, hg'o v hvx]; exact hgp u hu v hv huv
    · by_cases hvx : v = x
      · left; rw [hvx, hg'x]; exact hcx
      · rw [hg'o v hvx]
        rcases hgi v hv with h1 | ⟨h1, h2⟩
        · left; exact h1
        · right
          refine ⟨h1, fun w hw hwv => h2 w hw ?_⟩
          by_cases hwx : w = x
          · rw [hwx, hg'x] at hwv
            exact absurd hwv.symm (hc' v hv)
          · rwa [hg'o w hwx] at hwv
    · apply card_lt_card
      refine ⟨fun c hc => ?_, fun hsub => ?_⟩
      · rw [mem_filter] at hc ⊢
        refine ⟨hc.1, ?_⟩
        by_cases hcx : h c = x
        · have := hinj hc.1 hc'C hcx
          subst this
          exact absurd hc.2 (hc' _ (hh c hc.1).1)
        · rw [hg'o _ hcx]; exact hc.2
      · have : c' ∈ C.filter (fun c => g (h c) = c) := hsub (mem_filter.2 ⟨hc'C, hg'x⟩)
        exact hc' x hx (mem_filter.1 this).2
  -- iterate
  have main : ∀ m g, Inv g → C.card - ag g ≤ m → ∃ g', Inv g' ∧ ∀ c ∈ C, ∃ v ∈ S, g' v = c := by
    intro m
    induction m with
    | zero =>
      intro g hg hm
      by_contra hno
      push Not at hno
      obtain ⟨g', hg', hlt⟩ := step g hg (by push Not; exact hno g hg)
      have : ag g' ≤ C.card := card_le_card (filter_subset _ _)
      omega
    | succ m ih =>
      intro g hg hm
      by_cases hs : ∀ c ∈ C, ∃ v ∈ S, g v = c
      · exact ⟨g, hg, hs⟩
      obtain ⟨g', hg', hlt⟩ := step g hg hs
      exact ih g' hg' (by omega)
  obtain ⟨g, ⟨hgC, hgp, hgi⟩, hgs⟩ :=
    main _ f₀ ⟨hf₀C, hf₀, fun v _ => Or.inr ⟨rfl, fun w _ h => h⟩⟩ le_rfl
  exact ⟨g, hgC, hgp, hgs, hgi⟩

end Bad

/-- Colours available to the whole colour class `f⁻¹(c)` (the neighbourhood of that class in
NRW's bipartite graph `B_f`). -/
def com (S : Finset V) (L : V → Finset ℕ) (f : V → ℕ) (c : ℕ) : Finset ℕ :=
  (S.biUnion L).filter (fun d => ∀ v ∈ S, f v = c → d ∈ L v)

/-- The colouring hypotheses shared by NRW Section 2: values in the colours, proper, surjective,
and a vertex off its list is alone in its class. -/
structure Surj (S : Finset V) (p : V → ℕ) (L : V → Finset ℕ) (f : V → ℕ) : Prop where
  mem : ∀ v ∈ S, f v ∈ S.biUnion L
  prp : Prp p S f
  surj : ∀ c ∈ S.biUnion L, ∃ v ∈ S, f v = c
  alone : ∀ v ∈ S, f v ∉ L v → ∀ w ∈ S, f w = f v → w = v

namespace Bad

variable {n : ℕ} {S : Finset V} {p : V → ℕ} {L : V → Finset ℕ} {k : ℕ}

/-- Hall fails on the colour classes; take a set `T` of classes of maximum deficiency. -/
theorem exists_maxdef (H : Bad n S p L k) {f : V → ℕ} (hf : Surj S p L f) :
    ∃ T ⊆ S.biUnion L, (T.biUnion (com S L f)).card < T.card ∧
      ∀ T' ⊆ S.biUnion L, (T'.card : ℤ) - (T'.biUnion (com S L f)).card ≤
        (T.card : ℤ) - (T.biUnion (com S L f)).card := by
  set C := S.biUnion L with hC
  have hviol : ∃ T ⊆ C, (T.biUnion (com S L f)).card < T.card := by
    by_contra hno
    push Not at hno
    obtain ⟨m, hminj, hm⟩ := hall_finset C (com S L f) hno
    refine H.bad ⟨fun v => m (f v), fun v hv => ?_, fun u hu v hv huv => ?_⟩
    · exact (mem_filter.1 (hm (f v) (hf.mem v hv))).2 v hv rfl
    · exact fun h => hf.prp u hu v hv huv (hminj (hf.mem u hu) (hf.mem v hv) h)
  obtain ⟨T0, hT0C, hT0⟩ := hviol
  obtain ⟨T, hT, hTmax⟩ := C.powerset.exists_max_image
    (fun T => (T.card : ℤ) - (T.biUnion (com S L f)).card) ⟨T0, mem_powerset.2 hT0C⟩
  rw [mem_powerset] at hT
  refine ⟨T, hT, ?_, fun T' hT' => hTmax T' (mem_powerset.2 hT')⟩
  have := hTmax T0 (mem_powerset.2 hT0C)
  omega

end Bad

omit [DecidableEq V] in
/-- NRW (2.2): with `T` of maximum deficiency, the classes outside `T` can be matched to colours
outside `N(T)`. -/
theorem match_outside {S : Finset V} {L : V → Finset ℕ} {f : V → ℕ} {T : Finset ℕ}
    (hT : T ⊆ S.biUnion L)
    (hmax : ∀ T' ⊆ S.biUnion L, (T'.card : ℤ) - (T'.biUnion (com S L f)).card ≤
        (T.card : ℤ) - (T.biUnion (com S L f)).card) :
    ∃ m : ℕ → ℕ, Set.InjOn m ↑(S.biUnion L \ T) ∧
      ∀ c ∈ S.biUnion L \ T, m c ∈ com S L f c ∧ m c ∉ T.biUnion (com S L f) := by
  set C := S.biUnion L
  set N := T.biUnion (com S L f)
  obtain ⟨m, hinj, hm⟩ := hall_finset (C \ T) (fun c => com S L f c \ N) (fun s hs => by
    by_contra hlt
    push Not at hlt
    have hsT : Disjoint T s := by
      rw [disjoint_right]; intro c hc hcT; exact (mem_sdiff.1 (hs hc)).2 hcT
    have hsub : (T ∪ s).biUnion (com S L f) ⊆ N ∪ s.biUnion (fun c => com S L f c \ N) := by
      intro d hd
      rw [union_biUnion, mem_union] at hd
      rcases hd with hd | hd
      · exact mem_union_left _ hd
      · by_cases hdN : d ∈ N
        · exact mem_union_left _ hdN
        · obtain ⟨c, hc, hdc⟩ := mem_biUnion.1 hd
          exact mem_union_right _ (mem_biUnion.2 ⟨c, hc, mem_sdiff.2 ⟨hdc, hdN⟩⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le N (s.biUnion (fun c => com S L f c \ N))
    have h3 : (T ∪ s).card = T.card + s.card := card_union_of_disjoint hsT
    have h4 := hmax (T ∪ s) (union_subset hT (hs.trans sdiff_subset))
    rw [h3] at h4
    push_cast at h4
    omega)
  exact ⟨m, hinj, fun c hc => mem_sdiff.1 (hm c hc)⟩

omit [DecidableEq V] in
theorem mem_com_self {S : Finset V} {p : V → ℕ} {L : V → Finset ℕ} {f : V → ℕ}
    (hf : Surj S p L f) {c : ℕ} (hc : c ∈ S.biUnion L)
    (h2 : 2 ≤ (S.filter (fun v => f v = c)).card) : c ∈ com S L f c := by
  refine mem_filter.2 ⟨hc, fun v hv hfv => ?_⟩
  by_contra hcv
  have hv' : v ∈ S.filter (fun v => f v = c) := mem_filter.2 ⟨hv, hfv⟩
  obtain ⟨w, hw, hwv⟩ := exists_mem_ne (by omega : 1 < (S.filter (fun v => f v = c)).card) v
  rw [mem_filter] at hw
  exact hwv (hf.alone v hv (hfv ▸ hcv) w hw.1 (hw.2.trans hfv.symm))

/-- Singletons are alone in their colour class. -/
theorem sing_alone {S : Finset V} {p : V → ℕ} {f : V → ℕ} (hf : Prp p S f) {x : V}
    (hx : x ∈ sing p S) : ∀ w ∈ S, f w = f x → w = x := by
  intro w hw hfw
  rw [sing, mem_filter] at hx
  by_contra hwx
  exact hf w hw x hx.1 (fun h => hwx (hx.2 w hw h)) hfw

theorem sing_injOn {S : Finset V} {p : V → ℕ} : Set.InjOn p ↑(sing p S) := by
  intro x hx y hy hxy
  rw [mem_coe, sing, mem_filter] at hx hy
  exact hy.2 x hx.1 hxy

namespace Bad

variable {n : ℕ} {S : Finset V} {p : V → ℕ} {L : V → Finset ℕ} {k : ℕ}

/-- **NRW Claim 2.4.** If `γ` singletons have their classes outside `T`, a good colouring
exists. -/
theorem claim24 (H : Bad n S p L k) {f : V → ℕ} (hf : Surj S p L f) {T : Finset ℕ}
    (m : ℕ → ℕ) (hminj : Set.InjOn m ↑(S.biUnion L \ T))
    (hm : ∀ c ∈ S.biUnion L \ T, m c ∈ com S L f c ∧ m c ∉ T.biUnion (com S L f))
    {X : Finset V} (hX : X ⊆ sing p S) (hXT : ∀ x ∈ X, f x ∉ T)
    (hXγ : S.card - (S.biUnion L).card ≤ X.card) : False := by
  set C := S.biUnion L with hC
  set N := T.biUnion (com S L f) with hN
  set M := C.filter (fun c => 2 ≤ (S.filter (fun v => f v = c)).card) with hM
  set A := S.filter (fun v => f v ∉ T ∨ f v ∈ M) with hA
  set g : V → ℕ := fun v => if f v ∈ T then f v else m (f v) with hg
  have hγ : C.card < S.card := H.card_cols_lt
  have hXne : X.Nonempty := card_pos.1 (by omega)
  have hAS : A ⊆ S := filter_subset _ _
  have hMcom : ∀ c ∈ M, c ∈ com S L f c := fun c hc =>
    mem_com_self hf (mem_filter.1 hc).1 (mem_filter.1 hc).2
  have hMN : ∀ u ∈ A, f u ∈ T → f u ∈ M := fun u hu hT => by
    rcases (mem_filter.1 hu).2 with h | h
    · exact absurd hT h
    · exact h
  -- counting: `|S| ≥ |C| + |M|`
  have hfib : S.card = ∑ c ∈ C, (S.filter (fun v => f v = c)).card :=
    card_eq_sum_card_fiberwise (fun v hv => hf.mem v hv)
  have hSCM : C.card + M.card ≤ S.card := by
    rw [hfib]
    have hMC : M.card = ∑ c ∈ C, if 2 ≤ (S.filter (fun v => f v = c)).card then 1 else 0 := by
      rw [sum_boole]; simp [hM]
    rw [hMC, card_eq_sum_ones C, ← sum_add_distrib]
    refine sum_le_sum fun c hc => ?_
    obtain ⟨v, hv, hfv⟩ := hf.surj c hc
    have : 1 ≤ (S.filter (fun v => f v = c)).card := card_pos.2 ⟨v, mem_filter.2 ⟨hv, hfv⟩⟩
    split_ifs <;> omega
  -- `|A| ≥ 2|M|`
  have hA2 : 2 * M.card ≤ A.card := by
    have hsub : S.filter (fun v => f v ∈ M) ⊆ A := by
      intro v hv; rw [mem_filter] at hv ⊢; exact ⟨hv.1, Or.inr hv.2⟩
    refine le_trans ?_ (card_le_card hsub)
    rw [card_eq_sum_card_fiberwise (f := f) (s := S.filter (fun v => f v ∈ M)) (t := M)
      (fun v hv => (mem_filter.1 hv).2)]
    calc 2 * M.card = ∑ _c ∈ M, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun c hc => by
        rw [filter_filter]
        have := (mem_filter.1 hc).2
        refine le_trans this (le_of_eq ?_)
        congr 1; ext v; simp only [mem_filter]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ hc, h2⟩
        · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
  have hXcard : X.card ≤ k := by
    rw [← card_image_of_injOn (sing_injOn.mono (coe_subset.2 hX)), ← H.parts]
    exact card_le_card (image_subset_image (hX.trans (filter_subset _ _)))
  obtain ⟨x0, hx0⟩ := hXne
  have hx0A : x0 ∈ A := mem_filter.2 ⟨(mem_filter.1 (hX hx0)).1, Or.inl (hXT x0 hx0)⟩
  refine H.bad (good_of_extend (ℓ := M.card) (k := k) H.ih g hAS ⟨x0, hx0A⟩ H.card_le
    (fun v hv => ?_) (fun u hu v hv huv => ?_) ?_ ?_ ?_)
  · -- acceptable
    by_cases hvT : f v ∈ T
    · simp only [hg, hvT, ite_true]
      have := hMcom _ (hMN v hv hvT)
      exact (mem_filter.1 this).2 v (hAS hv) rfl
    · simp only [hg, hvT, ite_false]
      exact (mem_filter.1 (hm (f v) (mem_sdiff.2 ⟨hf.mem v (hAS hv), hvT⟩)).1).2 v (hAS hv) rfl
  · -- proper
    have hfuv := hf.prp u (hAS hu) v (hAS hv) huv
    by_cases huT : f u ∈ T <;> by_cases hvT : f v ∈ T <;>
      simp only [hg, huT, hvT, ite_true, ite_false]
    · exact hfuv
    · intro h
      have h1 : f u ∈ N := mem_biUnion.2 ⟨f u, huT, hMcom _ (hMN u hu huT)⟩
      exact (hm (f v) (mem_sdiff.2 ⟨hf.mem v (hAS hv), hvT⟩)).2 (h ▸ h1)
    · intro h
      have h1 : f v ∈ N := mem_biUnion.2 ⟨f v, hvT, hMcom _ (hMN v hv hvT)⟩
      exact (hm (f u) (mem_sdiff.2 ⟨hf.mem u (hAS hu), huT⟩)).2 (h ▸ h1)
    · intro h
      exact hfuv (hminj (mem_sdiff.2 ⟨hf.mem u (hAS hu), huT⟩)
        (mem_sdiff.2 ⟨hf.mem v (hAS hv), hvT⟩) h)
  · -- (1.1)
    have := card_sdiff_add_card_eq_card hAS
    have := H.small
    omega
  · -- (1.2)
    have hsub : (S \ A).image p ⊆ S.image p \ X.image p := by
      intro b hb
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hb
      rw [mem_sdiff] at hv
      refine mem_sdiff.2 ⟨mem_image_of_mem p hv.1, fun hpx => ?_⟩
      obtain ⟨x, hx, hpxv⟩ := mem_image.1 hpx
      have hxs := mem_filter.1 (hX hx)
      have : v = x := hxs.2 v hv.1 hpxv.symm
      subst this
      exact hv.2 (mem_filter.2 ⟨hv.1, Or.inl (hXT v hx)⟩)
    refine (card_le_card hsub).trans ?_
    rw [card_sdiff_of_subset (image_subset_image (hX.trans (filter_subset _ _))), H.parts,
      card_image_of_injOn (sing_injOn.mono (coe_subset.2 hX))]
    omega
  · -- (1.3)
    intro v hv
    rw [mem_sdiff] at hv
    have hvT : f v ∈ T := by
      by_contra h; exact hv.2 (mem_filter.2 ⟨hv.1, Or.inl h⟩)
    have hvM : f v ∉ M := fun h => hv.2 (mem_filter.2 ⟨hv.1, Or.inr h⟩)
    -- the class of `v` is `{v}`, so `L v ⊆ N`
    have hcls : ∀ w ∈ S, f w = f v → w = v := by
      intro w hw hwv
      by_contra hne
      apply hvM
      refine mem_filter.2 ⟨hf.mem v hv.1, ?_⟩
      have : ({v, w} : Finset V) ⊆ S.filter (fun u => f u = f v) := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_filter.2 ⟨hv.1, rfl⟩
        · exact mem_filter.2 ⟨hw, hwv⟩
      have := card_le_card this
      rwa [card_pair (Ne.symm hne)] at this
    have hLN : L v ⊆ N := fun d hd => mem_biUnion.2 ⟨f v, hvT, mem_filter.2
      ⟨lists_sub v hv.1 hd, fun w hw hwv => (hcls w hw hwv) ▸ hd⟩⟩
    have hint : L v ∩ A.image g ⊆ M := by
      intro d hd
      rw [mem_inter, mem_image] at hd
      obtain ⟨hdL, u, hu, rfl⟩ := hd
      by_cases huT : f u ∈ T
      · simp only [hg, huT, ite_true]; exact hMN u hu huT
      · simp only [hg, huT, ite_false] at hdL ⊢
        exact absurd (hLN hdL) (hm (f u) (mem_sdiff.2 ⟨hf.mem u (hAS hu), huT⟩)).2
    have h1 := card_sdiff_add_card_inter (L v) (A.image g)
    have h2 := card_le_card hint
    have h3 := H.lists v hv.1
    omega

end Bad

/-- NRW Definition 2.1: `c` is frequent (globally, or among singletons). -/
def Freq (S : Finset V) (p : V → ℕ) (L : V → Finset ℕ) (k : ℕ) (c : ℕ) : Prop :=
  k + 1 ≤ (S.filter (fun v => c ∈ L v)).card ∨
    S.card - (S.biUnion L).card ≤ ((sing p S).filter (fun v => c ∈ L v)).card

instance (S : Finset V) (p : V → ℕ) (L : V → Finset ℕ) (k : ℕ) :
    DecidablePred (Freq S p L k) := fun _ => by unfold Freq; infer_instance

/-- NRW Definition 2.2 (relative to a set `Fr` of allowed off-list colours). -/
def NearAcc (S : Finset V) (p : V → ℕ) (L : V → Finset ℕ) (Fr : ℕ → Prop) (f : V → ℕ) :
    Prop :=
  (∀ v ∈ S, f v ∈ S.biUnion L) ∧ Prp p S f ∧
    ∀ v ∈ S, f v ∈ L v ∨ (Fr (f v) ∧ ∀ w ∈ S, f w = f v → w = v)

namespace Bad

variable {n : ℕ} {S : Finset V} {p : V → ℕ} {L : V → Finset ℕ} {k : ℕ}

/-- From a near-acceptable colouring: a surjective one, and a class set of maximum deficiency. -/
theorem nearAcc_data (H : Bad n S p L k) {Fr : ℕ → Prop} {f₀ : V → ℕ}
    (hf₀ : NearAcc S p L Fr f₀) :
    ∃ g, Surj S p L g ∧ (∀ v ∈ S, g v ∉ L v → Fr (g v)) ∧
      ∃ T ⊆ S.biUnion L, (T.biUnion (com S L g)).card < T.card ∧
      ∀ T' ⊆ S.biUnion L, (T'.card : ℤ) - (T'.biUnion (com S L g)).card ≤
        (T.card : ℤ) - (T.biUnion (com S L g)).card := by
  obtain ⟨hC, hp, hna⟩ := hf₀
  obtain ⟨g, hgC, hgp, hgs, hgi⟩ := H.surjectivise f₀ hC hp
  have hoff : ∀ v ∈ S, g v ∉ L v → g v = f₀ v ∧ Fr (f₀ v) ∧ ∀ w ∈ S, g w = g v → w = v := by
    intro v hv hgv
    rcases hgi v hv with h | ⟨h1, h2⟩
    · exact absurd h hgv
    rcases hna v hv with h | ⟨h3, h4⟩
    · exact absurd (h1 ▸ h) hgv
    exact ⟨h1, h3, fun w hw hwv => h4 w hw (h2 w hw hwv)⟩
  have hS : Surj S p L g := ⟨hgC, hgp, hgs, fun v hv hgv => (hoff v hv hgv).2.2⟩
  refine ⟨g, hS, fun v hv hgv => ?_, H.exists_maxdef hS⟩
  rw [(hoff v hv hgv).1]; exact (hoff v hv hgv).2.1

omit [DecidableEq V] in
/-- In a class set `T` with `|N(T)| < |T|` some class has its own colour outside `N(T)`. -/
theorem exists_off {g : V → ℕ} {T : Finset ℕ}
    (hT : T ⊆ S.biUnion L) (hlt : (T.biUnion (com S L g)).card < T.card) :
    ∃ c ∈ T, c ∉ T.biUnion (com S L g) ∧ ∃ v ∈ S, g v = c ∧ c ∉ L v := by
  have hns : ¬ T ⊆ T.biUnion (com S L g) := fun h => absurd (card_le_card h) (not_le.2 hlt)
  rw [not_subset] at hns
  obtain ⟨c, hcT, hcN⟩ := hns
  refine ⟨c, hcT, hcN, ?_⟩
  have hnot : c ∉ com S L g c := fun h => hcN (mem_biUnion.2 ⟨c, hcT, h⟩)
  rw [com, mem_filter, not_and] at hnot
  have := hnot (hT hcT)
  push Not at this
  obtain ⟨v, hv, hgv, hcv⟩ := this
  exact ⟨v, hv, hgv, hcv⟩

/-- **NRW Lemma 2.3.** A near-acceptable colouring (off-list colours frequent) yields a good
colouring. -/
theorem nearAcc_false (H : Bad n S p L k) {Fr : ℕ → Prop} (hFr : ∀ c, Fr c → Freq S p L k c)
    {f₀ : V → ℕ} (hf₀ : NearAcc S p L Fr f₀) : False := by
  obtain ⟨g, hS, hoffFr, T, hT, hlt, hmax⟩ := H.nearAcc_data hf₀
  obtain ⟨m, hminj, hm⟩ := match_outside hT hmax
  obtain ⟨c, hcT, hcN, v, hv, hgv, hcv⟩ := exists_off hT hlt
  have hcFr : Fr c := hgv ▸ hoffFr v hv (hgv ▸ hcv)
  have hal := hS.alone v hv (hgv ▸ hcv)
  rcases hFr c hcFr with hglob | hsing
  · -- globally frequent
    have hLN : L v ⊆ T.biUnion (com S L g) := fun d hd => mem_biUnion.2 ⟨c, hcT, mem_filter.2
      ⟨lists_sub v hv hd, fun w hw hwc => (hal w hw (hwc.trans hgv.symm)) ▸ hd⟩⟩
    have h1 := card_le_card hLN
    have h2 := H.lists v hv
    -- each class of `T` has a vertex missing `c`
    have hw : ∀ d ∈ T, ∃ w ∈ S, g w = d ∧ c ∉ L w := by
      intro d hd
      have hnot : c ∉ com S L g d := fun h => hcN (mem_biUnion.2 ⟨d, hd, h⟩)
      rw [com, mem_filter, not_and] at hnot
      have := hnot (hT hcT)
      push Not at this
      exact this
    have : Nonempty V := ⟨v⟩
    choose! w hwS hwg hwc using hw
    have hinj : Set.InjOn w ↑T := fun d hd d' hd' h => by
      rw [← hwg d hd, ← hwg d' hd', h]
    have hsub : T.image w ⊆ S.filter (fun u => c ∉ L u) := fun u hu => by
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hu; exact mem_filter.2 ⟨hwS d hd, hwc d hd⟩
    have h3 := card_le_card hsub
    rw [card_image_of_injOn hinj] at h3
    have h4 := card_filter_add_card_filter_not (s := S) (fun u => c ∈ L u)
    have := H.small
    omega
  · -- frequent among singletons
    set X := (sing p S).filter (fun x => c ∈ L x) with hX
    refine H.claim24 hS m hminj hm (X := X) (filter_subset _ _) (fun x hx hxT => ?_) hsing
    rw [hX, mem_filter] at hx
    apply hcN
    refine mem_biUnion.2 ⟨g x, hxT, mem_filter.2 ⟨hS.mem x (mem_filter.1 hx.1).1 |> fun _ =>
      lists_sub x (mem_filter.1 hx.1).1 hx.2, fun w hw hwx => ?_⟩⟩
    rw [sing_alone hS.prp hx.1 w hw hwx]; exact hx.2

end Bad

/-! ### NRW Lemma 3.1, by an extremal second phase -/

omit [DecidableEq V] in
/-- Double counting incidences between vertices and colours. -/
theorem sum_card_inter_eq (R : Finset V) (L : V → Finset ℕ) (D : Finset ℕ) :
    ∑ v ∈ R, (L v ∩ D).card = ∑ c ∈ D, (R.filter (fun v => c ∈ L v)).card := by
  have h1 : ∀ v, (L v ∩ D).card = ∑ c ∈ D, if c ∈ L v then 1 else 0 := by
    intro v
    rw [sum_boole, inter_comm, ← filter_mem_eq_inter]
    simp
  simp_rw [h1, card_filter]
  exact sum_comm

omit [DecidableEq V] in
/-- Fibres of a map over a set of values have total size at most the domain. -/
theorem sum_card_fiber_le (W : Finset V) (f : V → ℕ) (D : Finset ℕ) :
    ∑ c ∈ D, (W.filter (fun w => f w = c)).card ≤ W.card := by
  classical
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.2 fun c _ => filter_subset _ _)
  · intro c _ d _ hcd
    simp only [Function.onFun]
    rw [disjoint_left]
    intro w hw hw'
    exact hcd ((mem_filter.1 hw).2.symm.trans (mem_filter.1 hw').2)


/-- Phase 1 of Lemma 3.1: an acceptable partial colouring of `V1` avoiding the colours `F`. -/
structure P1 (S : Finset V) (p : V → ℕ) (L : V → Finset ℕ) (F : Finset ℕ) (V1 : Finset V)
    (f1 : V → ℕ) : Prop where
  sub : V1 ⊆ S
  onl : ∀ v ∈ V1, f1 v ∈ L v
  notF : ∀ v ∈ V1, f1 v ∉ F
  prp : Prp p V1 f1

/-- Phase 1 is maximised lexicographically: first `|V1|`, then the number of parts it meets. -/
def mu (S : Finset V) (p : V → ℕ) (V1 : Finset V) : ℕ :=
  (S.card + 1) * V1.card + (V1.image p).card

omit [DecidableEq V] in
theorem mu_lt {S V1 V1' : Finset V} {p : V → ℕ} (h1 : V1 ⊆ S) (h : V1.card < V1'.card) :
    mu S p V1 < mu S p V1' := by
  unfold mu
  have h2 : (V1.image p).card ≤ V1.card := card_image_le
  have h3 := card_le_card h1
  nlinarith

/-- Assembling a near-acceptable colouring from the three phases. -/
theorem assemble {S : Finset V} {p : V → ℕ} {L : V → Finset ℕ} {F : Finset ℕ}
    (hFC : F ⊆ S.biUnion L) {V1 : Finset V} {f1 : V → ℕ} (h1 : P1 S p L F V1 f1)
    {Q : Finset ℕ} {φ : ℕ → ℕ} (hφinj : Set.InjOn φ ↑Q) (hφF : ∀ P ∈ Q, φ P ∈ F)
    (hφL : ∀ v ∈ S \ V1, p v ∈ Q → φ (p v) ∈ L v) (g3 : V → ℕ)
    (hg3U : ∀ v ∈ (S \ V1).filter (fun v => p v ∉ Q), g3 v ∈ F \ Q.image φ)
    (hg3p : Prp p ((S \ V1).filter (fun v => p v ∉ Q)) g3)
    (hg3n : ∀ v ∈ (S \ V1).filter (fun v => p v ∉ Q), g3 v ∈ L v ∨
      ∀ w ∈ (S \ V1).filter (fun v => p v ∉ Q), g3 w = g3 v → w = v) :
    NearAcc S p L (· ∈ F)
      (fun v => if v ∈ V1 then f1 v else if p v ∈ Q then φ (p v) else g3 v) := by
  set V3 := (S \ V1).filter (fun v => p v ∉ Q) with hV3
  have hV3m : ∀ v ∈ S, v ∉ V1 → p v ∉ Q → v ∈ V3 := fun v hv h1 h2 =>
    mem_filter.2 ⟨mem_sdiff.2 ⟨hv, h1⟩, h2⟩
  -- the colour of each vertex, by phase
  have col1 : ∀ v ∈ V1, f1 v ∉ F := h1.notF
  have col2 : ∀ v, p v ∈ Q → φ (p v) ∈ Q.image φ := fun v h => mem_image_of_mem φ h
  refine ⟨fun v hv => ?_, fun u hu v hv huv => ?_, fun v hv => ?_⟩
  · by_cases hv1 : v ∈ V1
    · simp only [hv1, ite_true]; exact Bad.lists_sub v hv (h1.onl v hv1)
    · by_cases hvQ : p v ∈ Q
      · simp only [hv1, hvQ, ite_true, ite_false]; exact hFC (hφF _ hvQ)
      · simp only [hv1, hvQ, ite_false]
        exact hFC (mem_sdiff.1 (hg3U v (hV3m v hv hv1 hvQ))).1
  · by_cases hu1 : u ∈ V1 <;> by_cases hv1 : v ∈ V1
    · simp only [hu1, hv1, ite_true]; exact h1.prp u hu1 v hv1 huv
    · simp only [hu1, hv1, ite_true, ite_false]
      by_cases hvQ : p v ∈ Q
      · simp only [hvQ, ite_true]; intro h; exact col1 u hu1 (h ▸ hφF _ hvQ)
      · simp only [hvQ, ite_false]; intro h
        exact col1 u hu1 (h ▸ (mem_sdiff.1 (hg3U v (hV3m v hv hv1 hvQ))).1)
    · simp only [hu1, hv1, ite_true, ite_false]
      by_cases huQ : p u ∈ Q
      · simp only [huQ, ite_true]; intro h; exact col1 v hv1 (h.symm ▸ hφF _ huQ)
      · simp only [huQ, ite_false]; intro h
        exact col1 v hv1 (h.symm ▸ (mem_sdiff.1 (hg3U u (hV3m u hu hu1 huQ))).1)
    · simp only [hu1, hv1, ite_false]
      by_cases huQ : p u ∈ Q <;> by_cases hvQ : p v ∈ Q <;>
        simp only [huQ, hvQ, ite_true, ite_false]
      · exact fun h => huv (hφinj huQ hvQ h)
      · intro h
        exact (mem_sdiff.1 (hg3U v (hV3m v hv hv1 hvQ))).2 (h ▸ col2 u huQ)
      · intro h
        exact (mem_sdiff.1 (hg3U u (hV3m u hu hu1 huQ))).2 (h.symm ▸ col2 v hvQ)
      · exact hg3p u (hV3m u hu hu1 huQ) v (hV3m v hv hv1 hvQ) huv
  · by_cases hv1 : v ∈ V1
    · left; simp only [hv1, ite_true]; exact h1.onl v hv1
    by_cases hvQ : p v ∈ Q
    · left; simp only [hv1, hvQ, ite_true, ite_false]
      exact hφL v (mem_sdiff.2 ⟨hv, hv1⟩) hvQ
    simp only [hv1, hvQ, ite_false]
    have hv3 := hV3m v hv hv1 hvQ
    rcases hg3n v hv3 with h | h
    · left; exact h
    right
    refine ⟨(mem_sdiff.1 (hg3U v hv3)).1, fun w hw hwv => ?_⟩
    by_cases hw1 : w ∈ V1
    · simp only [hw1, ite_true] at hwv
      exact absurd (hwv ▸ (mem_sdiff.1 (hg3U v hv3)).1) (col1 w hw1)
    by_cases hwQ : p w ∈ Q
    · simp only [hw1, hwQ, ite_true, ite_false] at hwv
      exact absurd (hwv ▸ col2 w hwQ) (mem_sdiff.1 (hg3U v hv3)).2
    simp only [hw1, hwQ, ite_false] at hwv
    exact h w (hV3m w hw hw1 hwQ) hwv

namespace Bad

variable {n : ℕ} {S : Finset V} {p : V → ℕ} {L : V → Finset ℕ} {k : ℕ}

/-- **NRW Lemma 3.1.** If `F` is a set of `k` colours, there is a near-acceptable colouring
whose off-list colours lie in `F`. -/
theorem nearAcc_exists (H : Bad n S p L k) {F : Finset ℕ} (hFC : F ⊆ S.biUnion L)
    (hFk : F.card = k) : ∃ f, NearAcc S p L (· ∈ F) f := by
  classical
  set C := S.biUnion L with hC
  by_contra hno
  push Not at hno
  -- phase 1: lexicographically maximal
  obtain ⟨V1, hV1, hV1max⟩ :=
    (S.powerset.filter (fun V1 => ∃ f1, P1 S p L F V1 f1)).exists_max_image
    (mu S p) ⟨∅, mem_filter.2 ⟨empty_mem_powerset S, ⟨fun _ => 0, ⟨empty_subset _, by simp,
      by simp, by simp [Prp]⟩⟩⟩⟩
  obtain ⟨-, f1, h1⟩ := mem_filter.1 hV1
  have hmax : ∀ V1' f1', P1 S p L F V1' f1' → mu S p V1' ≤ mu S p V1 := fun V1' f1' h =>
    hV1max V1' (mem_filter.2 ⟨mem_powerset.2 h.sub, f1', h⟩)
  have hcardmax : ∀ V1' f1', P1 S p L F V1' f1' → V1'.card ≤ V1.card := fun V1' f1' h => by
    by_contra hlt; push Not at hlt
    exact absurd (hmax V1' f1' h) (not_le.2 (mu_lt h1.sub hlt))
  set R := S \ V1 with hR
  -- move: recolour a set `Z` of one part with a colour `c ∉ F`
  have move_ii : ∀ (c : ℕ) (Z : Finset V), Z ⊆ R → c ∉ F → (∀ z ∈ Z, c ∈ L z) →
      (∀ z ∈ Z, ∀ z' ∈ Z, p z = p z') → Z.card ≤ (V1.filter (fun w => f1 w = c)).card := by
    intro c Z hZR hcF hZL hZp
    set V1' := V1.filter (fun w => ¬ f1 w = c) ∪ Z
    set f1' : V → ℕ := fun v => if v ∈ Z then c else f1 v
    have hdisj : Disjoint (V1.filter (fun w => ¬ f1 w = c)) Z := by
      rw [disjoint_right]; intro z hz hz1
      exact (mem_sdiff.1 (hZR hz)).2 (mem_filter.1 hz1).1
    have hP : P1 S p L F V1' f1' := by
      refine ⟨union_subset ((filter_subset _ _).trans h1.sub) (hZR.trans sdiff_subset),
        fun v hv => ?_, fun v hv => ?_, fun u hu v hv huv => ?_⟩
      · by_cases hvZ : v ∈ Z
        · simp only [f1', hvZ, ite_true]; exact hZL v hvZ
        · simp only [f1', hvZ, ite_false]
          exact h1.onl v (mem_filter.1 ((mem_union.1 hv).resolve_right hvZ)).1
      · by_cases hvZ : v ∈ Z
        · simp only [f1', hvZ, ite_true]; exact hcF
        · simp only [f1', hvZ, ite_false]
          exact h1.notF v (mem_filter.1 ((mem_union.1 hv).resolve_right hvZ)).1
      · by_cases huZ : u ∈ Z <;> by_cases hvZ : v ∈ Z <;> simp only [f1', huZ, hvZ, ite_true,
          ite_false]
        · exact absurd (hZp u huZ v hvZ) huv
        · exact fun h => (mem_filter.1 ((mem_union.1 hv).resolve_right hvZ)).2 h.symm
        · exact fun h => (mem_filter.1 ((mem_union.1 hu).resolve_right huZ)).2 h
        · exact h1.prp u (mem_filter.1 ((mem_union.1 hu).resolve_right huZ)).1 v
            (mem_filter.1 ((mem_union.1 hv).resolve_right hvZ)).1 huv
    have h2 := hcardmax V1' f1' hP
    rw [card_union_of_disjoint hdisj] at h2
    have h3 := card_filter_add_card_filter_not (s := V1) (fun w => f1 w = c)
    omega
  have move_i : ∀ (c : ℕ) (Z : Finset V), Z ⊆ R → c ∉ F → (∀ z ∈ Z, c ∈ L z) →
      Z.Nonempty → ∀ w ∈ V1, f1 w = c → ∃ z ∈ Z, p z ≠ p w := by
    intro c Z hZR hcF hZL hZne w hw hwc
    by_contra hall
    push Not at hall
    set V1' := V1 ∪ Z
    set f1' : V → ℕ := fun v => if v ∈ Z then c else f1 v
    have hdisj : Disjoint V1 Z := by
      rw [disjoint_right]; intro z hz hz1; exact (mem_sdiff.1 (hZR hz)).2 hz1
    have hP : P1 S p L F V1' f1' := by
      refine ⟨union_subset h1.sub (hZR.trans sdiff_subset), fun v hv => ?_, fun v hv => ?_,
        fun u hu v hv huv => ?_⟩
      · by_cases hvZ : v ∈ Z
        · simp only [f1', hvZ, ite_true]; exact hZL v hvZ
        · simp only [f1', hvZ, ite_false]; exact h1.onl v ((mem_union.1 hv).resolve_right hvZ)
      · by_cases hvZ : v ∈ Z
        · simp only [f1', hvZ, ite_true]; exact hcF
        · simp only [f1', hvZ, ite_false]; exact h1.notF v ((mem_union.1 hv).resolve_right hvZ)
      · by_cases huZ : u ∈ Z <;> by_cases hvZ : v ∈ Z <;> simp only [f1', huZ, hvZ, ite_true,
          ite_false]
        · exact absurd ((hall u huZ).trans (hall v hvZ).symm) huv
        · have hv1 := (mem_union.1 hv).resolve_right hvZ
          rw [← hwc]
          exact fun h => h1.prp v hv1 w hw (by rw [← hall u huZ]; exact Ne.symm huv) h.symm
        · have hu1 := (mem_union.1 hu).resolve_right huZ
          rw [← hwc]
          exact h1.prp u hu1 w hw (by rw [← hall v hvZ]; exact huv)
        · exact h1.prp u ((mem_union.1 hu).resolve_right huZ) v
            ((mem_union.1 hv).resolve_right hvZ) huv
    have h2 := hcardmax V1' f1' hP
    rw [card_union_of_disjoint hdisj] at h2
    have := hZne.card_pos
    omega
  -- finishing when few vertices remain: inject them into `F`
  have finish_inj : (S \ V1).card ≤ F.card → False := by
    intro hle
    obtain ⟨ι, hιF, hιinj⟩ := exists_injOn_choice (S \ V1) (fun _ => F) (fun _ _ => hle)
    refine hno _ (assemble hFC h1 (Q := ∅) (φ := id) (by simp) (by simp) (by simp) ι
      (fun v hv => ?_) (fun u hu v hv _ h => ?_) (fun v hv => Or.inr fun w hw h => ?_))
    · simp only [filter_true_of_mem (fun _ _ => notMem_empty _)] at hv
      simpa using hιF v hv
    · simp only [filter_true_of_mem (fun (x : V) _ => notMem_empty (p x))] at hu hv
      exact ‹p u ≠ p v› (by rw [hιinj hu hv h])
    · simp only [filter_true_of_mem (fun (x : V) _ => notMem_empty (p x))] at hv hw
      exact hιinj hw hv h
  -- **NRW Claim 3.2**: every part of size two meets `V1`
  have claim32 : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → p u = p v →
      (S.filter (fun w => p w = p u)).card = 2 → u ∉ V1 → v ∉ V1 → False := by
    intro u hu v hv huv hp h2 hu1 hv1
    have hd := H.disjoint_of_pair hu hv huv hp h2
    obtain ⟨hC2k, hunion⟩ := H.disjoint_lists hu hv hd
    rw [← hC] at hC2k hunion
    have hpart : ∀ w ∈ S, p w = p u → w = u ∨ w = v := by
      intro w hw hpw
      have hsub : ({u, v} : Finset V) ⊆ S.filter (fun w => p w = p u) := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_filter.2 ⟨hu, rfl⟩
        · exact mem_filter.2 ⟨hv, hp.symm⟩
      have heq := eq_of_subset_of_card_le hsub (by rw [h2, card_pair huv])
      have : w ∈ S.filter (fun w => p w = p u) := mem_filter.2 ⟨hw, hpw⟩
      rw [← heq] at this
      simpa using this
    -- a colour of `C` is available at `u` or `v`
    have hpick : ∀ c ∈ C, ∃ z, (z = u ∨ z = v) ∧ c ∈ L z := by
      intro c hc
      rw [← hunion, mem_union] at hc
      rcases hc with hc | hc
      · exact ⟨u, Or.inl rfl, hc⟩
      · exact ⟨v, Or.inr rfl, hc⟩
    have hzR : ∀ z, (z = u ∨ z = v) → z ∈ R := by
      rintro z (rfl | rfl)
      · exact mem_sdiff.2 ⟨hu, hu1⟩
      · exact mem_sdiff.2 ⟨hv, hv1⟩
    -- every colour outside `F` is used by phase 1
    have hCF : C \ F ⊆ V1.image f1 := by
      intro c hc
      rw [mem_sdiff] at hc
      obtain ⟨z, hz, hcz⟩ := hpick c hc.1
      have := move_ii c {z} (singleton_subset_iff.2 (hzR z hz)) hc.2
        (fun z' hz' => by rw [mem_singleton.1 hz']; exact hcz) (fun a ha b hb => by
          rw [mem_singleton.1 ha, mem_singleton.1 hb])
      rw [card_singleton] at this
      obtain ⟨w, hw⟩ := card_pos.1 this
      exact mem_image.2 ⟨w, (mem_filter.1 hw).1, (mem_filter.1 hw).2⟩
    have hCFk : (C \ F).card = k := by rw [card_sdiff_of_subset hFC, hC2k, hFk]; omega
    have himg := card_le_card hCF
    have himg2 : (V1.image f1).card ≤ V1.card := card_image_le
    have hV1S : V1.card + (S \ V1).card = S.card := by
      rw [card_sdiff_of_subset h1.sub]; have := card_le_card h1.sub; omega
    have hSk := H.card_eq
    by_cases hbig : k + 1 ≤ V1.card
    · exact finish_inj (by omega)
    have hV1k : V1.card = k := by omega
    have hinj : Set.InjOn f1 ↑V1 := card_image_iff.1 (by omega)
    -- two vertices of `V1` share a part
    have hsubp : V1.image p ⊆ (S.image p).erase (p u) := by
      intro b hb
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hb
      refine mem_erase.2 ⟨fun hpw => ?_, mem_image_of_mem p (h1.sub hw)⟩
      rcases hpart w (h1.sub hw) hpw with rfl | rfl
      · exact hu1 hw
      · exact hv1 hw
    have hcp := card_le_card hsubp
    rw [card_erase_of_mem (mem_image_of_mem p hu), H.parts] at hcp
    obtain ⟨x, hx, y, hy, hxy, hpxy⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := V1) (t := V1.image p) (by have := H.k_pos; omega)
      (f := p) (fun a ha => mem_image_of_mem p ha)
    obtain ⟨z, hz, hcz⟩ := hpick (f1 x) (Bad.lists_sub x (h1.sub hx) (h1.onl x hx))
    have hz1 : z ∉ V1 := (mem_sdiff.1 (hzR z hz)).2
    have hpz : p z = p u := by rcases hz with rfl | rfl; rfl; exact hp.symm
    set V1' := insert z (V1.erase x)
    set f1' : V → ℕ := fun w => if w = z then f1 x else f1 w
    have hP : P1 S p L F V1' f1' := by
      refine ⟨insert_subset (mem_sdiff.1 (hzR z hz)).1 ((erase_subset _ _).trans h1.sub),
        fun w hw => ?_, fun w hw => ?_, fun a ha b hb hab => ?_⟩
      · by_cases hwz : w = z
        · simp only [f1', hwz, ite_true]; exact hcz
        · simp only [f1', hwz, ite_false]
          exact h1.onl w (mem_of_mem_erase ((mem_insert.1 hw).resolve_left hwz))
      · by_cases hwz : w = z
        · simp only [f1', hwz, ite_true]; exact h1.notF x hx
        · simp only [f1', hwz, ite_false]
          exact h1.notF w (mem_of_mem_erase ((mem_insert.1 hw).resolve_left hwz))
      · by_cases haz : a = z <;> by_cases hbz : b = z <;> simp only [f1', haz, hbz, ite_true,
          ite_false]
        · exact absurd (haz.trans hbz.symm) (fun h => hab (h ▸ rfl))
        · have hb' := (mem_insert.1 hb).resolve_left hbz
          exact fun h => (ne_of_mem_erase hb') (hinj (mem_of_mem_erase hb') hx h.symm)
        · have ha' := (mem_insert.1 ha).resolve_left haz
          exact fun h => (ne_of_mem_erase ha') (hinj (mem_of_mem_erase ha') hx h)
        · exact h1.prp a (mem_of_mem_erase ((mem_insert.1 ha).resolve_left haz)) b
            (mem_of_mem_erase ((mem_insert.1 hb).resolve_left hbz)) hab
    have hcard' : V1'.card = V1.card := by
      rw [card_insert_of_notMem (fun h => hz1 (mem_of_mem_erase h)), card_erase_of_mem hx]
      have := card_pos.2 ⟨x, hx⟩; omega
    have himgE : (V1.erase x).image p = V1.image p := by
      refine subset_antisymm (image_subset_image (erase_subset _ _)) fun b hb => ?_
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hb
      by_cases hwx : w = x
      · subst hwx; exact mem_image.2 ⟨y, mem_erase.2 ⟨Ne.symm hxy, hy⟩, hpxy.symm⟩
      · exact mem_image_of_mem p (mem_erase.2 ⟨hwx, hw⟩)
    have hpzn : p z ∉ V1.image p := fun h => by
      obtain ⟨w, hw, hpw⟩ := mem_image.1 h
      rcases hpart w (h1.sub hw) (hpw.trans hpz) with rfl | rfl
      · exact hu1 hw
      · exact hv1 hw
    have himg' : (V1'.image p).card = (V1.image p).card + 1 := by
      rw [image_insert, himgE, card_insert_of_notMem hpzn]
    have := hmax V1' f1' hP
    unfold mu at this
    rw [hcard', himg'] at this
    omega
  -- phase 2: as many parts as possible, each with `≥ 2` uncoloured vertices, get one colour of `F`
  let Val2 : Finset ℕ → (ℕ → ℕ) → Prop := fun Q φ => Q ⊆ S.image p ∧
    (∀ P ∈ Q, 2 ≤ (R.filter (fun v => p v = P)).card) ∧ Set.InjOn φ ↑Q ∧ (∀ P ∈ Q, φ P ∈ F) ∧
    ∀ v ∈ R, p v ∈ Q → φ (p v) ∈ L v
  obtain ⟨Q, hQ, hQmax⟩ := ((S.image p).powerset.filter (fun Q => ∃ φ, Val2 Q φ)).exists_max_image
    card ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, id, empty_subset _, by simp, by simp, by simp,
      by simp⟩⟩
  obtain ⟨-, φ, hQS, hQ2, hφinj, hφF, hφL⟩ := mem_filter.1 hQ
  have hQmax' : ∀ Q' φ', Val2 Q' φ' → Q'.card ≤ Q.card := fun Q' φ' h =>
    hQmax Q' (mem_filter.2 ⟨mem_powerset.2 h.1, φ', h⟩)
  set U := F \ Q.image φ with hU
  have hQF : Q.image φ ⊆ F := fun c hc => by
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hc; exact hφF P hP
  have hQimg : (Q.image φ).card = Q.card := card_image_of_injOn hφinj
  have hQk : Q.card ≤ k := by rw [← H.parts]; exact card_le_card hQS
  have hUcard : U.card + Q.card = k := by
    rw [hU, card_sdiff_of_subset hQF, hQimg, hFk]; omega
  set V2 := R.filter (fun v => p v ∈ Q) with hV2
  set V3 := R.filter (fun v => p v ∉ Q) with hV3
  have hR23 : V2.card + V3.card = R.card := card_filter_add_card_filter_not _
  have hRcard : V1.card + R.card = S.card := by
    rw [hR, card_sdiff_of_subset h1.sub]; have := card_le_card h1.sub; omega
  have hSk := H.card_eq
  have hV2 : 2 * Q.card ≤ V2.card := by
    rw [card_eq_sum_card_fiberwise (f := p) (s := V2) (t := Q) (fun v hv => (mem_filter.1 hv).2)]
    calc 2 * Q.card = ∑ _P ∈ Q, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun P hP => by
        refine (hQ2 P hP).trans (le_of_eq ?_)
        congr 1; ext v; simp only [mem_filter, hV2]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hP⟩, h2⟩
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  by_cases hA : V3.card ≤ U.card
  · -- third phase: inject the rest into the unused colours
    obtain ⟨ι, hιU, hιinj⟩ := exists_injOn_choice V3 (fun _ => U) (fun _ _ => hA)
    refine hno _ (assemble hFC h1 hφinj hφF hφL ι hιU (fun u hu v hv huv h => ?_)
      (fun v hv => Or.inr fun w hw h => hιinj hw hv h))
    exact huv (by rw [hιinj hu hv h])
  push Not at hA
  -- a part `P'` outside `Q` with at least two uncoloured vertices
  have hlab : V3.image p ⊆ S.image p \ Q := fun b hb => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hb
    rw [hV3, mem_filter, hR, mem_sdiff] at hv
    exact mem_sdiff.2 ⟨mem_image_of_mem p hv.1.1, hv.2⟩
  have hlabc : (S.image p \ Q).card = U.card := by
    rw [card_sdiff_of_subset hQS, H.parts]; omega
  obtain ⟨x, hx, y, hy, hxy, hpxy⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := V3) (t := S.image p \ Q) (by omega) (f := p) (fun a ha => hlab (mem_image_of_mem p ha))
  set P' := p x with hP'
  set R' := R.filter (fun v => p v = P') with hR'
  have hxR : x ∈ R := (mem_filter.1 hx).1
  have hyR : y ∈ R := (mem_filter.1 hy).1
  have hP'Q : P' ∉ Q := (mem_filter.1 hx).2
  have hxR' : x ∈ R' := mem_filter.2 ⟨hxR, rfl⟩
  have hyR' : y ∈ R' := mem_filter.2 ⟨hyR, hpxy.symm⟩
  have hR'2 : 2 ≤ R'.card := by
    have := card_le_card (show ({x, y} : Finset V) ⊆ R' by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption)
    rwa [card_pair hxy] at this
  have hR'V3 : R' ⊆ V3 := fun v hv => by
    rw [hR', mem_filter] at hv
    exact mem_filter.2 ⟨hv.1, hv.2 ▸ hP'Q⟩
  have hQlt : Q.card < k := by
    rw [← H.parts]
    refine card_lt_card ⟨hQS, fun h => hP'Q (h (mem_image_of_mem p (mem_sdiff.1 hxR).1))⟩
  -- maximality of `Q`: no unused colour of `F` is common to `R'`
  have hUmiss : ∀ c ∈ U, ∃ v ∈ R', c ∉ L v := by
    intro c hc
    by_contra hall
    push Not at hall
    have hc' := mem_sdiff.1 hc
    have hne : ∀ P ∈ Q, P ≠ P' := fun P hP h => hP'Q (h ▸ hP)
    have hval : Val2 (insert P' Q) (Function.update φ P' c) := by
      refine ⟨insert_subset (mem_image_of_mem p (mem_sdiff.1 hxR).1) hQS, fun P hP => ?_,
        fun a ha b hb hab => ?_, fun P hP => ?_, fun v hv hvQ => ?_⟩
      · rcases mem_insert.1 hP with rfl | hP
        · exact hR'2
        · exact hQ2 P hP
      · rw [coe_insert, Set.mem_insert_iff] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · rfl
        · rw [Function.update_self, Function.update_of_ne (hne b hb)] at hab
          exact absurd (hab ▸ mem_image_of_mem φ hb) hc'.2
        · rw [Function.update_self, Function.update_of_ne (hne a ha)] at hab
          exact absurd (hab.symm ▸ mem_image_of_mem φ ha) hc'.2
        · rw [Function.update_of_ne (hne a ha),
            Function.update_of_ne (hne b hb)] at hab
          exact hφinj ha hb hab
      · rcases mem_insert.1 hP with rfl | hP
        · rw [Function.update_self]; exact hc'.1
        · rw [Function.update_of_ne (hne P hP)]; exact hφF P hP
      · rcases mem_insert.1 hvQ with h | h
        · rw [h, Function.update_self]; exact hall v (mem_filter.2 ⟨hv, h⟩)
        · rw [Function.update_of_ne (hne _ h)]; exact hφL v hv h
    have := hQmax' _ _ hval
    rw [card_insert_of_notMem hP'Q] at this
    omega
  -- the lists of `R'` have at least `|U|` colours outside `F` (count 1)
  have hLsplit : ∀ v ∈ S, k ≤ (L v \ F).card + (L v ∩ F).card := fun v hv => by
    rw [card_sdiff_add_card_inter]; exact H.lists v hv
  have hR'S : ∀ v ∈ R', v ∈ S := fun v hv => (mem_sdiff.1 (mem_filter.1 hv).1).1
  have hsumL : k * R'.card ≤ ∑ v ∈ R', (L v \ F).card + ∑ v ∈ R', (L v ∩ F).card := by
    rw [← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun v hv => hLsplit v (hR'S v hv)
  have hUF : U ⊆ F := sdiff_subset
  have hsumF : ∑ v ∈ R', (L v ∩ F).card + U.card ≤ k * R'.card := by
    rw [sum_card_inter_eq, ← sum_sdiff hUF]
    have hFU : (F \ U).card = Q.card := by
      rw [card_sdiff_of_subset hUF, hFk]; omega
    have h1 : ∑ c ∈ F \ U, (R'.filter (fun v => c ∈ L v)).card ≤ Q.card * R'.card := by
      rw [← hFU, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun c _ => card_le_card (filter_subset _ _)
    have h2 : ∑ c ∈ U, ((R'.filter (fun v => c ∈ L v)).card + 1) ≤ ∑ _c ∈ U, R'.card := by
      refine sum_le_sum fun c hc => ?_
      obtain ⟨v, hv, hcv⟩ := hUmiss c hc
      have : (R'.filter (fun v => c ∈ L v)).card < R'.card :=
        card_lt_card ⟨filter_subset _ _, fun h => hcv (mem_filter.1 (h hv)).2⟩
      omega
    rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one] at h2
    have : k * R'.card = Q.card * R'.card + U.card * R'.card := by
      rw [← add_mul]; congr 1; omega
    omega
  -- (i) and (ii): those colours are paid for by phase 1, away from `P'`
  set W := V1.filter (fun w => p w ≠ P') with hW
  have hsumW : ∑ v ∈ R', (L v \ F).card ≤ W.card := by
    have heq : ∀ v ∈ R', L v \ F = L v ∩ (C \ F) := fun v hv => by
      ext c; simp only [mem_sdiff, mem_inter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, Bad.lists_sub v (hR'S v hv) h1, h2⟩
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    rw [sum_congr rfl fun v hv => by rw [heq v hv], sum_card_inter_eq]
    refine le_trans (sum_le_sum fun c hc => ?_) (sum_card_fiber_le W f1 (C \ F))
    set Z := R'.filter (fun v => c ∈ L v)
    have hcF := (mem_sdiff.1 hc).2
    have hZR : Z ⊆ R := (filter_subset _ _).trans (filter_subset _ _)
    rcases Z.eq_empty_or_nonempty with hZ | hZ
    · rw [hZ, card_empty]; exact Nat.zero_le _
    have hii := move_ii c Z hZR hcF (fun z hz => (mem_filter.1 hz).2) (fun a ha b hb => by
      rw [(mem_filter.1 (mem_filter.1 ha).1).2, (mem_filter.1 (mem_filter.1 hb).1).2])
    refine hii.trans (le_of_eq ?_)
    congr 1; ext w; simp only [hW, mem_filter]
    constructor
    · rintro ⟨hw, hwc⟩
      obtain ⟨z, hz, hpz⟩ := move_i c Z hZR hcF (fun z hz => (mem_filter.1 hz).2) hZ w hw hwc
      exact ⟨⟨hw, fun h => hpz (by rw [(mem_filter.1 (mem_filter.1 hz).1).2, h])⟩, hwc⟩
    · rintro ⟨⟨hw, -⟩, hwc⟩; exact ⟨hw, hwc⟩
  have hWV1 : W ⊆ V1 := filter_subset _ _
  have hWc := card_le_card hWV1
  have hV1le : V1.card + Q.card ≤ k := by omega
  have hWeq : W = V1 := eq_of_subset_of_card_le hWV1 (by omega)
  -- so `P'` meets no vertex of phase 1, and `R'` is the whole part
  have hR'part : S.filter (fun v => p v = P') = R' := by
    ext v; simp only [hR', hR, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hv, hpv⟩
      refine ⟨⟨hv, fun hv1 => ?_⟩, hpv⟩
      rw [← hWeq] at hv1
      exact (mem_filter.1 hv1).2 hpv
    · rintro ⟨⟨hv, -⟩, hpv⟩; exact ⟨hv, hpv⟩
  have hR'3 : 3 ≤ R'.card := by
    by_contra hlt
    exact claim32 x (hR'S x hxR') y (hR'S y hyR') hxy hpxy (by rw [hR'part]; omega)
      (mem_sdiff.1 hxR).2 (mem_sdiff.1 hyR).2
  -- count 2: some colour of `U` is available at two vertices of `R'`
  have hsumU : U.card < ∑ c ∈ U, (R'.filter (fun v => c ∈ L v)).card := by
    rw [← sum_card_inter_eq]
    have hsplit : ∀ v, (L v ∩ F).card ≤ (L v ∩ U).card + Q.card := fun v => by
      have hsub : L v ∩ F ⊆ (L v ∩ U) ∪ (F \ U) := by
        intro c hc
        rw [mem_inter] at hc
        by_cases hcU : c ∈ U
        · exact mem_union_left _ (mem_inter.2 ⟨hc.1, hcU⟩)
        · exact mem_union_right _ (mem_sdiff.2 ⟨hc.2, hcU⟩)
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      rw [card_sdiff_of_subset hUF, hFk]; omega
    have h1 : ∑ v ∈ R', (L v ∩ F).card ≤ ∑ v ∈ R', (L v ∩ U).card + Q.card * R'.card := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      exact sum_le_sum fun v _ => hsplit v
    have h2 : U.card * 3 ≤ U.card * R'.card := Nat.mul_le_mul_left _ hR'3
    have h3 : k * R'.card = Q.card * R'.card + U.card * R'.card := by
      rw [← add_mul]; congr 1; omega
    have hU0 : 0 < U.card := by omega
    nlinarith
  have hcU : ∃ c ∈ U, 2 ≤ (R'.filter (fun v => c ∈ L v)).card := by
    by_contra hno'
    push Not at hno'
    have : ∑ c ∈ U, (R'.filter (fun v => c ∈ L v)).card ≤ ∑ _c ∈ U, 1 :=
      sum_le_sum fun c hc => by have := hno' c hc; omega
    rw [sum_const, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨c, hcU, hc2⟩ := hcU
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (by omega : 1 < (R'.filter (fun v => c ∈ L v)).card)
  have huR' := (mem_filter.1 hu).1
  have hvR' := (mem_filter.1 hv).1
  have hcu := (mem_filter.1 hu).2
  have hcv := (mem_filter.1 hv).2
  have hu3 := hR'V3 huR'
  have hv3 := hR'V3 hvR'
  have hpuv : p u = p v := by rw [(mem_filter.1 huR').2, (mem_filter.1 hvR').2]
  -- third phase with one doubled colour
  have hV3le : V3.card ≤ U.card + 1 := by omega
  set V3' := V3 \ {u, v} with hV3'
  have hV3'c : V3'.card + 2 = V3.card := by
    rw [hV3', card_sdiff_of_subset (by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption), card_pair huv]
    have := card_le_card (show ({u, v} : Finset V) ⊆ V3 by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption)
    rw [card_pair huv] at this
    omega
  obtain ⟨ι, hιU, hιinj⟩ := exists_injOn_choice V3' (fun _ => U.erase c) (fun _ _ => by
    rw [card_erase_of_mem hcU]; omega)
  set g3 : V → ℕ := fun w => if w = u ∨ w = v then c else ι w with hg3
  have hV3'm : ∀ w ∈ V3, ¬ (w = u ∨ w = v) → w ∈ V3' := fun w hw h => by
    rw [hV3', mem_sdiff]; refine ⟨hw, fun h' => h ?_⟩; simpa using h'
  have hιc : ∀ w ∈ V3', ι w ∈ U ∧ ι w ≠ c := fun w hw => by
    have := hιU w hw; rw [mem_erase] at this; exact ⟨this.2, this.1⟩
  refine hno _ (assemble hFC h1 hφinj hφF hφL g3 (fun w hw => ?_) (fun a ha b hb hab => ?_)
    (fun w hw => ?_))
  · by_cases h : w = u ∨ w = v
    · simp only [hg3, h, ite_true]; exact hcU
    · simp only [hg3, h, ite_false]; exact (hιc w (hV3'm w hw h)).1
  · by_cases ha' : a = u ∨ a = v <;> by_cases hb' : b = u ∨ b = v <;>
      simp only [hg3, ha', hb', ite_true, ite_false]
    · exfalso; apply hab
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp [hpuv]
    · exact fun h => (hιc b (hV3'm b hb hb')).2 h.symm
    · exact fun h => (hιc a (hV3'm a ha ha')).2 h
    · exact fun h => hab (by rw [hιinj (hV3'm a ha ha') (hV3'm b hb hb') h])
  · by_cases h : w = u ∨ w = v
    · left; simp only [hg3, h, ite_true]; rcases h with rfl | rfl <;> assumption
    · right
      intro w' hw' hw'w
      simp only [hg3, h, ite_false] at hw'w
      by_cases h' : w' = u ∨ w' = v
      · simp only [h', ite_true] at hw'w
        exact absurd hw'w.symm (hιc w (hV3'm w hw h)).2
      · simp only [h', ite_false] at hw'w
        exact hιinj (hV3'm w' hw' h') (hV3'm w hw h) hw'w

end Bad

/-! ### NRW Section 4 -/

/-- Labels of the parts with at least two vertices. -/
def nsp (p : V → ℕ) (S : Finset V) : Finset ℕ := (S \ sing p S).image p

/-- The degree of a colour: the number of lists containing it. -/
def deg (S : Finset V) (L : V → Finset ℕ) (c : ℕ) : ℕ := (S.filter (fun v => c ∈ L v)).card

theorem card_sing_add_nsp {S : Finset V} {p : V → ℕ} :
    (sing p S).card + (nsp p S).card = (S.image p).card := by
  have hdisj : Disjoint ((sing p S).image p) (nsp p S) := by
    rw [disjoint_left]
    intro b hb hb'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
    obtain ⟨y, hy, hpy⟩ := mem_image.1 hb'
    rw [mem_sdiff] at hy
    have hxs := mem_filter.1 hx
    exact hy.2 (hxs.2 y hy.1 hpy ▸ hx)
  have hunion : (sing p S).image p ∪ nsp p S = S.image p := by
    rw [nsp, ← image_union, union_sdiff_of_subset (show sing p S ⊆ S from filter_subset _ _)]
  rw [← hunion, card_union_of_disjoint hdisj, card_image_of_injOn sing_injOn]

namespace Bad

variable {n : ℕ} {S : Finset V} {p : V → ℕ} {L : V → Finset ℕ} {k : ℕ}

/-- **NRW Lemmas 2.3 + 3.1.** There are fewer than `k` frequent colours. -/
theorem freq_lt (H : Bad n S p L k) :
    ((S.biUnion L).filter (Freq S p L k)).card < k := by
  classical
  by_contra hle
  push Not at hle
  obtain ⟨F, hF, hFk⟩ := exists_subset_card_eq hle
  obtain ⟨f, hf⟩ := H.nearAcc_exists (hF.trans (filter_subset _ _)) hFk
  exact H.nearAcc_false (fun c hc => (mem_filter.1 (hF hc)).2) hf

/-- Every colour misses a vertex in each part with two or more vertices. -/
theorem nsp_le_miss (H : Bad n S p L k) (c : ℕ) :
    (nsp p S).card ≤ (S.filter (fun v => c ∉ L v)).card := by
  classical
  have hmiss : ∀ P ∈ nsp p S, ∃ v ∈ S, p v = P ∧ c ∉ L v := by
    intro P hP
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hP
    rw [mem_sdiff] at hx
    have hxs : ¬ ∀ y ∈ S, p y = p x → y = x := fun h => hx.2 (mem_filter.2 ⟨hx.1, h⟩)
    push Not at hxs
    obtain ⟨y, hy, hpy, hyx⟩ := hxs
    have := H.no_common hx.1 hy (Ne.symm hyx) hpy.symm c
    push Not at this
    obtain ⟨v, hv, hpv, hcv⟩ := this
    exact ⟨v, hv, hpv, hcv⟩
  have : Nonempty V := ⟨H.nonempty.choose⟩
  choose! w hwS hwp hwc using hmiss
  have hinj : Set.InjOn w ↑(nsp p S) := fun P hP Q hQ h => by
    rw [← hwp P hP, ← hwp Q hQ, h]
  rw [← card_image_of_injOn hinj]
  refine card_le_card fun v hv => ?_
  obtain ⟨P, hP, rfl⟩ := mem_image.1 hv
  exact mem_filter.2 ⟨hwS P hP, hwc P hP⟩

/-- Double counting the lists: if every colour outside `D` has degree at most `a`, then
`k|S| ≤ a|C ∖ D| + (|S| - b)|D|`. -/
theorem deg_count (H : Bad n S p L k) {D : Finset ℕ} (hD : D ⊆ S.biUnion L) {a : ℕ}
    (ha : ∀ c ∈ S.biUnion L \ D, deg S L c ≤ a) :
    k * S.card ≤ a * (S.biUnion L \ D).card + (S.card - (nsp p S).card) * D.card := by
  have h1 : k * S.card ≤ ∑ v ∈ S, (L v ∩ S.biUnion L).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun v hv => ?_
    rw [inter_eq_left.2 (lists_sub v hv)]; exact H.lists v hv
  rw [sum_card_inter_eq, ← sum_sdiff hD] at h1
  have h2 : ∑ c ∈ S.biUnion L \ D, (S.filter (fun v => c ∈ L v)).card ≤
      a * (S.biUnion L \ D).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum ha
  have h3 : ∑ c ∈ D, (S.filter (fun v => c ∈ L v)).card ≤
      (S.card - (nsp p S).card) * D.card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun c _ => ?_
    have := H.nsp_le_miss c
    have := card_filter_add_card_filter_not (s := S) (fun v => c ∈ L v)
    omega
  omega

/-- **NRW Proposition 4.3** (for any minimal counterexample): at least `γ` singletons. -/
theorem gamma_le_sing (H : Bad n S p L k) :
    S.card - (S.biUnion L).card ≤ (sing p S).card := by
  classical
  set C := S.biUnion L with hC
  set F' := C.filter (fun c => k + 1 ≤ deg S L c) with hF'
  have hF'C : F' ⊆ C := filter_subset _ _
  have hF'lt : F'.card < k := by
    refine lt_of_le_of_lt (card_le_card (t := C.filter (Freq S p L k)) fun c hc => ?_) H.freq_lt
    exact mem_filter.2 ⟨(mem_filter.1 hc).1, Or.inl (mem_filter.1 hc).2⟩
  have hcount := H.deg_count hF'C (a := k) fun c hc => by
    have := mem_sdiff.1 hc
    by_contra hlt; push Not at hlt
    exact this.2 (mem_filter.2 ⟨this.1, hlt⟩)
  have hsb := card_sing_add_nsp (S := S) (p := p)
  rw [H.parts] at hsb
  have hSk := H.card_eq
  have hCS := H.card_cols_lt
  rw [card_sdiff_of_subset hF'C] at hcount
  by_contra hlt
  push Not at hlt
  -- `kγ ≤ (k + 1 - b)|F'|` and `k + 1 - b ≤ γ` force `|F'| ≥ k`
  have hF'C' := card_le_card hF'C
  have key : k * (S.card - C.card) ≤ (k + 1 - (nsp p S).card) * F'.card := by
    have e1 : k * (C.card - F'.card) = k * C.card - k * F'.card := Nat.mul_sub k _ _
    have e2 : k * (S.card - C.card) = k * S.card - k * C.card := Nat.mul_sub k _ _
    have e3 : (k + 1 - (nsp p S).card) * F'.card =
        (S.card - (nsp p S).card) * F'.card - k * F'.card := by
      rw [← Nat.sub_mul]; congr 1; omega
    have : k * F'.card ≤ k * C.card := Nat.mul_le_mul_left _ hF'C'
    have : k * F'.card ≤ (S.card - (nsp p S).card) * F'.card :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have h4 : (k + 1 - (nsp p S).card) * F'.card ≤ (S.card - C.card) * F'.card :=
    Nat.mul_le_mul_right _ (by omega)
  have h5 : k * (S.card - C.card) ≤ (S.card - C.card) * F'.card := key.trans h4
  have h6 : 0 < S.card - C.card := by omega
  rw [mul_comm] at h5
  have := Nat.le_of_mul_le_mul_left h5 h6
  omega

end Bad

/-- NRW Section 4: the list assignment is maximal (adding any colour makes it colourable). -/
def Maxl (S : Finset V) (p : V → ℕ) (L : V → Finset ℕ) : Prop :=
  ∀ v ∈ S, ∀ c ∈ S.biUnion L, c ∉ L v → Good p (Function.update L v (insert c (L v))) S

namespace Bad

variable {n : ℕ} {S : Finset V} {p : V → ℕ} {L : V → Finset ℕ} {k : ℕ}

theorem exists_maxl (H : Bad n S p L k) : ∃ L', Bad n S p L' k ∧ Maxl S p L' := by
  classical
  set C := S.biUnion L with hC
  have main : ∀ m (L' : V → Finset ℕ), Bad n S p L' k → (∀ v ∈ S, L' v ⊆ C) →
      C ⊆ S.biUnion L' → S.card * C.card - ∑ v ∈ S, (L' v).card ≤ m →
      ∃ L'', Bad n S p L'' k ∧ Maxl S p L'' := by
    intro m
    induction m with
    | zero =>
      intro L' H' hsub hsup hm
      refine ⟨L', H', fun v hv c hc hcv => ?_⟩
      exfalso
      have hlt : (L' v).card < C.card :=
        card_lt_card ⟨hsub v hv, fun h => hcv (h (biUnion_subset.2 hsub hc))⟩
      have : ∑ w ∈ S, (L' w).card < S.card * C.card := by
        rw [← smul_eq_mul, ← sum_const]
        exact sum_lt_sum (fun w hw => card_le_card (hsub w hw)) ⟨v, hv, hlt⟩
      omega
    | succ m ih =>
      intro L' H' hsub hsup hm
      by_cases hM : Maxl S p L'
      · exact ⟨L', H', hM⟩
      simp only [Maxl, not_forall] at hM
      obtain ⟨v, hv, c, hc, hcv, hng⟩ := hM
      set L'' := Function.update L' v (insert c (L' v)) with hL''
      have hL''v : L'' v = insert c (L' v) := by simp [hL'']
      have hL''w : ∀ w, w ≠ v → L'' w = L' w := fun w hw => by simp [hL'', hw]
      have hsub' : ∀ w, L' w ⊆ L'' w := fun w => by
        by_cases hw : w = v
        · subst hw; rw [hL''v]; exact subset_insert _ _
        · rw [hL''w w hw]
      have hcC : c ∈ C := biUnion_subset.2 hsub hc
      refine ih L'' ⟨H'.ih, H'.card_le, H'.parts, H'.small,
        fun w hw => (H'.lists w hw).trans (card_le_card (hsub' w)), hng⟩ (fun w hw => ?_)
        (hsup.trans (biUnion_mono fun w _ => hsub' w)) ?_
      · by_cases hwv : w = v
        · subst hwv; rw [hL''v]; exact insert_subset hcC (hsub w hw)
        · rw [hL''w w hwv]; exact hsub w hw
      · have hsum : ∑ w ∈ S, (L'' w).card = ∑ w ∈ S, (L' w).card + 1 := by
          rw [← add_sum_erase _ _ hv, ← add_sum_erase _ _ hv, hL''v, card_insert_of_notMem hcv,
            sum_congr rfl fun w hw => by rw [hL''w w (ne_of_mem_erase hw)]]
          ring
        omega
  exact main _ L H (fun v hv => lists_sub v hv) subset_rfl le_rfl

/-- Adding a colour to a singleton's list yields a near-acceptable colouring. -/
theorem near_of_add (H : Bad n S p L k) (hM : Maxl S p L) {x : V} (hx : x ∈ sing p S) {c : ℕ}
    (hcC : c ∈ S.biUnion L) (hcx : c ∉ L x) : ∃ f, NearAcc S p L (· = c) f := by
  have hxS : x ∈ S := (mem_filter.1 hx).1
  obtain ⟨col, hcol, hcolp⟩ := hM x hxS c hcC hcx
  have hother : ∀ v, v ≠ x → Function.update L x (insert c (L x)) v = L v := fun v hv => by
    simp [hv]
  have hcolx : col x = c := by
    have := hcol x hxS
    rw [Function.update_self, mem_insert] at this
    rcases this with h | h
    · exact h
    · exfalso
      refine H.bad ⟨col, fun v hv => ?_, hcolp⟩
      by_cases hvx : v = x
      · subst hvx; exact h
      · have := hcol v hv; rwa [hother v hvx] at this
  refine ⟨col, ⟨fun v hv => ?_, hcolp, fun v hv => ?_⟩⟩
  · by_cases hvx : v = x
    · subst hvx; rw [hcolx]; exact hcC
    · have := hcol v hv; rw [hother v hvx] at this; exact lists_sub v hv this
  · by_cases hvx : v = x
    · subst hvx; right; exact ⟨hcolx, fun w hw hwv => sing_alone hcolp hx w hw hwv⟩
    · left; have := hcol v hv; rwa [hother v hvx] at this

/-- **NRW Lemma 4.1.** A frequent colour is on every singleton's list. -/
theorem freq_mem_sing (H : Bad n S p L k) (hM : Maxl S p L) {c : ℕ} (hcC : c ∈ S.biUnion L)
    (hc : Freq S p L k c) : ∀ x ∈ sing p S, c ∈ L x := by
  intro x hx
  by_contra hcx
  obtain ⟨f, hf⟩ := H.near_of_add hM hx hcC hcx
  exact H.nearAcc_false (fun c' (hc' : c' = c) => hc' ▸ hc) hf

/-- **NRW Corollary 4.5** (easy half). A colour on every singleton's list is frequent. -/
theorem freq_of_sing (H : Bad n S p L k) {c : ℕ} (h : ∀ x ∈ sing p S, c ∈ L x) :
    Freq S p L k c := by
  right
  rw [filter_true_of_mem h]
  exact H.gamma_le_sing

/-- **NRW Lemma 4.6.** Fewer frequent colours than parts with two or more vertices. -/
theorem freq_lt_nsp (H : Bad n S p L k) (hM : Maxl S p L) :
    ((S.biUnion L).filter (Freq S p L k)).card < (nsp p S).card := by
  classical
  have hsb := card_sing_add_nsp (S := S) (p := p)
  rw [H.parts] at hsb
  set C := S.biUnion L with hC
  set Sg := sing p S with hSg
  by_contra hle
  push Not at hle
  obtain ⟨Ab, hAb, hAbc⟩ := exists_subset_card_eq hle
  have hAbC : Ab ⊆ C := hAb.trans (filter_subset _ _)
  have hAbsing : ∀ c ∈ Ab, ∀ x ∈ Sg, c ∈ L x := fun c hc =>
    H.freq_mem_sing hM (hAbC hc) (mem_filter.1 (hAb hc)).2
  rcases Sg.eq_empty_or_nonempty with hSge | ⟨x0, hx0⟩
  · -- no singletons: `b = k` frequent colours already
    rw [hSge, card_empty] at hsb
    have : (C.filter (Freq S p L k)).card < k := H.freq_lt
    omega
  have hSgS : Sg ⊆ S := filter_subset _ _
  -- private colours for the singletons, outside `Ab`
  obtain ⟨c, hcL, hcinj⟩ := exists_injOn_choice Sg (fun x => L x \ Ab) fun x hx => by
    have h1 := H.lists x (hSgS hx)
    have h2 := card_le_card (show L x ∩ Ab ⊆ Ab from inter_subset_right)
    have h3 := card_sdiff_add_card_inter (L x) Ab
    omega
  set Ak := Ab ∪ Sg.image c with hAk
  have hdisj : Disjoint Ab (Sg.image c) := by
    rw [disjoint_right]; intro d hd hdA
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hd
    exact (mem_sdiff.1 (hcL x hx)).2 hdA
  have hAkcard : Ak.card = k := by
    rw [hAk, card_union_of_disjoint hdisj, card_image_of_injOn hcinj, hAbc]; omega
  have hAksub : ∀ x ∈ Sg, Ak ⊆ L x ∪ C := fun x hx d hd => by
    rcases mem_union.1 hd with hd | hd
    · exact mem_union_left _ (hAbsing d hd x hx)
    · exact mem_union_right _ (by
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hd
        exact lists_sub y (hSgS hy) (mem_sdiff.1 (hcL y hy)).1)
  set L' : V → Finset ℕ := fun v => if v ∈ Sg then Ak else L v with hL'
  -- `L'` is colourable
  have hgood' : Good p L' S := by
    by_contra hbad'
    have H' : Bad n S p L' k := ⟨H.ih, H.card_le, H.parts, H.small, fun v hv => by
      by_cases hvs : v ∈ Sg
      · simp only [hL', hvs, ite_true]; omega
      · simp only [hL', hvs, ite_false]; exact H.lists v hv, hbad'⟩
    have hAkC' : Ak ⊆ S.biUnion L' := fun d hd =>
      mem_biUnion.2 ⟨x0, hSgS hx0, by simp only [hL', hx0, ite_true]; exact hd⟩
    have hfreq : ∀ d ∈ Ak, Freq S p L' k d := fun d hd => H'.freq_of_sing fun x hx => by
      simp only [hL', show x ∈ Sg from hx, ite_true]; exact hd
    have := H'.freq_lt
    have := card_le_card (show Ak ⊆ (S.biUnion L').filter (Freq S p L' k) from
      fun d hd => mem_filter.2 ⟨hAkC' hd, hfreq d hd⟩)
    omega
  obtain ⟨col', hcol', hcolp'⟩ := hgood'
  -- recolour the singletons injectively inside `D = col'(Sg)`
  set D := Sg.image col' with hD
  have hcol'inj : Set.InjOn col' ↑Sg := fun x hx y hy h => by
    by_contra hxy
    exact hcolp' x (hSgS hx) y (hSgS hy) (fun hp => hxy ((mem_filter.1 hy).2 x (hSgS hx) hp)) h
  have hDcard : D.card = Sg.card := card_image_of_injOn hcol'inj
  have hDAk : D ⊆ Ak := fun d hd => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hd
    have := hcol' x (hSgS hx); simpa [hL', show x ∈ Sg from hx] using this
  set S' := Sg.filter (fun x => c x ∈ D) with hS'
  have hS'img : S'.image c = D \ Ab := by
    ext d; simp only [mem_image, mem_sdiff, hS', mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, hcx⟩, rfl⟩; exact ⟨hcx, (mem_sdiff.1 (hcL x hx)).2⟩
    · rintro ⟨hdD, hdA⟩
      rcases mem_union.1 (hDAk hdD) with h | h
      · exact absurd h hdA
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 h; exact ⟨x, ⟨hx, hdD⟩, rfl⟩
  have hS'card : S'.card = (D \ Ab).card := by
    rw [← hS'img, card_image_of_injOn (hcinj.mono (coe_subset.2 (filter_subset _ _)))]
  have hrest : (Sg \ S').card ≤ (D ∩ Ab).card := by
    have h1 := card_sdiff_add_card_inter D Ab
    rw [card_sdiff_of_subset (show S' ⊆ Sg from filter_subset _ _)]
    omega
  obtain ⟨π, hπ, hπinj⟩ := exists_injOn_choice (Sg \ S') (fun _ => D ∩ Ab) fun _ _ => hrest
  set σ : V → ℕ := fun x => if x ∈ S' then c x else π x with hσ
  have hσD : ∀ x ∈ Sg, σ x ∈ D := fun x hx => by
    by_cases h : x ∈ S'
    · simp only [hσ, h, ite_true]; exact (mem_filter.1 h).2
    · simp only [hσ, h, ite_false]; exact (mem_inter.1 (hπ x (mem_sdiff.2 ⟨hx, h⟩))).1
  have hσinj : Set.InjOn σ ↑Sg := by
    intro x hx y hy hxy
    by_cases hxS : x ∈ S' <;> by_cases hyS : y ∈ S' <;> simp only [hσ, hxS, hyS, ite_true,
      ite_false] at hxy
    · exact hcinj hx hy hxy
    · exact absurd (hxy ▸ (mem_inter.1 (hπ y (mem_sdiff.2 ⟨hy, hyS⟩))).2)
        (mem_sdiff.1 (hcL x hx)).2
    · exact absurd (hxy.symm ▸ (mem_inter.1 (hπ x (mem_sdiff.2 ⟨hx, hxS⟩))).2)
        (mem_sdiff.1 (hcL y hy)).2
    · exact hπinj (mem_sdiff.2 ⟨hx, hxS⟩) (mem_sdiff.2 ⟨hy, hyS⟩) hxy
  refine H.bad ⟨fun v => if v ∈ Sg then σ v else col' v, fun v hv => ?_, fun u hu v hv huv => ?_⟩
  · by_cases hvs : v ∈ Sg
    · simp only [hvs, ite_true]
      by_cases h : v ∈ S'
      · simp only [hσ, h, ite_true]; exact (mem_sdiff.1 (hcL v hvs)).1
      · simp only [hσ, h, ite_false]
        exact hAbsing _ (mem_inter.1 (hπ v (mem_sdiff.2 ⟨hvs, h⟩))).2 v hvs
    · simp only [hvs, ite_false]
      have := hcol' v hv; simpa [hL', hvs] using this
  · -- a non-singleton's colour is not in `D`
    have hnotD : ∀ w ∈ S, w ∉ Sg → col' w ∉ D := fun w hw hws hwD => by
      obtain ⟨x, hx, hxw⟩ := mem_image.1 hwD
      refine hcolp' x (hSgS hx) w hw (fun hp => hws ?_) hxw
      have := (mem_filter.1 hx).2 w hw hp.symm
      rw [this]; exact hx
    by_cases hus : u ∈ Sg <;> by_cases hvs : v ∈ Sg <;> simp only [hus, hvs, ite_true, ite_false]
    · exact fun h => huv (by rw [hσinj hus hvs h])
    · exact fun h => hnotD v hv hvs (h ▸ hσD u hus)
    · exact fun h => hnotD u hu hus (h.symm ▸ hσD v hvs)
    · exact hcolp' u hu v hv huv

end Bad

namespace Bad

variable {n : ℕ} {S : Finset V} {p : V → ℕ} {L : V → Finset ℕ} {k : ℕ}

/-- **NRW Corollary 4.7.** Parts with two or more vertices have at least three. -/
theorem nsp_three (H : Bad n S p L k) :
    ∀ P ∈ nsp p S, 3 ≤ (S.filter (fun v => p v = P)).card := by
  classical
  intro P hP
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hP
  rw [mem_sdiff] at hx
  have hxs : ¬ ∀ y ∈ S, p y = p x → y = x := fun h => hx.2 (mem_filter.2 ⟨hx.1, h⟩)
  push Not at hxs
  obtain ⟨y, hy, hpy, hyx⟩ := hxs
  have h2 : 2 ≤ (S.filter (fun v => p v = p x)).card := by
    have := card_le_card (show ({x, y} : Finset V) ⊆ S.filter (fun v => p v = p x) by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.2 ⟨hx.1, rfl⟩
      · exact mem_filter.2 ⟨hy, hpy⟩)
    rwa [card_pair (Ne.symm hyx)] at this
  by_contra hlt
  have h2' : (S.filter (fun v => p v = p x)).card = 2 := by omega
  have hd := H.disjoint_of_pair hx.1 hy (Ne.symm hyx) hpy.symm h2'
  have hC2k := (H.disjoint_lists hx.1 hy hd).1
  have hSk := H.card_eq
  have hγ := H.gamma_le_sing
  obtain ⟨x0, hx0⟩ : (sing p S).Nonempty := card_pos.1 (by omega)
  have hx0S : x0 ∈ S := (mem_filter.1 hx0).1
  have hfreq : L x0 ⊆ (S.biUnion L).filter (Freq S p L k) := fun c hc => by
    refine mem_filter.2 ⟨lists_sub x0 hx0S hc, Or.inr ?_⟩
    have : 1 ≤ ((sing p S).filter (fun v => c ∈ L v)).card :=
      card_pos.2 ⟨x0, mem_filter.2 ⟨hx0, hc⟩⟩
    omega
  have := card_le_card hfreq
  have := H.lists x0 hx0S
  have := H.freq_lt
  omega

/-- **NRW Corollary 4.8.** `|sing| + 3b ≤ |S|`. -/
theorem sing_add_three_nsp (H : Bad n S p L k) :
    (sing p S).card + 3 * (nsp p S).card ≤ S.card := by
  have hsub : sing p S ⊆ S := filter_subset _ _
  have hsplit := card_sdiff_add_card_eq_card hsub
  have h3 := mul_parts_le p (S \ sing p S) 3 fun P hP => by
    refine (H.nsp_three P hP).trans (le_of_eq ?_)
    congr 1; ext v; simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hv, hpv⟩
      refine ⟨⟨hv, fun hvs => ?_⟩, hpv⟩
      obtain ⟨x, hx, hpx⟩ := mem_image.1 hP
      rw [mem_sdiff] at hx
      have := (mem_filter.1 hvs).2 x hx.1 (hpx.trans hpv.symm)
      exact hx.2 (this ▸ hvs)
    · rintro ⟨⟨hv, -⟩, hpv⟩; exact ⟨hv, hpv⟩
  rw [← nsp] at h3
  omega

/-- **NRW Proposition 4.9.** For a colour `c` missing from some singleton's list, a set `X` of
singletons with `|X| ≥ |sing| - γ + 1` whose lists together have at most `2k - deg c` colours. -/
theorem exists_X (H : Bad n S p L k) (hM : Maxl S p L) {c : ℕ} (hcC : c ∈ S.biUnion L)
    (hc : ¬ ∀ x ∈ sing p S, c ∈ L x) :
    ∃ X ⊆ sing p S, (sing p S).card + 1 ≤ X.card + (S.card - (S.biUnion L).card) ∧
      (X.biUnion L).card + deg S L c + 1 ≤ S.card := by
  classical
  push Not at hc
  obtain ⟨x, hx, hcx⟩ := hc
  obtain ⟨f, hf⟩ := H.near_of_add hM hx hcC hcx
  obtain ⟨g, hS, hoff, T, hT, hlt, hmax⟩ := H.nearAcc_data hf
  obtain ⟨m, hminj, hm⟩ := match_outside hT hmax
  obtain ⟨c0, hc0T, hc0N, v, hv, hgv, hc0v⟩ := exists_off hT hlt
  have hc0 : c0 = c := hgv ▸ hoff v hv (hgv ▸ hc0v)
  subst hc0
  set N := T.biUnion (com S L g) with hN
  -- each class of `T` has a vertex missing `c0`
  have hw : ∀ d ∈ T, ∃ w ∈ S, g w = d ∧ c0 ∉ L w := by
    intro d hd
    have hnot : c0 ∉ com S L g d := fun h => hc0N (mem_biUnion.2 ⟨d, hd, h⟩)
    rw [com, mem_filter, not_and] at hnot
    have := hnot hcC
    push Not at this
    exact this
  have : Nonempty V := ⟨v⟩
  choose! w hwS hwg hwc using hw
  have hinj : Set.InjOn w ↑T := fun d hd d' hd' h => by
    rw [← hwg d hd, ← hwg d' hd', h]
  have hTmiss : T.card ≤ (S.filter (fun u => c0 ∉ L u)).card := by
    rw [← card_image_of_injOn hinj]
    refine card_le_card fun u hu => ?_
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hu
    exact mem_filter.2 ⟨hwS d hd, hwc d hd⟩
  have hdeg := card_filter_add_card_filter_not (s := S) (fun u => c0 ∈ L u)
  set X := (sing p S).filter (fun y => g y ∈ T) with hX
  refine ⟨X, filter_subset _ _, ?_, ?_⟩
  · by_contra hlt'
    push Not at hlt'
    have hY := card_filter_add_card_filter_not (s := sing p S) (fun y => g y ∈ T)
    exact H.claim24 hS m hminj hm (X := (sing p S).filter (fun y => g y ∉ T)) (filter_subset _ _)
      (fun y hy => (mem_filter.1 hy).2) (by rw [← hX] at hY; omega)
  · have hXN : X.biUnion L ⊆ N := by
      intro d hd
      obtain ⟨y, hy, hdy⟩ := mem_biUnion.1 hd
      have hy' := mem_filter.1 hy
      exact mem_biUnion.2 ⟨g y, hy'.2, mem_filter.2 ⟨lists_sub y (mem_filter.1 hy'.1).1 hdy,
        fun u hu hgu => (sing_alone hS.prp hy'.1 u hu hgu) ▸ hdy⟩⟩
    have := card_le_card hXN
    unfold deg
    omega

end Bad


/-- The final arithmetic of NRW Propositions 4.12 and 4.13, with `a = k + 1 - b` and
`β = k - deg c*`. -/
theorem ohba_arith (K B G Z Dd X s Y : ℤ) (h1 : s + B = K) (h2 : 1 ≤ G) (h2' : G ≤ s)
    (h3 : s + 3 * B ≤ 2 * K + 1) (h4 : Z + 1 ≤ B) (h4' : 0 ≤ Z) (h5 : Dd ≤ K) (h5' : 0 ≤ Dd)
    (h6 : K * (2 * K + 1) ≤ Dd * (2 * K + 1 - G - Z) + (2 * K + 1 - B) * Z)
    (h7 : s + 1 ≤ X + G) (h8 : Y + Z + Dd + 1 ≤ 2 * K + 1) (h9 : X * (K - Z) ≤ (G - 1) * Y) :
    False := by
  -- a = K + 1 - B, β = K - Dd
  set a := K + 1 - B with ha
  set β := K - Dd with hβ
  have hK : 0 < K := by linarith
  have hβ0 : 0 ≤ β := by linarith
  -- S3: β (2K+1-G-Z) ≤ a Z - K G
  have S3 : β * (2 * K + 1 - G - Z) ≤ a * Z - K * G := by nlinarith
  have S3' : β * (2 * K + 2 - G - B) ≤ β * (2 * K + 1 - G - Z) := by nlinarith
  have S4 : a * Z ≤ a * (B - 1) := by nlinarith
  have S5 : 2 * (B - 1) ≤ K - 1 := by linarith
  have S6 : 2 * β * (2 * K + 2 - G - B) ≤ K * (a - 2 * G) - a := by nlinarith
  have S7 : 2 * β * K ≤ 2 * β * (2 * K + 2 - G - B) := by nlinarith
  have S8 : 2 * β < a - 2 * G := by
    by_contra hc
    push Not at hc
    nlinarith
  -- final
  have hW : a ≤ K - Z := by linarith
  have hXa : a - G ≤ X := by linarith
  have hYb : Y ≤ K + β - Z := by linarith
  have F1 : (a - G) * (K - Z) ≤ (G - 1) * (K + β - Z) := by
    have := mul_le_mul_of_nonneg_left hYb (by linarith : (0:ℤ) ≤ G - 1)
    have := mul_le_mul_of_nonneg_right hXa (by linarith : (0:ℤ) ≤ K - Z)
    linarith
  have F2 : (a - 2 * G + 1) * (K - Z) ≤ (G - 1) * β := by
    have e1 : (a - 2 * G + 1) * (K - Z) = (a - G) * (K - Z) - (G - 1) * (K - Z) := by ring
    have e2 : (G - 1) * (K + β - Z) = (G - 1) * (K - Z) + (G - 1) * β := by ring
    linarith
  have F3 : (a - 2 * G + 1) * a ≤ (a - 2 * G + 1) * (K - Z) := by nlinarith
  have F4 : 2 * ((G - 1) * β) ≤ (G - 1) * (a - 2 * G - 1) := by nlinarith
  have F5 : (G - 1) * (a - 2 * G - 1) < 2 * ((a - 2 * G + 1) * a) := by nlinarith
  linarith

/-- **Main step.** There is no minimal counterexample. -/
theorem Bad.false {n : ℕ} {S : Finset V} {p : V → ℕ} {L : V → Finset ℕ} {k : ℕ}
    (H : Bad n S p L k) : False := by
  classical
  obtain ⟨L', H', hM⟩ := H.exists_maxl
  set C := S.biUnion L' with hC
  set Fq := C.filter (Freq S p L' k) with hFq
  have hz : Fq.card < (nsp p S).card := H'.freq_lt_nsp hM
  have hsb : (sing p S).card + (nsp p S).card = k := by
    rw [← H'.parts]; exact card_sing_add_nsp
  have hγ1 : C.card < S.card := H'.card_cols_lt
  have hγs : S.card - C.card ≤ (sing p S).card := H'.gamma_le_sing
  have h3 := H'.sing_add_three_nsp
  have hSk := H'.card_eq
  have hk := H'.k_pos
  have hFqC : Fq ⊆ C := filter_subset _ _
  have hFqc := card_le_card hFqC
  -- a non-frequent colour of maximum degree
  have hne : (C \ Fq).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hFqC]; omega
  obtain ⟨cs, hcs, hcsmax⟩ := (C \ Fq).exists_max_image (deg S L') hne
  have hcsC : cs ∈ C := (mem_sdiff.1 hcs).1
  have hcsF : ¬ Freq S p L' k cs := fun h => (mem_sdiff.1 hcs).2 (mem_filter.2 ⟨hcsC, h⟩)
  have hdk : deg S L' cs ≤ k := by
    by_contra h; push Not at h; exact hcsF (Or.inl h)
  have I1 := H'.deg_count hFqC (a := deg S L' cs) fun c hc => hcsmax c hc
  rw [card_sdiff_of_subset hFqC] at I1
  -- NRW Proposition 4.9 for `cs`
  have hnot : ¬ ∀ x ∈ sing p S, cs ∈ L' x := fun h => hcsF (H'.freq_of_sing h)
  obtain ⟨X, hXs, hXc0, hXL⟩ := H'.exists_X hM hcsC hnot
  have hXc : (sing p S).card + 1 ≤ X.card + (S.card - C.card) := hXc0
  have hFqsing : ∀ c ∈ Fq, ∀ x ∈ sing p S, c ∈ L' x := fun c hc =>
    H'.freq_mem_sing hM (mem_filter.1 hc).1 (mem_filter.1 hc).2
  obtain ⟨x0, hx0⟩ : X.Nonempty := card_pos.1 (by omega)
  have hFqX : Fq ⊆ X.biUnion L' := fun c hc =>
    mem_biUnion.2 ⟨x0, hx0, hFqsing c hc x0 (hXs hx0)⟩
  set Y := X.biUnion L' \ Fq with hY
  have hYc : Y.card + Fq.card = (X.biUnion L').card := card_sdiff_add_card_eq_card hFqX
  have hXS : ∀ x ∈ X, x ∈ S := fun x hx => (mem_filter.1 (hXs hx)).1
  -- counting the incidences between `X` and `Y`
  have hlow : X.card * (k - Fq.card) ≤ ∑ x ∈ X, (L' x ∩ Y).card := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    have heq : L' x ∩ Y = L' x \ Fq := by
      ext c; simp only [hY, mem_inter, mem_sdiff, mem_biUnion]
      constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, ⟨x, hx, h1⟩, h2⟩
    rw [heq, card_sdiff_of_subset fun c hc => hFqsing c hc x (hXs hx)]
    have := H'.lists x (hXS x hx)
    omega
  have hhigh : ∑ x ∈ X, (L' x ∩ Y).card ≤ (S.card - C.card - 1) * Y.card := by
    rw [sum_card_inter_eq, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun c hc => ?_
    have hcC : c ∈ C := biUnion_subset_biUnion_of_subset_left L' (fun x hx => hXS x hx)
      (mem_sdiff.1 hc).1
    have hcnF : ¬ Freq S p L' k c := fun h => (mem_sdiff.1 hc).2 (mem_filter.2 ⟨hcC, h⟩)
    have hlt : ((sing p S).filter (fun v => c ∈ L' v)).card < S.card - C.card := by
      by_contra h; push Not at h; exact hcnF (Or.inr h)
    have := card_le_card (filter_subset_filter (fun v => c ∈ L' v) hXs)
    omega
  have hfin := hlow.trans hhigh
  -- the final arithmetic
  obtain ⟨g, hg⟩ : ∃ g, S.card = C.card + g := ⟨S.card - C.card, by omega⟩
  rw [hg, Nat.add_sub_cancel_left] at hfin hγs hXc
  have hz' : Fq.card ≤ k := by omega
  have hb : (nsp p S).card ≤ S.card := by omega
  refine ohba_arith k (nsp p S).card g Fq.card (deg S L' cs) X.card (sing p S).card Y.card
    (by omega) (by omega) (by exact_mod_cast hγs) (by omega) (by omega) (by positivity)
    (by exact_mod_cast hdk)
    (by positivity) ?_ (by omega) (by omega) ?_
  · have e1 : ((C.card - Fq.card : ℕ) : ℤ) = 2 * k + 1 - g - Fq.card := by
      rw [Nat.cast_sub hFqc]; omega
    have e2 : ((S.card - (nsp p S).card : ℕ) : ℤ) = 2 * k + 1 - (nsp p S).card := by
      rw [Nat.cast_sub hb]; omega
    have := (Nat.cast_le (α := ℤ)).2 I1
    push_cast at this
    rw [e1, e2, hSk] at this
    push_cast at this
    linarith
  · have e1 : ((k - Fq.card : ℕ) : ℤ) = k - Fq.card := by rw [Nat.cast_sub hz']
    have e2 : ((g - 1 : ℕ) : ℤ) = g - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have := (Nat.cast_le (α := ℤ)).2 hfin
    push_cast at this
    rw [e1, e2] at this
    linarith

theorem ohbaLE : ∀ n, OhbaLE V n := by
  intro n
  induction n with
  | zero =>
    intro S p L k hS _ _ _
    rw [Nat.le_zero, card_eq_zero] at hS
    subst hS
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ n ih =>
    intro S p L k hS hk h2k hL
    by_contra hbad
    by_cases hSk : S.card ≤ k
    · obtain ⟨c, hc, hinj⟩ := exists_injOn_choice S L fun v hv => hSk.trans (hL v hv)
      exact hbad (good_of_injOn c hc hinj)
    rw [not_le] at hSk
    obtain ⟨p', hp'k, hp'⟩ :=
      exists_refine S k hSk.le (k - (S.image p).card) p (by omega)
    exact Bad.false ⟨ih, hS, hp'k, h2k, hL, fun h => hbad (h.mono hp')⟩

end OhbaFC

namespace OhbaConjecture

open SimpleGraph

variable {V : Type*}

/-- `G` is **`k`-choosable** if for every assignment `L` of a list of `k` colours to each
vertex there is a proper colouring `c` with `c v ∈ L v` for all `v`. -/
def Choosable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) →
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

/-- The **choice number** (list chromatic number) `ch(G)`: the least `k` for which `G` is
`k`-choosable. -/
noncomputable def choiceNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | Choosable G k}

/--
**Ohba's conjecture (2002), proved by Noel, Reed and Wu (2015).**

Every graph $G$ with at most $2\chi(G) + 1$ vertices is *chromatic-choosable*: it is
$\chi(G)$-choosable, so its choice number equals its chromatic number.
-/
theorem ohba_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (Fintype.card V : ℕ∞) ≤ 2 * G.chromaticNumber + 1 →
      Choosable G G.chromaticNumber.toNat := by
  intro V _ _ G _ hcard L hL
  set χ := G.chromaticNumber.toNat with hχ
  have hcol : G.Colorable χ := G.colorable_chromaticNumber_of_fintype
  have hle : G.chromaticNumber ≤ χ := hcol.chromaticNumber_le
  have hcard' : Fintype.card V ≤ 2 * χ + 1 := by
    have : (Fintype.card V : ℕ∞) ≤ 2 * (χ : ℕ∞) + 1 :=
      hcard.trans (by gcongr)
    exact_mod_cast this
  obtain ⟨col⟩ := hcol
  let p : V → ℕ := fun v => (col v : ℕ)
  have hparts : ((Finset.univ : Finset V).image p).card ≤ χ := by
    refine (Finset.card_le_card (t := Finset.range χ) ?_).trans (by simp)
    intro a ha
    simp only [Finset.mem_image] at ha
    obtain ⟨v, -, rfl⟩ := ha
    simp [p]
  obtain ⟨c, hc, hcp⟩ := OhbaFC.ohbaLE (Fintype.card V) Finset.univ p L χ (by simp) hparts
    (by simpa using hcard') (fun v _ => (hL v).ge)
  refine ⟨c, fun v => hc v (Finset.mem_univ v), fun u v huv => ?_⟩
  refine hcp u (Finset.mem_univ u) v (Finset.mem_univ v) ?_
  intro h
  exact col.valid huv (Fin.ext h)

end OhbaConjecture
