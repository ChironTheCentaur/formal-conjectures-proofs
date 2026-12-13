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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Erdős Problem 1015: Monochromatic Clique Partition Bounds

Proves all three quantitative bounds in `ErdosProblems/1015.lean`:
- `Erdos1015.erdos_1015.variants.upper`: `f t n ≤ 4 ^ t` (via Erdős–Szekeres Ramsey bound)
- `Erdos1015.erdos_1015.variants.linear`: `¬ ∃ C, ∀ t ≥ 1, ∀ᶠ n, f t n ≤ C * t`
- `Erdos1015.erdos_1015.variants.root`: `¬ ∀ ε > 0, ∀ᶠ t, ∀ᶠ n, (f t n)^(1/t) ≤ 1 + ε`
  (both via the Ramsey lower bound `f t n ≥ 2 ^ ((t - 3) / 2)` for `t ≥ 4, n ≥ 2 ^ ((t - 3) / 2)`).
-/

@[expose] public section

open Filter

namespace Erdos1015

/--
`CanLeave t n b` means that in any two-colouring of the edges of `K_n` there are vertex disjoint
monochromatic copies of `K_t` (not necessarily of the same colour) that cover all but at most `b`
vertices.
-/
def CanLeave (t n b : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ∃ P : Finset (Finset (Fin n)),
    (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
    (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
    n - (P.biUnion id).card ≤ b

/--
`f t n` is the minimal `b` such that, in any two-colouring of the edges of `K_n`, the vertices
can be covered by vertex disjoint monochromatic copies of `K_t` with at most `b` vertices
remaining.
-/
noncomputable def f (t n : ℕ) : ℕ :=
  sInf {b | CanLeave t n b}

/-! ### Part 1: Erdős–Szekeres Ramsey upper bound and greedy clique packing -/

/-- Erdős–Szekeres bound: any 2-colouring on a finite vertex set of size `≥ Nat.choose (a + b) a`
contains a red `K_a` or a blue `K_b`. -/
private theorem erdos_szekeres_clique :
    ∀ s a b : ℕ, a + b = s →
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        Nat.choose (a + b) a ≤ Fintype.card V →
        (∃ K : Finset V, G.IsNClique a K) ∨ (∃ K : Finset V, Gᶜ.IsNClique b K) := by
  intro s
  induction s with
  | zero =>
    intro a b hab V _ _ G _
    have ha : a = 0 := by omega
    subst ha
    left
    exact ⟨∅, by simp [SimpleGraph.isNClique_iff]⟩
  | succ s ih =>
    intro a b hab V _ _ G hcard
    classical
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · left; exact ⟨∅, by simp [SimpleGraph.isNClique_iff]⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · right; exact ⟨∅, by simp [SimpleGraph.isNClique_iff]⟩
    have hVpos : 0 < Fintype.card V := by
      have hpos : 0 < Nat.choose (a + b) a := Nat.choose_pos (by omega)
      omega
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hVpos
    let A : Finset V := (Finset.univ.erase v₀).filter fun w => G.Adj v₀ w
    let B : Finset V := (Finset.univ.erase v₀).filter fun w => ¬ G.Adj v₀ w
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact (Finset.mem_filter.mp hw2).2 (Finset.mem_filter.mp hw1).2
    have hunion : A ∪ B = Finset.univ.erase v₀ := by
      ext w
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      tauto
    have hsum : A.card + B.card + 1 = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion,
        Finset.card_erase_add_one (Finset.mem_univ v₀), Finset.card_univ]
    have hpascal : Nat.choose (a + b) a =
        Nat.choose (a - 1 + b) (a - 1) + Nat.choose (a + (b - 1)) a := by
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
      have h1 : a'.succ + b'.succ = (a' + b' + 1) + 1 := by omega
      have h2 : a'.succ - 1 + b'.succ = a' + b' + 1 := by omega
      have h3 : a'.succ + (b'.succ - 1) = a' + b' + 1 := by omega
      rw [h1, h2, h3, Nat.succ_sub_one, Nat.choose_succ_succ]
    have hcase : Nat.choose (a - 1 + b) (a - 1) ≤ A.card ∨ Nat.choose (a + (b - 1)) a ≤ B.card := by
      omega
    rcases hcase with hA | hB
    · have hGA := ih (a - 1) b (by omega) (G.induce (A : Set V)) (by simpa using hA)
      rcases hGA with ⟨K, hK⟩ | ⟨K, hK⟩
      · left
        let K' : Finset V := K.map ⟨Subtype.val, Subtype.val_injective⟩
        have hv0_not : v₀ ∉ K' := by
          simp only [K', Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
          intro x _ hx
          have hmem : x.1 ∈ A := x.2
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).1 hx
        refine ⟨insert v₀ K', ?_, ?_⟩
        · intro u hu w hw hne
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, K',
            Finset.mem_map, Function.Embedding.coeFn_mk] at hu hw
          rcases hu with rfl | ⟨x, hx, rfl⟩
          · rcases hw with rfl | ⟨y, hy, rfl⟩
            · exact (hne rfl).elim
            · exact (Finset.mem_filter.mp y.2).2
          · rcases hw with rfl | ⟨y, hy, rfl⟩
            · exact ((Finset.mem_filter.mp x.2).2).symm
            · exact hK.1 hx hy (fun h => hne (congrArg Subtype.val h))
        · rw [Finset.card_insert_of_notMem hv0_not, Finset.card_map, hK.2]
          omega
      · right
        refine ⟨K.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_⟩
        · intro u hu w hw hne
          simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hu hw
          rcases hu with ⟨x, hx, rfl⟩
          rcases hw with ⟨y, hy, rfl⟩
          have hadj := hK.1 hx hy (fun h => hne (congrArg Subtype.val h))
          exact ⟨hne, fun h => hadj.2 h⟩
        · rw [Finset.card_map, hK.2]
    · have hGB := ih a (b - 1) (by omega) (G.induce (B : Set V)) (by simpa using hB)
      rcases hGB with ⟨K, hK⟩ | ⟨K, hK⟩
      · left
        refine ⟨K.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_⟩
        · intro u hu w hw hne
          simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk] at hu hw
          rcases hu with ⟨x, hx, rfl⟩
          rcases hw with ⟨y, hy, rfl⟩
          exact hK.1 hx hy (fun h => hne (congrArg Subtype.val h))
        · rw [Finset.card_map, hK.2]
      · right
        let K' : Finset V := K.map ⟨Subtype.val, Subtype.val_injective⟩
        have hv0_not : v₀ ∉ K' := by
          simp only [K', Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
          intro x _ hx
          exact (Finset.mem_erase.mp (Finset.mem_filter.mp x.2).1).1 hx
        refine ⟨insert v₀ K', ?_, ?_⟩
        · intro u hu w hw hne
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, K',
            Finset.mem_map, Function.Embedding.coeFn_mk] at hu hw
          rcases hu with rfl | ⟨x, hx, rfl⟩
          · rcases hw with rfl | ⟨y, hy, rfl⟩
            · exact (hne rfl).elim
            · exact ⟨hne, (Finset.mem_filter.mp y.2).2⟩
          · rcases hw with rfl | ⟨y, hy, rfl⟩
            · exact ⟨hne, fun h => (Finset.mem_filter.mp x.2).2 h.symm⟩
            · have hadj := hK.1 hx hy (fun h => hne (congrArg Subtype.val h))
              exact ⟨hne, fun h => hadj.2 h⟩
        · rw [Finset.card_insert_of_notMem hv0_not, Finset.card_map, hK.2]
          omega

private lemma canLeave_four_pow (t : ℕ) (ht : 1 ≤ t) (n : ℕ) :
    CanLeave t n (4 ^ t) := by
  intro G
  -- Strong induction on the size of a subset `S ⊆ Finset.univ` of remaining vertices.
  have hpack : ∀ (m : ℕ) (S : Finset (Fin n)), S.card = m →
      ∃ P : Finset (Finset (Fin n)),
        (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
        (∀ K ∈ P, K ⊆ S ∧ (G.IsNClique t K ∨ Gᶜ.IsNClique t K)) ∧
        S.card - (P.biUnion id).card ≤ 4 ^ t := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro S hScard
      by_cases hle : m ≤ 4 ^ t
      · refine ⟨∅, by simp, by simp, ?_⟩
        simp [hScard, hle]
      · have hch : Nat.choose (t + t) t ≤ Fintype.card (S : Set (Fin n)) := by
          have h1 : Nat.choose (t + t) t ≤ 2 ^ (t + t) := Nat.choose_le_two_pow (t + t) t
          have h2 : 2 ^ (t + t) = 4 ^ t := by
            rw [← two_mul, pow_mul]; norm_num
          have hcardS : Fintype.card (S : Set (Fin n)) = S.card := Fintype.card_coe S
          rw [hcardS, hScard]
          omega
        have hcl := erdos_szekeres_clique (t + t) t t rfl (G.induce (S : Set (Fin n))) hch
        obtain ⟨K₀, hK₀_cl⟩ : ∃ K₀ : Finset (Fin n), K₀ ⊆ S ∧ (G.IsNClique t K₀ ∨ Gᶜ.IsNClique t K₀) := by
          rcases hcl with ⟨K, hK⟩ | ⟨K, hK⟩
          · refine ⟨K.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, Or.inl ⟨?_, ?_⟩⟩
            · intro x hx
              rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
              exact y.2
            · intro u hu w hw hne
              rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨x, hx, rfl⟩
              rcases Finset.mem_map.mp (Finset.mem_coe.mp hw) with ⟨y, hy, rfl⟩
              exact hK.1 hx hy (fun h => hne (congrArg Subtype.val h))
            · rw [Finset.card_map, hK.2]
          · refine ⟨K.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, Or.inr ⟨?_, ?_⟩⟩
            · intro x hx
              rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
              exact y.2
            · intro u hu w hw hne
              rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨x, hx, rfl⟩
              rcases Finset.mem_map.mp (Finset.mem_coe.mp hw) with ⟨y, hy, rfl⟩
              have hadj := hK.1 hx hy (fun h => hne (congrArg Subtype.val h))
              exact ⟨hne, fun h => hadj.2 h⟩
            · rw [Finset.card_map, hK.2]
        have hK0_card : K₀.card = t := by
          rcases hK₀_cl.2 with h | h <;> exact h.2
        let S' := S \ K₀
        have hS'_card : S'.card = m - t := by
          rw [Finset.card_sdiff_of_subset hK₀_cl.1, hScard, hK0_card]
        have h4pos : 0 < 4 ^ t := by positivity
        have hlt : S'.card < m := by omega
        obtain ⟨P', hP'_disj, hP'_cl, hP'_rem⟩ := ih S'.card hlt S' rfl
        have hK0_disj_P' : ∀ K ∈ P', Disjoint K₀ K := by
          intro K hK
          have hsub : K ⊆ S \ K₀ := (hP'_cl K hK).1
          exact Finset.disjoint_left.mpr fun x hxK0 hxK => (Finset.mem_sdiff.mp (hsub hxK)).2 hxK0
        refine ⟨insert K₀ P', ?_, ?_, ?_⟩
        · rw [Finset.coe_insert]
          exact hP'_disj.insert fun K hK _ => hK0_disj_P' K hK
        · intro K hK
          rcases Finset.mem_insert.mp hK with rfl | hK'
          · exact hK₀_cl
          · exact ⟨(hP'_cl K hK').1.trans Finset.sdiff_subset, (hP'_cl K hK').2⟩
        · rw [Finset.biUnion_insert]
          have hdisj_biU : Disjoint K₀ (P'.biUnion id) := by
            rw [Finset.disjoint_left]
            intro x hx hbiU
            obtain ⟨K, hKP', hxK⟩ := Finset.mem_biUnion.mp hbiU
            exact Finset.disjoint_left.mp (hK0_disj_P' K hKP') hx hxK
          dsimp only [id]
          rw [Finset.card_union_of_disjoint hdisj_biU, hK0_card]
          have hsub_biU : P'.biUnion id ⊆ S' :=
            Finset.biUnion_subset.mpr fun K hK => (hP'_cl K hK).1
          have hle_biU : (P'.biUnion id).card ≤ S'.card := Finset.card_le_card hsub_biU
          omega
  obtain ⟨P, hdisj, hcl, hrem⟩ := hpack n Finset.univ (by simp)
  exact ⟨P, hdisj, fun K hK => (hcl K hK).2, by simpa using hrem⟩

private lemma f_le_four_pow {t : ℕ} (ht : 1 ≤ t) (n : ℕ) : f t n ≤ 4 ^ t :=
  Nat.sInf_le (canLeave_four_pow t ht n)

/-- Erdős [Er71] noted that `f(t) ≪ 4^t`, by comparing to the Ramsey number `R(t)`. -/
theorem erdos_1015.variants.upper :
    ∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (f t n : ℝ) ≤ C * 4 ^ t := by
  refine ⟨1, fun t ht => Filter.Eventually.of_forall fun n => ?_⟩
  rw [one_mul]
  exact_mod_cast f_le_four_pow ht n

/-! ### Part 2: Ramsey lower bound for `f t n` via Erdős (1947) counting -/

/-- If `H` on `Fin m` has no red `K_t` and no blue `K_{t-1}`, then `m ≤ f t n` for all `n ≥ m`. -/
private lemma le_f_of_ramsey_graph {t m n : ℕ} (ht : 2 ≤ t) (hmn : m ≤ n)
    (H : SimpleGraph (Fin m))
    (hnoRed : ¬ ∃ K : Finset (Fin m), H.IsNClique t K)
    (hnoBlue : ¬ ∃ K : Finset (Fin m), Hᶜ.IsNClique (t - 1) K) :
    m ≤ f t n := by
  -- Construct `G` on `Fin n`: copy `H` on `< m`, complete on `≥ m`, empty across.
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v =>
        if hu : u.1 < m then
          if hv : v.1 < m then H.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ else False
        else
          if hv : v.1 < m then False else u ≠ v
      symm := ⟨fun u v h => by
        by_cases hu : u.1 < m <;> by_cases hv : v.1 < m <;>
          simp only [hu, hv, ↓reduceDIte] at h ⊢
        · exact h.symm
        · exact h.symm⟩
      loopless := ⟨fun u h => by
        by_cases hu : u.1 < m <;> simp only [hu, ↓reduceDIte] at h
        · exact H.loopless.irrefl ⟨u.1, hu⟩ h
        · exact h rfl⟩ }
  have hCan_ge : ∀ b, CanLeave t n b → m ≤ b := by
    intro b hCan
    obtain ⟨P, _, hcl, hrem⟩ := hCan G
    let low : Finset (Fin n) := Finset.univ.filter fun u : Fin n => u.1 < m
    have hlow_card : low.card = m := by
      let emb : Fin m ↪ Fin n := ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hmn⟩,
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have heq : low = Finset.univ.map emb := by
        ext u
        simp only [low, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        constructor
        · intro hu; exact ⟨⟨u.1, hu⟩, Fin.ext rfl⟩
        · rintro ⟨i, rfl⟩; exact i.2
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hdisj_low : Disjoint (P.biUnion id) low := by
      rw [Finset.disjoint_left]
      intro u hu_biU hu_low
      obtain ⟨K, hKP, huK⟩ := Finset.mem_biUnion.mp hu_biU
      have hu_lt : u.1 < m := (Finset.mem_filter.mp hu_low).2
      rcases hcl K hKP with hRed | hBlue
      · -- Red `K_t`: since `u ∈ K` has `u.1 < m`, every `w ∈ K` must have `w.1 < m`
        have hall_lt : ∀ w ∈ K, w.1 < m := by
          intro w hw
          by_cases hwu : w = u
          · exact hwu ▸ hu_lt
          · have hadj := hRed.1 (Finset.mem_coe.mpr huK) (Finset.mem_coe.mpr hw) (Ne.symm hwu)
            by_contra hge
            simp only [G, hu_lt, hge, ↓reduceDIte] at hadj
        -- Map `K` into `Fin m` to contradict `hnoRed`
        let Km : Finset (Fin m) :=
          K.attach.map ⟨fun x => ⟨x.1.1, hall_lt x.1 x.2⟩,
            fun a b h => Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h))⟩
        apply hnoRed
        refine ⟨Km, ?_, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩
          rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, _, rfl⟩
          change H.Adj ⟨a.1.1, hall_lt a.1 a.2⟩ ⟨b.1.1, hall_lt b.1 b.2⟩
          have hab : a.1 ≠ b.1 := fun h => hxy (Fin.ext (congrArg (fun z : Fin n => z.1) h))
          have hadj := hRed.1 (Finset.mem_coe.mpr a.2) (Finset.mem_coe.mpr b.2) hab
          simpa only [G, hall_lt a.1 a.2, hall_lt b.1 b.2, ↓reduceDIte] using hadj
        · rw [Finset.card_map, Finset.card_attach, hRed.2]
      · -- Blue `K_t`: at most 1 vertex of `K` can have `w.1 ≥ m`, so `K ∩ low` has size `≥ t - 1`
        have hhi_le : (K.filter fun w : Fin n => ¬ w.1 < m).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb => ?_
          by_contra hab
          have ha_m := Finset.mem_filter.mp ha
          have hb_m := Finset.mem_filter.mp hb
          have hadj := hBlue.1 (Finset.mem_coe.mpr ha_m.1) (Finset.mem_coe.mpr hb_m.1) hab
          have hG_ab : G.Adj a b := by
            simp only [G, ha_m.2, hb_m.2, ↓reduceDIte]
            exact hab
          exact hadj.2 hG_ab
        have hpart : (K.filter fun w : Fin n => w.1 < m).card +
            (K.filter fun w : Fin n => ¬ w.1 < m).card = K.card := by
          have hd : Disjoint (K.filter fun w : Fin n => w.1 < m)
              (K.filter fun w : Fin n => ¬ w.1 < m) := by
            rw [Finset.disjoint_left]
            intro w hw1 hw2
            exact (Finset.mem_filter.mp hw2).2 (Finset.mem_filter.mp hw1).2
          have hu : (K.filter fun w : Fin n => w.1 < m) ∪
              (K.filter fun w : Fin n => ¬ w.1 < m) = K := by
            ext w; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          rw [← Finset.card_union_of_disjoint hd, hu]
        have hlo_ge : t - 1 ≤ (K.filter fun w : Fin n => w.1 < m).card := by
          have hKc := hBlue.2
          omega
        obtain ⟨Ksub, hKsub_sub, hKsub_card⟩ := Finset.exists_subset_card_eq hlo_ge
        let Km : Finset (Fin m) :=
          Ksub.attach.map ⟨fun x => ⟨x.1.1, (Finset.mem_filter.mp (hKsub_sub x.2)).2⟩,
            fun a b h => Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h))⟩
        apply hnoBlue
        refine ⟨Km, ?_, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩
          rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, _, rfl⟩
          have hab : a.1 ≠ b.1 := fun h => hxy (Fin.ext (congrArg (fun z : Fin n => z.1) h))
          have haK : a.1 ∈ K := (Finset.mem_filter.mp (hKsub_sub a.2)).1
          have hbK : b.1 ∈ K := (Finset.mem_filter.mp (hKsub_sub b.2)).1
          have hadj := hBlue.1 (Finset.mem_coe.mpr haK) (Finset.mem_coe.mpr hbK) hab
          refine ⟨hxy, fun hH => hadj.2 ?_⟩
          have hH' : H.Adj ⟨a.1.1, (Finset.mem_filter.mp (hKsub_sub a.2)).2⟩
              ⟨b.1.1, (Finset.mem_filter.mp (hKsub_sub b.2)).2⟩ := hH
          simpa only [G, (Finset.mem_filter.mp (hKsub_sub a.2)).2,
            (Finset.mem_filter.mp (hKsub_sub b.2)).2, ↓reduceDIte] using hH'
        · rw [Finset.card_map, Finset.card_attach, hKsub_card]
    have hcard_le : (P.biUnion id).card + m ≤ n := by
      rw [← hlow_card, ← Finset.card_union_of_disjoint hdisj_low]
      exact (Finset.card_le_univ _).trans (by simp)
    omega
  refine le_csInf ⟨4 ^ t, canLeave_four_pow t (by omega) n⟩ hCan_ge

/-- Erdős (1947) probabilistic counting: for `t ≥ 4` and `m = 2 ^ ((t - 3) / 2)`, there exists a
graph on `Fin m` with no `K_t` and no independent set of size `t - 1`. -/
private theorem exists_ramsey_graph_erdos47 {t : ℕ} (ht : 4 ≤ t) :
    let m := 2 ^ ((t - 3) / 2)
    ∃ H : SimpleGraph (Fin m),
      (¬ ∃ K : Finset (Fin m), H.IsNClique t K) ∧
      (¬ ∃ K : Finset (Fin m), Hᶜ.IsNClique (t - 1) K) := by
  classical
  intro m
  -- Represent graphs on `Fin m` via edge-indicator functions on `E := Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)`.
  let E : Finset (Fin m × Fin m) := Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2
  have hE_card : E.card = m.choose 2 := by
    have hbij : E.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin m))).card := by
      refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin m))) ?_ ?_ ?_
      · intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
      · intro p hp q hq heq
        have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
        have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self _ _
        have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have h3 : q.1 ∈ ({p.1, p.2} : Finset (Fin m)) := heq.symm ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
        ext
        · rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;>
            have hpv : p.1.1 < p.2.1 := hp_lt <;> have hqv : q.1.1 < q.2.1 := hq_lt <;>
            have h1v := congrArg Fin.val h1 <;> have h3v := congrArg Fin.val h3 <;> omega
        · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
            have hpv : p.1.1 < p.2.1 := hp_lt <;> have hqv : q.1.1 < q.2.1 := hq_lt <;>
            have h1v := congrArg Fin.val h1 <;> have h2v := congrArg Fin.val h2 <;> omega
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Turn `c : E → Bool` into a `SimpleGraph (Fin m)`.
  let toGraph (c : E → Bool) : SimpleGraph (Fin m) :=
    { Adj := fun u v =>
        if h1 : u < v then c ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩ = true
        else if h2 : v < u then c ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩ = true
        else False
      symm := ⟨fun u v h => by
        by_cases h1 : u < v
        · have h2 : ¬ v < u := lt_asymm h1
          simpa only [h1, h2, ↓reduceDIte] using h
        · by_cases h2 : v < u
          · simpa only [h1, h2, ↓reduceDIte] using h
          · simp only [h1, h2, ↓reduceDIte] at h⟩
      loopless := ⟨fun u h => by simp at h⟩ }
  -- Count colorings where a fixed subset `K` of size `s` is monochromatic of colour `val : Bool`.
  have hmono_card : ∀ (s : ℕ) (K : Finset (Fin m)) (_hKs : K.card = s) (val : Bool),
      (Finset.univ.filter fun c : E → Bool =>
        ∀ e : E, e.1.1 ∈ K → e.1.2 ∈ K → c e = val).card =
        2 ^ (E.card - s.choose 2) := by
    intro s K hKs val
    let EK : Finset E := Finset.univ.filter fun e : E => e.1.1 ∈ K ∧ e.1.2 ∈ K
    have hEK_card : EK.card = s.choose 2 := by
      have hbij : EK.card = (Finset.powersetCard 2 K).card := by
        refine Finset.card_bij (fun e _ => ({e.1.1, e.1.2} : Finset (Fin m))) ?_ ?_ ?_
        · intro e he
          have heK := (Finset.mem_filter.mp he).2
          have hlt : e.1.1 < e.1.2 := (Finset.mem_filter.mp e.2).2
          rw [Finset.mem_powersetCard]
          refine ⟨?_, Finset.card_pair hlt.ne⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> [exact heK.1; exact heK.2]
        · intro e1 _ e2 _ heq
          have h1lt : e1.1.1 < e1.1.2 := (Finset.mem_filter.mp e1.2).2
          have h2lt : e2.1.1 < e2.1.2 := (Finset.mem_filter.mp e2.2).2
          have ha : e1.1.1 ∈ ({e2.1.1, e2.1.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self _ _
          have hb : e1.1.2 ∈ ({e2.1.1, e2.1.2} : Finset (Fin m)) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hc : e2.1.1 ∈ ({e1.1.1, e1.1.2} : Finset (Fin m)) := heq.symm ▸ Finset.mem_insert_self _ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
          apply Subtype.ext
          ext
          · rcases ha with h1 | h1 <;> rcases hc with h3 | h3 <;>
              have h1v : e1.1.1.1 < e1.1.2.1 := h1lt <;> have h2v : e2.1.1.1 < e2.1.2.1 := h2lt <;>
              have ha' := congrArg Fin.val h1 <;> have hc' := congrArg Fin.val h3 <;> omega
          · rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;>
              have h1v : e1.1.1.1 < e1.1.2.1 := h1lt <;> have h2v : e2.1.1.1 < e2.1.2.1 := h2lt <;>
              have ha' := congrArg Fin.val h1 <;> have hb' := congrArg Fin.val h2 <;> omega
        · intro pair hp
          rw [Finset.mem_powersetCard] at hp
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp.2
          have haK : a ∈ K := hp.1 (Finset.mem_insert_self _ _)
          have hbK : b ∈ K := hp.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · refine ⟨⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩, ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, haK, hbK⟩
          · refine ⟨⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩, ?_, Finset.pair_comm b a⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbK, haK⟩
      rw [hbij, Finset.card_powersetCard, hKs]
    let comp : Finset E := Finset.univ \ EK
    have hcomp_card : comp.card = E.card - s.choose 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe, hEK_card]
    let F := Finset.univ.filter fun c : E → Bool =>
      ∀ e : E, e.1.1 ∈ K → e.1.2 ∈ K → c e = val
    have hbijF : F.card = (Finset.univ : Finset (comp → Bool)).card := by
      refine Finset.card_bij (fun c _ x => c x.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro c1 hc1 c2 hc2 hfun
        funext e
        by_cases he : e ∈ EK
        · have heK := (Finset.mem_filter.mp he).2
          rw [(Finset.mem_filter.mp hc1).2 e heK.1 heK.2,
            (Finset.mem_filter.mp hc2).2 e heK.1 heK.2]
        · have hmem : e ∈ comp := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he⟩
          exact congrFun hfun ⟨e, hmem⟩
      · intro f _
        let c : E → Bool := fun e =>
          if h : e ∈ comp then f ⟨e, h⟩ else val
        refine ⟨c, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e h1 h2 => ?_⟩
          have heK : e ∈ EK := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
          have hnot : e ∉ comp := fun hm => (Finset.mem_sdiff.mp hm).2 heK
          simp [c, hnot]
        · funext x
          simp [c, x.2]
    rw [hbijF, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hcomp_card]
  -- Bound the bad set of colorings containing a red `K_t` or blue `K_{t-1}`.
  let badRed : Finset (E → Bool) :=
    (Finset.powersetCard t (Finset.univ : Finset (Fin m))).biUnion fun K =>
      Finset.univ.filter fun c : E → Bool => ∀ e : E, e.1.1 ∈ K → e.1.2 ∈ K → c e = true
  let badBlue : Finset (E → Bool) :=
    (Finset.powersetCard (t - 1) (Finset.univ : Finset (Fin m))).biUnion fun K =>
      Finset.univ.filter fun c : E → Bool => ∀ e : E, e.1.1 ∈ K → e.1.2 ∈ K → c e = false
  have hRed_le : badRed.card ≤ m.choose t * 2 ^ (E.card - t.choose 2) := by
    calc badRed.card
        ≤ ∑ K ∈ Finset.powersetCard t (Finset.univ : Finset (Fin m)),
            (Finset.univ.filter fun c : E → Bool =>
              ∀ e : E, e.1.1 ∈ K → e.1.2 ∈ K → c e = true).card := Finset.card_biUnion_le
      _ = ∑ _K ∈ Finset.powersetCard t (Finset.univ : Finset (Fin m)),
            2 ^ (E.card - t.choose 2) := by
          refine Finset.sum_congr rfl fun K hK =>
            hmono_card t K (Finset.mem_powersetCard.mp hK).2 true
      _ = m.choose t * 2 ^ (E.card - t.choose 2) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  have hBlue_le : badBlue.card ≤ m.choose (t - 1) * 2 ^ (E.card - (t - 1).choose 2) := by
    calc badBlue.card
        ≤ ∑ K ∈ Finset.powersetCard (t - 1) (Finset.univ : Finset (Fin m)),
            (Finset.univ.filter fun c : E → Bool =>
              ∀ e : E, e.1.1 ∈ K → e.1.2 ∈ K → c e = false).card := Finset.card_biUnion_le
      _ = ∑ _K ∈ Finset.powersetCard (t - 1) (Finset.univ : Finset (Fin m)),
            2 ^ (E.card - (t - 1).choose 2) := by
          refine Finset.sum_congr rfl fun K hK =>
            hmono_card (t - 1) K (Finset.mem_powersetCard.mp hK).2 false
      _ = m.choose (t - 1) * 2 ^ (E.card - (t - 1).choose 2) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  -- Arithmetic check: `2 * m.choose s * 2 ^ (E.card - s.choose 2) < 2 ^ E.card` for `s ∈ {t, t - 1}`.
  have hterm_lt : ∀ s : ℕ, 3 ≤ s → t - 1 ≤ s →
      2 * (m.choose s * 2 ^ (E.card - s.choose 2)) < 2 ^ E.card := by
    intro s hs hst
    by_cases hms : m < s
    · rw [Nat.choose_eq_zero_of_lt hms]; simp
    · have hchoose_lt : 2 * m.choose s < m ^ s := by
        have hfac : m.choose s * s.factorial ≤ m ^ s := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow m s
        have hfac_ge : 6 ≤ s.factorial := by
          have : (3 : ℕ).factorial ≤ s.factorial := Nat.factorial_le hs
          norm_num at this
          exact this
        have hch_pos : 0 < m.choose s := Nat.choose_pos (by omega)
        nlinarith
      have hexp : ((t - 3) / 2) * s ≤ s.choose 2 := by
        rw [Nat.choose_two_right]
        have h1 : 2 * ((t - 3) / 2) ≤ t - 3 := Nat.mul_div_le (t - 3) 2
        have h1' : 2 * ((t - 3) / 2) ≤ s - 1 := by omega
        have h2 : (t - 3) / 2 * s * 2 ≤ s * (s - 1) := by
          calc (t - 3) / 2 * s * 2 = s * (2 * ((t - 3) / 2)) := by ring
            _ ≤ s * (s - 1) := Nat.mul_le_mul_left s h1'
        omega
      have hms_le : m ^ s ≤ 2 ^ (s.choose 2) := by
        dsimp only [m]
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) hexp
      have hsc_le : s.choose 2 ≤ E.card := by
        rw [hE_card]
        exact Nat.choose_le_choose 2 (by omega)
      have hpow_pos : 0 < 2 ^ (E.card - s.choose 2) := by positivity
      calc 2 * (m.choose s * 2 ^ (E.card - s.choose 2))
          = (2 * m.choose s) * 2 ^ (E.card - s.choose 2) := by ring
        _ < m ^ s * 2 ^ (E.card - s.choose 2) :=
            Nat.mul_lt_mul_of_pos_right hchoose_lt hpow_pos
        _ ≤ 2 ^ (s.choose 2) * 2 ^ (E.card - s.choose 2) :=
            Nat.mul_le_mul_right _ hms_le
        _ = 2 ^ E.card := by rw [← pow_add, Nat.add_sub_of_le hsc_le]
  have h1 := hterm_lt t (by omega) (by omega)
  have h2 := hterm_lt (t - 1) (by omega) le_rfl
  have hbad_lt : (badRed ∪ badBlue).card < (Finset.univ : Finset (E → Bool)).card := by
    have huniv : (Finset.univ : Finset (E → Bool)).card = 2 ^ E.card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have hle_u : (badRed ∪ badBlue).card ≤ badRed.card + badBlue.card := Finset.card_union_le _ _
    omega
  have hne : (Finset.univ \ (badRed ∪ badBlue)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (E → Bool)) ⊆ badRed ∪ badBlue :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨c, hc⟩ := hne
  have hc_not : c ∉ badRed ∪ badBlue := (Finset.mem_sdiff.mp hc).2
  have hc_red : c ∉ badRed := fun h => hc_not (Finset.mem_union_left _ h)
  have hc_blue : c ∉ badBlue := fun h => hc_not (Finset.mem_union_right _ h)
  refine ⟨toGraph c, ?_, ?_⟩
  · rintro ⟨K, hK⟩
    apply hc_red
    refine Finset.mem_biUnion.mpr ⟨K, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hK.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e h1 h2 => ?_⟩⟩
    have hlt : e.1.1 < e.1.2 := (Finset.mem_filter.mp e.2).2
    have hadj := hK.1 (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) hlt.ne
    simpa only [toGraph, hlt, ↓reduceDIte] using hadj
  · rintro ⟨K, hK⟩
    apply hc_blue
    refine Finset.mem_biUnion.mpr ⟨K, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hK.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e h1 h2 => ?_⟩⟩
    have hlt : e.1.1 < e.1.2 := (Finset.mem_filter.mp e.2).2
    have hadj := hK.1 (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) hlt.ne
    have hnot : ¬ (toGraph c).Adj e.1.1 e.1.2 := hadj.2
    simp only [toGraph, hlt, ↓reduceDIte] at hnot
    exact Bool.eq_false_iff.mpr hnot

private lemma f_ge_two_pow {t : ℕ} (ht : 4 ≤ t) :
    ∀ᶠ n in atTop, 2 ^ ((t - 3) / 2) ≤ f t n := by
  obtain ⟨H, hR, hB⟩ := exists_ramsey_graph_erdos47 ht
  filter_upwards [Filter.eventually_ge_atTop (2 ^ ((t - 3) / 2))] with n hn
  exact le_f_of_ramsey_graph (by omega) hn H hR hB

private lemma sq_add_six_le_two_pow (j : ℕ) : (j + 6) * (j + 6) ≤ 2 ^ (j + 6) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have hstep : 2 * (j + 6) + 1 ≤ (j + 6) * (j + 6) := by nlinarith
    calc (j + 1 + 6) * (j + 1 + 6) = (j + 6) * (j + 6) + (2 * (j + 6) + 1) := by ring
      _ ≤ 2 * ((j + 6) * (j + 6)) := by omega
      _ ≤ 2 * 2 ^ (j + 6) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (j + 1 + 6) := by rw [show j + 1 + 6 = (j + 6) + 1 by omega, pow_succ]; ring

private lemma linear_mul_lt_two_pow (k : ℕ) : k * (2 * (k + 6) + 3) < 2 ^ (k + 6) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hdiff : (k + 1) * (2 * (k + 1 + 6) + 3) = k * (2 * (k + 6) + 3) + (4 * k + 17) := by ring
    have h4k : 4 * k + 17 ≤ (k + 6) * (k + 6) := by nlinarith
    have hsq := sq_add_six_le_two_pow k
    have hpow : 2 ^ (k + 1 + 6) = 2 * 2 ^ (k + 6) := by
      rw [show k + 1 + 6 = (k + 6) + 1 by omega, pow_succ]; ring
    omega

/-- Is it true that `f(t) ≪ t`? No, since `f(t, n) ≥ 2 ^ ((t - 3) / 2)` for large `n`. -/
theorem erdos_1015.variants.linear :
    ¬ ∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (f t n : ℝ) ≤ C * t := by
  rintro ⟨C, hC⟩
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max C 1)
  let t : ℕ := 2 * (k₀ + 6) + 3
  have ht4 : 4 ≤ t := by omega
  have hboth := (hC t (by omega)).and (f_ge_two_pow ht4)
  obtain ⟨n, hle, hge⟩ := hboth.exists
  have hgeR : ((2 ^ ((t - 3) / 2) : ℕ) : ℝ) ≤ (f t n : ℝ) := by exact_mod_cast hge
  have hdiv : (t - 3) / 2 = k₀ + 6 := by omega
  rw [hdiv] at hgeR
  have hC_lt : C < (k₀ : ℝ) := lt_of_le_of_lt (le_max_left C 1) hk₀
  have hindR : (k₀ : ℝ) * (t : ℝ) < ((2 ^ (k₀ + 6) : ℕ) : ℝ) := by
    exact_mod_cast linear_mul_lt_two_pow k₀
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hCt_lt : C * (t : ℝ) < ((2 ^ (k₀ + 6) : ℕ) : ℝ) :=
    (mul_lt_mul_of_pos_right hC_lt ht_pos).trans hindR
  linarith

/-- Is it true that `f(t)^(1/t) → 1`? No, since `f(t, n) ≥ 2 ^ ((t - 3) / 2)` for large `n`. -/
theorem erdos_1015.variants.root :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ t : ℕ in atTop, ∀ᶠ n in atTop,
      (f t n : ℝ) ^ (1 / (t : ℝ)) ≤ 1 + ε := by
  intro hall
  have h10 := hall (1 / 10 : ℝ) (by norm_num)
  rw [Filter.eventually_atTop] at h10
  obtain ⟨T, hT⟩ := h10
  let t : ℕ := max T 12
  have htT : T ≤ t := le_max_left _ _
  have ht12 : 12 ≤ t := le_max_right _ _
  have ht4 : 4 ≤ t := by omega
  have hboth := (hT t htT).and (f_ge_two_pow ht4)
  obtain ⟨n, hle, hge⟩ := hboth.exists
  have hgeR : (2 : ℝ) ^ ((t - 3) / 2) ≤ (f t n : ℝ) := by
    exact_mod_cast hge
  have hft_nonneg : (0 : ℝ) ≤ (f t n : ℝ) := Nat.cast_nonneg _
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  -- Raise `hle` to the `t`-th power: `f t n ≤ (11/10)^t`.
  have hpow_le : (f t n : ℝ) ≤ ((11 / 10 : ℝ)) ^ t := by
    have h1 : ((f t n : ℝ) ^ (1 / (t : ℝ))) ^ (t : ℝ) ≤ (1 + (1 : ℝ) / 10) ^ (t : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hft_nonneg _) hle ht_pos.le
    rw [← Real.rpow_mul hft_nonneg, one_div_mul_cancel ht_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at h1
    norm_num at h1 ⊢
    exact h1
  -- Meanwhile for `t ≥ 12`, `t ≤ 3 * ((t - 3) / 2)`, so `(11/10)^t < 2 ^ ((t - 3) / 2)` since `(11/10)^3 < 2`.
  have h3le : t ≤ 3 * ((t - 3) / 2) := by omega
  have hbase_lt : (11 / 10 : ℝ) ^ 3 < 2 := by norm_num
  have hdiv_pos : 0 < (t - 3) / 2 := by omega
  have hstrict : (11 / 10 : ℝ) ^ t < (2 : ℝ) ^ ((t - 3) / 2) := by
    calc (11 / 10 : ℝ) ^ t
        ≤ (11 / 10 : ℝ) ^ (3 * ((t - 3) / 2)) :=
          pow_le_pow_right₀ (by norm_num) h3le
      _ = ((11 / 10 : ℝ) ^ 3) ^ ((t - 3) / 2) := pow_mul _ _ _
      _ < (2 : ℝ) ^ ((t - 3) / 2) :=
          pow_lt_pow_left₀ hbase_lt (by positivity) hdiv_pos.ne'
  linarith


end Erdos1015
