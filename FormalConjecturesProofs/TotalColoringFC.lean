module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat

@[expose] public section

set_option autoImplicit false

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

def IsTotalColoring {ι : Type*} (c : V ⊕ G.edgeSet → ι) : Prop :=
  (∀ u v, G.Adj u v → c (Sum.inl u) ≠ c (Sum.inl v)) ∧
  (∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) →
    c (Sum.inr e) ≠ c (Sum.inr f)) ∧
  (∀ (v : V) (e : G.edgeSet), v ∈ (e : Sym2 V) → c (Sum.inl v) ≠ c (Sum.inr e))

def TotalColorable (n : ℕ) : Prop :=
  ∃ c : V ⊕ G.edgeSet → Fin n, G.IsTotalColoring c

noncomputable def totalChromaticNumber : ℕ :=
  sInf {n | G.TotalColorable n}

end SimpleGraph

open SimpleGraph

namespace TotalColoringConjecture

private lemma add_mod_eq_of_lt {a b m : ℕ} (ha : a < m) (hb : b < m) :
    (a + b) % m = if a + b < m then a + b else a + b - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · calc (a + b) % m
        = (a + b - m + m) % m := congrArg (· % m) (by omega)
      _ = (a + b - m) % m := Nat.add_mod_right _ _
      _ = a + b - m := Nat.mod_eq_of_lt (by omega)

theorem total_coloring_conjecture.variants.complete_graph (n : ℕ) :
    (completeGraph (Fin n)).totalChromaticNumber ≤ (completeGraph (Fin n)).maxDegree + 2 := by
  cases n with
  | zero =>
    have h0 : (completeGraph (Fin 0)).TotalColorable 0 := by
      refine ⟨fun x => match x with
        | Sum.inl v => v.elim0
        | Sum.inr e => Quot.liftOn e.1 (fun p => p.1.elim0) (fun p _ _ => p.1.elim0), ?_, ?_, ?_⟩
      · intro u; exact u.elim0
      · intro _ _ _ ⟨v, _⟩; exact v.elim0
      · intro v; exact v.elim0
    have hle : (completeGraph (Fin 0)).totalChromaticNumber ≤ 0 := Nat.sInf_le h0
    omega
  | succ k =>
    set n := k + 1 with hn_def
    let m : ℕ := if n % 2 = 1 then n else n + 1
    have hm_pos : 0 < m := by dsimp only [m]; split_ifs <;> omega
    have hm_odd : m % 2 = 1 := by dsimp only [m]; split_ifs <;> omega
    have hn_le_m : n ≤ m := by dsimp only [m]; split_ifs <;> omega
    have hm_le : m ≤ n + 1 := by dsimp only [m]; split_ifs <;> omega
    have hdeg : n - 1 ≤ (completeGraph (Fin n)).maxDegree := by
      let v0 : Fin n := ⟨0, by omega⟩
      have h1 : (completeGraph (Fin n)).degree v0 ≤ (completeGraph (Fin n)).maxDegree :=
        (completeGraph (Fin n)).degree_le_maxDegree v0
      have h2 : (completeGraph (Fin n)).neighborFinset v0 = Finset.univ.erase v0 := by
        ext w
        simp
      have h3 : (completeGraph (Fin n)).degree v0 = n - 1 := by
        rw [SimpleGraph.degree, h2, Finset.card_erase_of_mem (Finset.mem_univ v0),
          Finset.card_univ, Fintype.card_fin]
      omega
    have hcol : (completeGraph (Fin n)).TotalColorable m := by
      let edgeColor : Sym2 (Fin n) → Fin m :=
        Sym2.lift ⟨fun i j => ⟨(i.val + j.val) % m, Nat.mod_lt _ hm_pos⟩,
          fun i j => by ext; simp [Nat.add_comm]⟩
      let c : Fin n ⊕ (completeGraph (Fin n)).edgeSet → Fin m := fun x =>
        match x with
        | Sum.inl i => ⟨(i.val + i.val) % m, Nat.mod_lt _ hm_pos⟩
        | Sum.inr e => edgeColor e.1
      refine ⟨c, ?_, ?_, ?_⟩
      · intro u v huv heq
        have hval : (u.val + u.val) % m = (v.val + v.val) % m := congrArg Fin.val heq
        rw [add_mod_eq_of_lt (by omega) (by omega), add_mod_eq_of_lt (by omega) (by omega)] at hval
        have hEqVal : u.val = v.val := by split_ifs at hval <;> omega
        exact huv (Fin.ext hEqVal)
      · intro e f hef ⟨v, hve, hvf⟩ heq
        rcases Sym2.mem_iff_exists.mp hve with ⟨u, hu⟩
        rcases Sym2.mem_iff_exists.mp hvf with ⟨w, hw⟩
        have hval : (v.val + u.val) % m = (v.val + w.val) % m := by
          have h := congrArg Fin.val heq
          dsimp [c, edgeColor] at h
          rw [hu, hw, Sym2.lift_mk, Sym2.lift_mk] at h
          exact h
        rw [add_mod_eq_of_lt (by omega) (by omega), add_mod_eq_of_lt (by omega) (by omega)] at hval
        have hEqVal : u.val = w.val := by split_ifs at hval <;> omega
        have huw : u = w := Fin.ext hEqVal
        apply hef
        apply Subtype.ext
        rw [hu, hw, huw]
      · intro v e hve heq
        rcases Sym2.mem_iff_exists.mp hve with ⟨u, hu⟩
        have hne : v ≠ u := by simpa [hu] using e.2
        have hval : (v.val + v.val) % m = (v.val + u.val) % m := by
          have h := congrArg Fin.val heq
          dsimp [c, edgeColor] at h
          rw [hu, Sym2.lift_mk] at h
          exact h
        rw [add_mod_eq_of_lt (by omega) (by omega), add_mod_eq_of_lt (by omega) (by omega)] at hval
        have hEqVal : v.val = u.val := by split_ifs at hval <;> omega
        exact hne (Fin.ext hEqVal)
    have hle : (completeGraph (Fin n)).totalChromaticNumber ≤ m := Nat.sInf_le hcol
    omega

end TotalColoringConjecture

