module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

@[expose] public section

open Filter

open scoped Topology Real

namespace Erdos285

/-- Strictly increasing sequences on `Fin (k+1)` grow by at least one per step. -/
lemma add_le_of_strictMono (k : ℕ) (n : Fin (k + 1) → ℕ) (hmono : StrictMono n) :
    ∀ d : ℕ, ∀ i : Fin (k + 1), ∀ h : (i : ℕ) + d < k + 1,
      n i + d ≤ n ⟨(i : ℕ) + d, h⟩ := by
  intro d
  induction d with
  | zero => intro i h; simp
  | succ d ih =>
    intro i h
    have h1 : (i : ℕ) + d < k + 1 := by omega
    have := ih i h1
    have hlt : n ⟨(i : ℕ) + d, h1⟩ < n ⟨(i : ℕ) + (d + 1), h⟩ :=
      hmono (Fin.mk_lt_mk.mpr (by omega))
    omega

/-- The key lower bound: `e * k + 1 ≤ (e - 1) * n_last`. -/
lemma key (k : ℕ) (n : Fin (k + 1) → ℕ) (hmono : StrictMono n) (h0 : 0 ∉ Set.range n)
    (hsum : 1 = ∑ i, (1 : ℝ) / n i) :
    rexp 1 * k + 1 ≤ (rexp 1 - 1) * (n (Fin.last k) : ℝ) := by
  set N := n (Fin.last k) with hN
  have hle : ∀ i : Fin (k + 1), n i + (k - i) ≤ N := by
    intro i
    have h := add_le_of_strictMono k n hmono (k - i) i (by omega)
    have heq : (⟨(i : ℕ) + (k - i), by omega⟩ : Fin (k + 1)) = Fin.last k := by
      ext; simp; omega
    rw [heq] at h
    exact h
  have hpos : ∀ i, 1 ≤ n i := by
    intro i
    by_contra hc
    exact h0 ⟨i, by omega⟩
  have hkN : k + 1 ≤ N := by
    have := hle 0
    have := hpos 0
    simp at *
    omega
  set a : ℕ := N - k with ha
  have ha1 : 1 ≤ a := by omega
  have haR : (0 : ℝ) < a := by exact_mod_cast ha1
  have hni : ∀ i : Fin (k + 1), (n i : ℝ) ≤ (a : ℝ) + (i : ℕ) := by
    intro i
    have := hle i
    have hi := i.isLt
    have : n i ≤ a + (i : ℕ) := by omega
    exact_mod_cast this
  -- sum comparison
  have hsum2 : ∑ i : Fin (k + 1), (1 : ℝ) / ((a : ℝ) + (i : ℕ)) ≤ 1 := by
    calc ∑ i : Fin (k + 1), (1 : ℝ) / ((a : ℝ) + (i : ℕ))
        ≤ ∑ i : Fin (k + 1), (1 : ℝ) / n i := by
          apply Finset.sum_le_sum
          intro i _
          apply one_div_le_one_div_of_le
          · have := hpos i
            have : (1 : ℝ) ≤ n i := by exact_mod_cast this
            linarith
          · exact hni i
      _ = 1 := hsum.symm
  rw [Fin.sum_univ_eq_sum_range (fun i => (1 : ℝ) / ((a : ℝ) + i))] at hsum2
  have htel : ∑ i ∈ Finset.range (k + 1),
      (Real.log ((a : ℝ) + ((i + 1 : ℕ) : ℝ)) - Real.log ((a : ℝ) + (i : ℝ))) =
      Real.log ((a : ℝ) + ((k + 1 : ℕ) : ℝ)) - Real.log ((a : ℝ) + ((0 : ℕ) : ℝ)) :=
    Finset.sum_range_sub (fun i : ℕ => Real.log ((a : ℝ) + (i : ℝ))) (k + 1)
  have hterm : ∀ i ∈ Finset.range (k + 1),
      Real.log ((a : ℝ) + ((i + 1 : ℕ) : ℝ)) - Real.log ((a : ℝ) + (i : ℝ)) ≤
        (1 : ℝ) / ((a : ℝ) + i) := by
    intro i _
    have hp : (0 : ℝ) < (a : ℝ) + i := by positivity
    have hp2 : (0 : ℝ) < (a : ℝ) + ((i + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.log_div hp2.ne' hp.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hp2 hp)
    have he : ((a : ℝ) + ((i + 1 : ℕ) : ℝ)) / ((a : ℝ) + i) - 1 = 1 / ((a : ℝ) + i) := by
      field_simp
      push_cast
      ring
    linarith
  have hlog : Real.log ((a : ℝ) + ((k + 1 : ℕ) : ℝ)) - Real.log (a : ℝ) ≤ 1 := by
    have := Finset.sum_le_sum hterm
    rw [htel] at this
    simp only [Nat.cast_zero, add_zero] at this
    linarith
  have hA : (a : ℝ) + ((k + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by
    have : a + (k + 1) = N + 1 := by omega
    exact_mod_cast this
  rw [hA] at hlog
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h3 : Real.log ((N : ℝ) + 1) ≤ 1 + Real.log a := by linarith
  rw [Real.log_le_iff_le_exp hN1, Real.exp_add, Real.exp_log haR] at h3
  have haN : (a : ℝ) = (N : ℝ) - k := by
    rw [ha, Nat.cast_sub (by omega)]
  rw [haN] at h3
  linarith

set_option linter.unusedVariables false in
theorem erdos_285.variants.lb (f : ℕ → ℕ)
    (S : Set ℕ)
    (hS : S = {k | ∃ (n : Fin k.succ → ℕ), StrictMono n ∧ 0 ∉ Set.range n ∧
      1 = ∑ i, (1 : ℝ) / n i })
    (h : ∀ k ∈ S,
      IsLeast
        { n (Fin.last k) | (n : Fin k.succ → ℕ) (_ : StrictMono n) (_ : 0 ∉ Set.range n)
          (_ : 1 = ∑ i, (1 : ℝ) / n i) }
        (f k)) :
    ∃ (o : ℕ → ℝ) (_ : o =o[atTop] (1 : ℕ → ℝ)),
      ∀ k ∈ S, (1 + o k) * rexp 1 / (rexp 1 - 1) * (k + 1) ≤ f k := by
  have he1 : (1 : ℝ) < rexp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    linarith
  refine ⟨fun k => -((rexp 1 - 1) / rexp 1) * (1 / ((k : ℝ) + 1)), ?_, ?_⟩
  · change (fun (k : ℕ) => -((rexp 1 - 1) / rexp 1) * (1 / ((k : ℝ) + 1))) =o[atTop] (fun _ : ℕ => (1 : ℝ))
    rw [Asymptotics.isLittleO_one_iff]
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (-((rexp 1 - 1) / rexp 1))
    simpa using this
  · intro k hk
    obtain ⟨n, hm, h0, hs, hn⟩ := (h k hk).1
    have hkey := key k n hm h0 hs
    rw [hn] at hkey
    have hepos : (0 : ℝ) < rexp 1 := Real.exp_pos 1
    have hem : (0 : ℝ) < rexp 1 - 1 := by linarith
    have hL : (1 + -((rexp 1 - 1) / rexp 1) * (1 / ((k : ℝ) + 1))) * rexp 1 / (rexp 1 - 1)
        * (k + 1) = (rexp 1 * k + 1) / (rexp 1 - 1) := by
      field_simp
      ring
    rw [hL, div_le_iff₀ hem]
    linarith

end Erdos285
