module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter SimpleGraph

namespace Erdos533

open scoped Classical in
/--
The contrasting positive result $\delta_3(4) = 0$ of Erdős, Hajnal, Simonovits, Sós, and
Szemerédi [EHSSS94]: the $K_4$ analogue of `erdos_533` is **true**. For every $\delta > 0$
there is a $c > 0$ such that for all sufficiently large $n$, every $K_4$-free graph $G$ on
$n$ vertices with at least $\delta n^2$ edges contains a triangle-free vertex set of size at
least $c n$.
-/
theorem erdos_533.variants.delta_four_eq_zero :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
        δ * (n : ℝ) ^ 2 ≤ G.edgeFinset.card →
          ∃ S : Finset (Fin n), c * n ≤ (S.card : ℝ) ∧
            G.CliqueFreeOn (S : Set (Fin n)) 3 := by
  intro δ hδ
  refine ⟨2 * δ, by linarith, Filter.eventually_atTop.2 ⟨1, fun n hn G hcf hedges => ?_⟩⟩
  have hn0 : 0 < n := Nat.succ_le_iff.mp hn
  obtain ⟨v, -, hv⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun u => G.degree u)
      ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
  have hsum : 2 * G.edgeFinset.card ≤ n * G.degree v := by
    calc 2 * G.edgeFinset.card
        = ∑ u : Fin n, G.degree u := G.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _u : Fin n, G.degree v := Finset.sum_le_sum fun u hu => hv u hu
      _ = n * G.degree v := by simp
  have hsumR : (2 : ℝ) * G.edgeFinset.card ≤ (n : ℝ) * G.degree v := by
    exact_mod_cast hsum
  have hmul : (2 * δ * (n : ℝ)) * (n : ℝ) ≤ (G.degree v : ℝ) * (n : ℝ) := by
    calc (2 * δ * (n : ℝ)) * (n : ℝ)
        = 2 * (δ * (n : ℝ) ^ 2) := by ring
      _ ≤ 2 * (G.edgeFinset.card : ℝ) := by linarith
      _ ≤ (n : ℝ) * (G.degree v : ℝ) := hsumR
      _ = (G.degree v : ℝ) * (n : ℝ) := by ring
  have hdeg : 2 * δ * (n : ℝ) ≤ (G.degree v : ℝ) :=
    le_of_mul_le_mul_right hmul (Nat.cast_pos.mpr hn0)
  refine ⟨G.neighborFinset v, ?_, ?_⟩
  · rw [G.card_neighborFinset_eq_degree]
    exact hdeg
  · intro t hts ht
    exact hcf (insert v t) (ht.insert fun b hb => (G.mem_neighborFinset v b).mp (hts hb))

end Erdos533
