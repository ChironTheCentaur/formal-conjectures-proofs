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

public import FormalConjecturesProofs.AlspachCyclesFC

/-!
# Splitting the length-list coverage check

`of_table` asks for one kernel computation of `parts 3 (n.choose 2) (n.choose 2) n` and of the
lengths of every certificate. For `n = 13` (`52273` lists) that single computation does not fit
in memory, so this file splits it: `Cov T pre f s mx` says every list `q` produced by
`parts 3 f s mx` gives `pre ++ q ∈ T`; `cov_split` peels off one more part, `cov_leaf` closes a
small group by a kernel check, and `of_cover` is `of_table` with the coverage in this form.
-/

@[expose] public section

set_option autoImplicit false

namespace AlspachConjecture

/-- Every length list in `parts 3 f s mx`, prefixed by `pre`, occurs in `T`. -/
def Cov (T : List (List ℕ)) (pre : List ℕ) (f s mx : ℕ) : Prop :=
  ∀ q ∈ parts 3 f s mx, pre ++ q ∈ T

lemma cov_split (T : List (List ℕ)) (pre : List ℕ) (f s mx : ℕ) (hs : s ≠ 0)
    (h : ∀ k, 3 ≤ k → k ≤ s → k ≤ mx → Cov T (pre ++ [k]) f (s - k) k) :
    Cov T pre (f + 1) s mx := by
  intro p hp
  simp only [parts, hs, ite_false, List.mem_flatMap, List.mem_filter, List.mem_range,
    decide_eq_true_eq, List.mem_map] at hp
  obtain ⟨k, ⟨hk, h3, hks⟩, q, hq, rfl⟩ := hp
  have := h k h3 hks (by omega) q hq
  simpa using this

lemma cov_leaf (T S : List (List ℕ)) (pre : List ℕ) (f s mx : ℕ)
    (h : (parts 3 f s mx).all (fun q => S.contains (pre ++ q)) = true)
    (hS : ∀ x ∈ S, x ∈ T) : Cov T pre f s mx := by
  intro q hq
  have := List.all_eq_true.mp h q hq
  exact hS _ (by simpa using this)

lemma cov_slice (T S : List (List ℕ)) (pre : List ℕ) (f s mx a m : ℕ)
    (h : (parts 3 f s mx).map (pre ++ ·) = (S.drop a).take m)
    (hS : ∀ x ∈ S, x ∈ T) : Cov T pre f s mx := by
  intro q hq
  have : pre ++ q ∈ (S.drop a).take m := h ▸ List.mem_map_of_mem hq
  exact hS _ (List.mem_of_mem_drop (List.mem_of_mem_take this))

/-- `of_table` with the coverage hypothesis in membership form. -/
theorem of_cover (n : ℕ) (table : List (List (List (Fin n))))
    (hcov : ∀ p ∈ parts 3 (n.choose 2) (n.choose 2) n, p ∈ table.map (fun c => c.map List.length))
    (hok : table.all check = true) : AlspachFor n := by
  intro m hm hsum
  obtain ⟨p, hp, rfl⟩ := exists_mem_parts n m hm hsum
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (hcov p hp)
  exact sound c (List.all_eq_true.mp hok c hc)

end AlspachConjecture
