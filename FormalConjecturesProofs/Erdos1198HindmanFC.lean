module

public import Mathlib

/-!
# Erdős Problem 1198: the Hindman variant

*References:*
- [erdosproblems.com/1198](https://www.erdosproblems.com/1198)
- [Hi74] Hindman, Neil, *Finite sums from sequences within cells of a partition of $\mathbb{N}$*.
  J. Combinatorial Theory Ser. A (1974), 1-11.

Upstream statement: `google-deepmind/formal-conjectures` @ `5df6107b116f`,
`FormalConjectures/ErdosProblems/1198.lean`, theorem `erdos_1198.variants.hindman`.
The docstring and signature are copied verbatim (the `@[category]`/`@[AMS]` attributes are
omitted). The main statement `erdos_1198` (Smith's counterexample [Sm95]) is not treated here.

## Proof

Mathlib proves Hindman's theorem (`Hindman.FS_partition_regular`, via idempotent ultrafilters).
Apply it to the stream `1, 1, 1, …`, whose finite sums are positive, with the cover of the positive
integers by the two colour classes. This gives a stream `b` of positive integers all of whose
finite sums (over nonempty finite index sets, `Hindman.FS.finsetSum`) have one colour.

The stream `b` need not be increasing, so we pass to sums over consecutive blocks
`[B n, B (n+1))`, with `B 0 = 0` and `B (n+1) = B n + (∑_{i < B n} b i) + 1`. Since every `b i ≥ 1`,
the `n+1`-st block sum is at least its length, which exceeds `∑_{i < B (n+1)} b i`, and that
dominates the `n`-th block sum. A finite sum of block sums over `T` is the sum of `b` over the
(disjoint, nonempty) union of the blocks indexed by `T`, hence again has the chosen colour.
-/

@[expose] public section

open Finset

namespace Erdos1198

namespace HindmanFC

/-- Every finite sum of a stream of positive naturals is positive. -/
theorem pos_of_FS {a : Stream' ℕ} {m : ℕ} (h : Hindman.FS a m) (ha : ∀ i, 0 < a.get i) :
    0 < m := by
  induction h with
  | head a => exact ha 0
  | of_tail a m _ ih => exact ih (fun i => ha (i + 1))
  | cons a m _ ih => have := ha 0; exact Nat.add_pos_left this _

/-- Hindman's theorem for a 2-colouring of `ℕ`, positive form: a stream of positive naturals
all of whose finite sums have one colour. -/
theorem exists_stream (c : ℕ → Fin 2) :
    ∃ b : Stream' ℕ, (∀ i, 0 < b.get i) ∧ ∃ col : Fin 2, ∀ m, Hindman.FS b m → c m = col := by
  let one : Stream' ℕ := Stream'.const 1
  have hone : ∀ i, 0 < one.get i := fun i => by simp [one]
  obtain ⟨S, hS, b, hb⟩ := Hindman.FS_partition_regular one
    {{m | 0 < m ∧ c m = 0}, {m | 0 < m ∧ c m = 1}} (by simp)
    (fun m hm => by
      have hpos := pos_of_FS hm hone
      simp only [Set.sUnion_insert, Set.sUnion_singleton, Set.mem_union, Set.mem_ofPred_eq]
      rcases Fin.exists_fin_two.mp ⟨c m, rfl⟩ with h | h
      · exact Or.inl ⟨hpos, h⟩
      · exact Or.inr ⟨hpos, h⟩)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
  rcases hS with rfl | rfl
  · exact ⟨b, fun i => (hb _ (Hindman.FS.singleton b i)).1, 0, fun m hm => (hb m hm).2⟩
  · exact ⟨b, fun i => (hb _ (Hindman.FS.singleton b i)).1, 1, fun m hm => (hb m hm).2⟩

/-- Block boundaries: `B 0 = 0`, `B (n+1) = B n + (∑_{i < B n} b i) + 1`. -/
def blockB (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => blockB b n + (∑ i ∈ range (blockB b n), b i) + 1

/-- The `n`-th block of indices. -/
def block (b : ℕ → ℕ) (n : ℕ) : Finset ℕ := Ico (blockB b n) (blockB b (n + 1))

/-- The `n`-th block sum. -/
def blockSum (b : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ block b n, b i

theorem blockB_lt_succ (b : ℕ → ℕ) (n : ℕ) : blockB b n < blockB b (n + 1) := by
  simp only [blockB]; omega

theorem blockB_strictMono (b : ℕ → ℕ) : StrictMono (blockB b) :=
  strictMono_nat_of_lt_succ (blockB_lt_succ b)

theorem card_block (b : ℕ → ℕ) (n : ℕ) :
    #(block b n) = (∑ i ∈ range (blockB b n), b i) + 1 := by
  simp only [block, Nat.card_Ico, blockB]; omega

theorem card_le_blockSum (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (n : ℕ) :
    #(block b n) ≤ blockSum b n := by
  rw [card_eq_sum_ones]
  exact sum_le_sum fun i _ => hb i

theorem blockSum_lt_succ (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (n : ℕ) :
    blockSum b n < blockSum b (n + 1) := by
  have h1 := card_le_blockSum b hb (n + 1)
  rw [card_block] at h1
  have h2 : blockSum b n ≤ ∑ i ∈ range (blockB b (n + 1)), b i := by
    apply sum_le_sum_of_subset
    intro i hi
    simp only [block, mem_Ico] at hi
    simpa using hi.2
  omega

theorem block_nonempty (b : ℕ → ℕ) (n : ℕ) : (block b n).Nonempty := by
  simp only [block, nonempty_Ico]; exact blockB_lt_succ b n

theorem block_disjoint (b : ℕ → ℕ) {m n : ℕ} (h : m ≠ n) :
    Disjoint (block b m) (block b n) := by
  have hm := blockB_strictMono b
  rcases lt_or_gt_of_ne h with h | h
  · apply Finset.disjoint_left.mpr
    intro i hi hi'
    simp only [block, mem_Ico] at hi hi'
    have : blockB b (m + 1) ≤ blockB b n := hm.monotone (by omega)
    omega
  · apply Finset.disjoint_left.mpr
    intro i hi hi'
    simp only [block, mem_Ico] at hi hi'
    have : blockB b (n + 1) ≤ blockB b m := hm.monotone (by omega)
    omega

theorem sum_blockSum (b : ℕ → ℕ) (T : Finset ℕ) :
    ∑ n ∈ T, blockSum b n = ∑ i ∈ T.biUnion (block b), b i := by
  rw [sum_biUnion]
  · rfl
  · intro m _ n _ h
    exact block_disjoint b h

end HindmanFC

/--
The case where every $S_j$ is a singleton (Hindman's theorem [Hi74]): for every $2$-colouring of
$\mathbb{N}$ there is an infinite set all of whose finite sums of distinct elements have the same
colour.
-/
theorem erdos_1198.variants.hindman :
    ∀ c : ℕ → Fin 2, ∃ a : ℕ → ℕ, StrictMono a ∧ 0 < a 0 ∧ ∃ col : Fin 2,
      ∀ T : Finset ℕ, T.Nonempty → c (∑ i ∈ T, a i) = col := by
  intro c
  obtain ⟨b, hbpos, col, hcol⟩ := HindmanFC.exists_stream c
  let bf : ℕ → ℕ := fun i => b.get i
  have hbf : ∀ i, 0 < bf i := hbpos
  refine ⟨HindmanFC.blockSum bf,
    strictMono_nat_of_lt_succ (HindmanFC.blockSum_lt_succ bf hbf), ?_, col, ?_⟩
  · exact lt_of_lt_of_le (by rw [HindmanFC.card_block]; omega)
      (HindmanFC.card_le_blockSum bf hbf 0)
  · intro T hT
    rw [HindmanFC.sum_blockSum]
    apply hcol
    have hU : (T.biUnion (HindmanFC.block bf)).Nonempty := by
      obtain ⟨n, hn⟩ := hT
      obtain ⟨i, hi⟩ := HindmanFC.block_nonempty bf n
      exact ⟨i, mem_biUnion.mpr ⟨n, hn, hi⟩⟩
    exact Hindman.FS.finsetSum b _ hU

end Erdos1198
