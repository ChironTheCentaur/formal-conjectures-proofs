module

public import Mathlib

/-!
# Erdős Problem 1032: the Simonovits–Toft variant

Proof of `Erdos1032.erdos_1032.variants.simonovits_toft` from google-deepmind/formal-conjectures
(`FormalConjectures/ErdosProblems/1032.lean` @ 5df6107b116f): for infinitely many `n` there is a
4-critical graph on `n` vertices with minimum degree at least `n^{1/3} / 6`.

The construction is the three-block graph `W̃` of Simonovits, *On colour-critical graphs*,
Studia Sci. Math. Hungar. 7 (1972), 67-81, with all block parameters equal to an odd `v ≥ 3`.
The 3-colourings of `W̃ - e` witnessing criticality of individual edges are our own explicit
ones, checked here by the kernel. The definitions `IsCriticalEdges`, `IsCriticalEdge`,
`Subgraph.IsCriticalVerts`, `Subgraph.IsCriticalVertex`, `IsCritical` (from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean`) and
`Erdos1032.IsKCritical` are copied verbatim from upstream.
-/

set_option autoImplicit false

@[expose] public section

namespace Erdos1032.ST


/-- Vertices of Simonovits' graph with three blocks, all parameters equal to `v`. -/
inductive Vtx (v : ℕ) where
  | A (τ : Fin 3) (i j : Fin v)
  | B (τ : Fin 3) (i j : Fin v) (x : Fin v)
  | C (τ : Fin 3) (k l : Fin v) (y : Fin v)
  | D (τ : Fin 3) (k l : Fin v)
  | E (τ : Fin 3) (i : Fin v)
  | F (τ : Fin 3) (i : Fin v)
  | G (τ : Fin 3) (k : Fin v)
  | H (τ : Fin 3) (k : Fin v)
  deriving DecidableEq, Fintype

variable {v : ℕ}

/-- successor relation on the cycle `Fin v × Fin v` (lexicographic order, wrapping). -/
def CycSucc (i j i' j' : Fin v) : Prop :=
  (i'.val = i.val ∧ j'.val = j.val + 1) ∨
  (j.val + 1 = v ∧ j'.val = 0 ∧ i'.val = i.val + 1) ∨
  (j.val + 1 = v ∧ i.val + 1 = v ∧ j'.val = 0 ∧ i'.val = 0)

/-- the generating relation. -/
def R : Vtx v → Vtx v → Prop
  | .A τ i j, .A τ' i' j' => τ' = τ ∧ CycSucc i j i' j'
  | .A τ i j, .B τ' i' j' _ => τ' = τ ∧ i' = i ∧ j' = j
  | .B τ i _ x, .C τ' k _ y => τ' = τ ∧ k = x ∧ y = i
  | .D τ k l, .C τ' k' l' _ => τ' = τ ∧ k' = k ∧ l' = l
  | .D τ k l, .D τ' k' l' => τ' = τ ∧ CycSucc k l k' l'
  | .E τ i, .A τ' i' j => τ' = τ ∧ i' = i ∧ j.val = 0
  | .F τ i, .A τ' i' j => τ' = τ ∧ i' = i ∧ j.val + 1 = v
  | .G τ k, .D τ' k' l => τ' = τ ∧ k' = k ∧ l.val = 0
  | .H τ k, .D τ' k' l => τ' = τ ∧ k' = k ∧ l.val + 1 = v
  | .E τ _, .F τ' _ => τ' = τ + 1
  | .G τ _, .H τ' _ => τ' = τ + 1
  | _, _ => False

/-- Simonovits' graph `W̃` with three blocks `Q(v,v,v,v)`. -/
def W (v : ℕ) : SimpleGraph (Vtx v) := SimpleGraph.fromRel R

lemma W_adj_of_R {a b : Vtx v} (hab : a ≠ b) (h : R a b) : (W v).Adj a b :=
  ⟨hab, Or.inl h⟩

/-! ### Fin 3 helper lemmas -/

lemma fin3_bip {α β : Type*} (p : α → Fin 3) (q : β → Fin 3) (h : ∀ a b, p a ≠ q b) :
    (∀ a a', p a = p a') ∨ (∀ b b', q b = q b') := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨a, a', ha⟩, ⟨b, b', hb⟩⟩ := hc
  have h1 := h a b; have h2 := h a' b; have h3 := h a b'; have h4 := h a' b'
  revert ha hb h1 h2 h3 h4
  generalize p a = x1; generalize p a' = x2; generalize q b = y1; generalize q b' = y2
  intros; simp only [ne_eq, Fin.ext_iff] at *; omega

/-- A path `0..n` that avoids colour `b` and is properly coloured alternates. -/
lemma alt_path (g : ℕ → Fin 3) (b : Fin 3) (m : ℕ) (hb : ∀ n ≤ m, g n ≠ b)
    (hs : ∀ n < m, g n ≠ g (n + 1)) : ∀ n ≤ m, n % 2 = 0 → g n = g 0 := by
  have key : ∀ n ≤ m, (n % 2 = 0 → g n = g 0) ∧ (n % 2 = 1 → g n ≠ g 0) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      have h1 := hb n (by omega); have h2 := hb (n+1) hn; have h3 := hb 0 (by omega)
      have h4 := hs n (by omega)
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · have e := ih'.1 h
        refine ⟨fun h' => by omega, fun _ => ?_⟩
        rw [e] at h4; exact fun h5 => h4 h5.symm
      · have e := ih'.2 h
        refine ⟨fun _ => ?_, fun h' => by omega⟩
        revert e h1 h2 h3 h4
        generalize g n = x; generalize g (n+1) = y; generalize g 0 = z
        intros; simp only [ne_eq, Fin.ext_iff] at *; omega
  exact fun n hn h => (key n hn).1 h

/-- On an odd cycle of length `L`, a proper 3-colouring uses every colour. -/
lemma oddcycle_surj (L : ℕ) (hL : L % 2 = 1) (c : ℕ → Fin 3)
    (hs : ∀ n, n + 1 < L → c n ≠ c (n + 1)) (hw : c (L - 1) ≠ c 0) (col : Fin 3) :
    ∃ n < L, c n = col := by
  by_contra hc
  push Not at hc
  have := alt_path c col (L - 1) (fun n hn => hc n (by omega)) (fun n hn => hs n (by omega))
    (L - 1) le_rfl (by omega)
  exact hw this


/-- arc colouring as a function of `ℕ`. -/
def arcA (f : Vtx v → Fin 3) (τ : Fin 3) (i : Fin v) (n : ℕ) : Fin 3 :=
  if h : n < v then f (.A τ i ⟨n, h⟩) else 0

def arcD (f : Vtx v → Fin 3) (τ : Fin 3) (k : Fin v) (n : ℕ) : Fin 3 :=
  if h : n < v then f (.D τ k ⟨n, h⟩) else 0

lemma arcA_eq (f : Vtx v → Fin 3) (τ : Fin 3) (i : Fin v) {n : ℕ} (h : n < v) :
    arcA f τ i n = f (.A τ i ⟨n, h⟩) := by simp [arcA, h]
lemma arcD_eq (f : Vtx v → Fin 3) (τ : Fin 3) (k : Fin v) {n : ℕ} (h : n < v) :
    arcD f τ k n = f (.D τ k ⟨n, h⟩) := by simp [arcD, h]

def MonoB (f : Vtx v → Fin 3) (τ : Fin 3) (i x : Fin v) : Prop :=
  ∀ j j', f (.B τ i j x) = f (.B τ i j' x)
def MonoC (f : Vtx v → Fin 3) (τ : Fin 3) (k y : Fin v) : Prop :=
  ∀ l l', f (.C τ k l y) = f (.C τ k l' y)
def PA (f : Vtx v → Fin 3) (τ : Fin 3) : Prop := ∀ i, ∃ x, MonoB f τ i x
def QD (f : Vtx v → Fin 3) (τ : Fin 3) : Prop := ∀ k, ∃ y, MonoC f τ k y

/-- endpoint colours of the arcs. -/
def endA (f : Vtx v → Fin 3) (τ : Fin 3) (n : ℕ) : Fin 3 :=
  if h : n < v then f (.A τ ⟨n, h⟩ ⟨0, by omega⟩) else 0
def endD (f : Vtx v → Fin 3) (τ : Fin 3) (n : ℕ) : Fin 3 :=
  if h : n < v then f (.D τ ⟨n, h⟩ ⟨0, by omega⟩) else 0

lemma endA_eq (f : Vtx v → Fin 3) (τ : Fin 3) {n : ℕ} (h : n < v) :
    endA f τ n = f (.A τ ⟨n, h⟩ ⟨0, by omega⟩) := by simp [endA, h]
lemma endD_eq (f : Vtx v → Fin 3) (τ : Fin 3) {n : ℕ} (h : n < v) :
    endD f τ n = f (.D τ ⟨n, h⟩ ⟨0, by omega⟩) := by simp [endD, h]

def Mono {α : Type*} (g : α → Fin 3) : Prop := ∀ a a', g a = g a'

section NonCol

variable (hv3 : 3 ≤ v) (hodd : v % 2 = 1) (f : Vtx v → Fin 3)
  (hf : ∀ a b, (W v).Adj a b → f a ≠ f b)
include hv3 hodd hf

omit hv3 hodd in
lemma arcA_succ (τ : Fin 3) (i : Fin v) (n : ℕ) (hn : n + 1 < v) :
    arcA f τ i n ≠ arcA f τ i (n + 1) := by
  rw [arcA_eq f τ i (by omega), arcA_eq f τ i hn]
  apply hf
  apply W_adj_of_R
  · simp
  · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

omit hv3 hodd in
lemma arcD_succ (τ : Fin 3) (k : Fin v) (n : ℕ) (hn : n + 1 < v) :
    arcD f τ k n ≠ arcD f τ k (n + 1) := by
  rw [arcD_eq f τ k (by omega), arcD_eq f τ k hn]
  apply hf
  apply W_adj_of_R
  · simp
  · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩

lemma arcA_ends (τ : Fin 3) (i : Fin v) (b : Fin 3) (hb : ∀ j, f (.A τ i j) ≠ b) :
    f (.A τ i ⟨v - 1, by omega⟩) = f (.A τ i ⟨0, by omega⟩) := by
  have := alt_path (arcA f τ i) b (v - 1)
    (fun n hn => by rw [arcA_eq f τ i (by omega)]; exact hb _)
    (fun n hn => arcA_succ f hf τ i n (by omega)) (v - 1) le_rfl (by omega)
  rwa [arcA_eq f τ i (by omega), arcA_eq f τ i (by omega)] at this

lemma arcD_ends (τ : Fin 3) (k : Fin v) (b : Fin 3) (hb : ∀ l, f (.D τ k l) ≠ b) :
    f (.D τ k ⟨v - 1, by omega⟩) = f (.D τ k ⟨0, by omega⟩) := by
  have := alt_path (arcD f τ k) b (v - 1)
    (fun n hn => by rw [arcD_eq f τ k (by omega)]; exact hb _)
    (fun n hn => arcD_succ f hf τ k n (by omega)) (v - 1) le_rfl (by omega)
  rwa [arcD_eq f τ k (by omega), arcD_eq f τ k (by omega)] at this

omit hv3 hodd in
lemma monoB_or_monoC (τ : Fin 3) (i x : Fin v) : MonoB f τ i x ∨ MonoC f τ x i :=
  fin3_bip (fun j => f (.B τ i j x)) (fun l => f (.C τ x l i)) fun j l =>
    hf _ _ (W_adj_of_R (by simp) ⟨rfl, rfl, rfl⟩)

omit hv3 hodd in
lemma PA_or_QD (τ : Fin 3) : PA f τ ∨ QD f τ := by
  by_contra h
  simp only [PA, QD, not_or, not_forall, not_exists] at h
  obtain ⟨⟨i, hi⟩, ⟨k, hk⟩⟩ := h
  rcases monoB_or_monoC f hf τ i k with h | h
  · exact hi k h
  · exact hk i h

lemma PA_ends (τ : Fin 3) (h : PA f τ) (i : Fin v) :
    f (.A τ i ⟨v - 1, by omega⟩) = f (.A τ i ⟨0, by omega⟩) := by
  obtain ⟨x, hx⟩ := h i
  refine arcA_ends hv3 hodd f hf τ i (f (.B τ i ⟨0, by omega⟩ x)) fun j => ?_
  rw [hx ⟨0, by omega⟩ j]
  exact hf _ _ (W_adj_of_R (by simp) ⟨rfl, rfl, rfl⟩)

lemma QD_ends (τ : Fin 3) (h : QD f τ) (k : Fin v) :
    f (.D τ k ⟨v - 1, by omega⟩) = f (.D τ k ⟨0, by omega⟩) := by
  obtain ⟨y, hy⟩ := h k
  refine arcD_ends hv3 hodd f hf τ k (f (.C τ k ⟨0, by omega⟩ y)) fun l => ?_
  rw [hy ⟨0, by omega⟩ l]
  exact hf _ _ (W_adj_of_R (by simp) ⟨rfl, rfl, rfl⟩)

lemma PA_surj (τ : Fin 3) (h : PA f τ) (col : Fin 3) :
    ∃ i : Fin v, f (.A τ i ⟨0, by omega⟩) = col := by
  obtain ⟨n, hn, e⟩ := oddcycle_surj v hodd (endA (v := v) f τ)
    (fun n hn => by
      rw [endA_eq f τ (by omega), endA_eq f τ hn]
      rw [← PA_ends hv3 hodd f hf τ h]
      exact hf _ _ (W_adj_of_R (by simp)
        ⟨rfl, Or.inr (Or.inl ⟨by simp; omega, rfl, rfl⟩)⟩))
    (by
      rw [endA_eq f τ (by omega), endA_eq f τ (by omega)]
      rw [← PA_ends hv3 hodd f hf τ h]
      exact hf _ _ (W_adj_of_R (by simp; omega)
        ⟨rfl, Or.inr (Or.inr ⟨by simp; omega, by simp; omega, rfl, rfl⟩)⟩)) col
  refine ⟨⟨n, hn⟩, ?_⟩
  rwa [endA_eq f τ hn] at e

lemma QD_surj (τ : Fin 3) (h : QD f τ) (col : Fin 3) :
    ∃ k : Fin v, f (.D τ k ⟨0, by omega⟩) = col := by
  obtain ⟨n, hn, e⟩ := oddcycle_surj v hodd (endD (v := v) f τ)
    (fun n hn => by
      rw [endD_eq f τ (by omega), endD_eq f τ hn]
      rw [← QD_ends hv3 hodd f hf τ h]
      exact hf _ _ (W_adj_of_R (by simp)
        ⟨rfl, Or.inr (Or.inl ⟨by simp; omega, rfl, rfl⟩)⟩))
    (by
      rw [endD_eq f τ (by omega), endD_eq f τ (by omega)]
      rw [← QD_ends hv3 hodd f hf τ h]
      exact hf _ _ (W_adj_of_R (by simp; omega)
        ⟨rfl, Or.inr (Or.inr ⟨by simp; omega, by simp; omega, rfl, rfl⟩)⟩)) col
  refine ⟨⟨n, hn⟩, ?_⟩
  rwa [endD_eq f τ hn] at e

lemma PA_notE (τ : Fin 3) (h : PA f τ) : ¬ Mono (fun i => f (.E τ i)) := by
  intro hm
  obtain ⟨i, hi⟩ := PA_surj hv3 hodd f hf τ h (f (.E τ ⟨0, by omega⟩))
  exact hf (.E τ i) (.A τ i ⟨0, by omega⟩) (W_adj_of_R (by simp) ⟨rfl, rfl, rfl⟩)
    (by rw [hi]; exact hm _ _)

lemma PA_notF (τ : Fin 3) (h : PA f τ) : ¬ Mono (fun i => f (.F τ i)) := by
  intro hm
  obtain ⟨i, hi⟩ := PA_surj hv3 hodd f hf τ h (f (.F τ ⟨0, by omega⟩))
  have := hf (.F τ i) (.A τ i ⟨v - 1, by omega⟩)
    (W_adj_of_R (by simp) ⟨rfl, rfl, by simp; omega⟩)
  rw [PA_ends hv3 hodd f hf τ h, hi] at this
  exact this (hm _ _)

lemma QD_notG (τ : Fin 3) (h : QD f τ) : ¬ Mono (fun k => f (.G τ k)) := by
  intro hm
  obtain ⟨k, hk⟩ := QD_surj hv3 hodd f hf τ h (f (.G τ ⟨0, by omega⟩))
  exact hf (.G τ k) (.D τ k ⟨0, by omega⟩) (W_adj_of_R (by simp) ⟨rfl, rfl, rfl⟩)
    (by rw [hk]; exact hm _ _)

lemma QD_notH (τ : Fin 3) (h : QD f τ) : ¬ Mono (fun k => f (.H τ k)) := by
  intro hm
  obtain ⟨k, hk⟩ := QD_surj hv3 hodd f hf τ h (f (.H τ ⟨0, by omega⟩))
  have := hf (.H τ k) (.D τ k ⟨v - 1, by omega⟩)
    (W_adj_of_R (by simp) ⟨rfl, rfl, by simp; omega⟩)
  rw [QD_ends hv3 hodd f hf τ h, hk] at this
  exact this (hm _ _)

omit hv3 hodd in
lemma EF_mono (τ : Fin 3) :
    Mono (fun i => f (.E τ i)) ∨ Mono (fun j => f (.F (τ + 1) j)) :=
  fin3_bip _ _ fun i j => hf _ _ (W_adj_of_R (by simp) rfl)

omit hv3 hodd in
lemma GH_mono (τ : Fin 3) :
    Mono (fun k => f (.G τ k)) ∨ Mono (fun l => f (.H (τ + 1) l)) :=
  fin3_bip _ _ fun i j => hf _ _ (W_adj_of_R (by simp) rfl)

lemma PA_step (τ : Fin 3) : PA f (τ + 1) ↔ ¬ PA f τ := by
  constructor
  · intro h1 h0
    rcases EF_mono f hf τ with h | h
    · exact PA_notE hv3 hodd f hf τ h0 h
    · exact PA_notF hv3 hodd f hf (τ + 1) h1 h
  · intro h0
    have hq := (PA_or_QD f hf τ).resolve_left h0
    rcases GH_mono f hf τ with h | h
    · exact absurd h (QD_notG hv3 hodd f hf τ hq)
    · rcases PA_or_QD f hf (τ + 1) with h' | h'
      · exact h'
      · exact absurd h (QD_notH hv3 hodd f hf (τ + 1) h')

end NonCol

theorem W_not_colorable (hv3 : 3 ≤ v) (hodd : v % 2 = 1) : ¬ (W v).Colorable 3 := by
  rintro ⟨c⟩
  have hf : ∀ a b, (W v).Adj a b → c a ≠ c b := fun a b h => c.valid h
  have h0 := PA_step hv3 hodd c hf 0
  have h1 := PA_step hv3 hodd c hf 1
  have h2 := PA_step hv3 hodd c hf 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl] at h0 h1 h2
  tauto

/-! ### Colouring helpers -/

def third (a b : Fin 3) : Fin 3 := if a ≠ 0 ∧ b ≠ 0 then 0 else if a ≠ 1 ∧ b ≠ 1 then 1 else 2
lemma third_ne_left (a b : Fin 3) : third a b ≠ a := by revert a b; decide
lemma third_ne_right (a b : Fin 3) : third a b ≠ b := by revert a b; decide

/-- proper colouring of an odd cycle of length `v` with one exceptional vertex `i0`. -/
def exc1 (i0 : ℕ) (w u u' : Fin 3) (i : ℕ) : Fin 3 :=
  if i = i0 then w
  else if i < i0 then (if (i + i0) % 2 = 0 then u else u')
  else (if (i + i0) % 2 = 1 then u else u')

lemma exc1_proper (hv3 : 3 ≤ v) (hodd : v % 2 = 1) {i0 : ℕ} (hi0 : i0 < v) {w u u' : Fin 3}
    (h1 : w ≠ u) (h2 : w ≠ u') (h3 : u ≠ u') {i i' : ℕ}
    (h : i' = i + 1 ∨ (i + 1 = v ∧ i' = 0)) :
    exc1 i0 w u u' i ≠ exc1 i0 w u u' i' := by
  unfold exc1
  split_ifs <;> first
    | exact h1 | exact h2 | exact h3 | exact h1.symm | exact h2.symm | exact h3.symm
    | (exfalso; omega)

lemma exc1_ne_w (i0 : ℕ) {w u u' : Fin 3} (h1 : w ≠ u) (h2 : w ≠ u') {i : ℕ} (h : i ≠ i0) :
    exc1 i0 w u u' i ≠ w := by
  unfold exc1; split_ifs <;> first | exact h1.symm | exact h2.symm | exact absurd ‹_› h

lemma exc1_at (i0 : ℕ) (w u u' : Fin 3) : exc1 i0 w u u' i0 = w := by simp [exc1]

/-- proper colouring of the cycle `Fin v × Fin v` with one exceptional vertex `(i0, j0)`. -/
def exc2 (i0 j0 : ℕ) (w u u' : Fin 3) (i j : ℕ) : Fin 3 :=
  if i = i0 ∧ j = j0 then w
  else if i < i0 ∨ (i = i0 ∧ j < j0) then
    (if (i + j + i0 + j0) % 2 = 0 then u else u')
  else (if (i + j + i0 + j0) % 2 = 1 then u else u')

lemma exc2_proper (hv3 : 3 ≤ v) (hodd : v % 2 = 1) {i0 j0 : ℕ} (hi0 : i0 < v) (hj0 : j0 < v)
    {w u u' : Fin 3} (h1 : w ≠ u) (h2 : w ≠ u') (h3 : u ≠ u') (i j i' j' : Fin v)
    (h : CycSucc i j i' j') :
    exc2 i0 j0 w u u' i.val j.val ≠ exc2 i0 j0 w u u' i'.val j'.val := by
  have := i.isLt; have := i'.isLt; have := j.isLt; have := j'.isLt
  unfold CycSucc at h
  unfold exc2
  split_ifs <;> first
    | exact h1 | exact h2 | exact h3 | exact h1.symm | exact h2.symm | exact h3.symm
    | (exfalso; omega)

lemma exc2_ne_w (i0 j0 : ℕ) {w u u' : Fin 3} (h1 : w ≠ u) (h2 : w ≠ u') {i j : ℕ}
    (h : ¬ (i = i0 ∧ j = j0)) : exc2 i0 j0 w u u' i j ≠ w := by
  unfold exc2
  split_ifs <;> first | exact h1.symm | exact h2.symm

lemma exc2_at (i0 j0 : ℕ) (w u u' : Fin 3) : exc2 i0 j0 w u u' i0 j0 = w := by
  simp [exc2]

/-- periodic colouring of the arcs from the endpoint colours `c`. -/
def per (c : ℕ → Fin 3) (i j : ℕ) : Fin 3 := if j % 2 = 0 then c i else c i + 1

lemma per_even (c : ℕ → Fin 3) {i j : ℕ} (h : j % 2 = 0) : per c i j = c i := by
  simp [per, h]

lemma per_proper (hodd : v % 2 = 1) (c : ℕ → Fin 3)
    (hc : ∀ i i', i < v → i' < v → (i' = i + 1 ∨ (i + 1 = v ∧ i' = 0)) → c i ≠ c i')
    (i j i' j' : Fin v) (h : CycSucc i j i' j') :
    per c i.val j.val ≠ per c i'.val j'.val := by
  have hne : ∀ x : Fin 3, x ≠ x + 1 := by decide
  have := i.isLt; have := i'.isLt
  unfold CycSucc at h
  rcases h with ⟨hi, hj⟩ | ⟨hj, hj', hi⟩ | ⟨hj, hi, hj', hi'⟩
  · rw [hi]
    unfold per
    split_ifs <;> first | exact hne _ | exact (hne _).symm | (exfalso; omega)
  · have := hc i i' (by omega) (by omega) (Or.inl hi)
    rwa [per_even c (by omega), per_even c (by omega)]
  · have := hc i i' (by omega) (by omega) (Or.inr ⟨hi, hi'⟩)
    rwa [per_even c (by omega), per_even c (by omega)]

lemma per_ne_add2 (c : ℕ → Fin 3) (i j : ℕ) : per c i j ≠ c i + 2 := by
  unfold per; split_ifs
  · generalize c i = x; revert x; decide
  · generalize c i = x; revert x; decide

lemma add2_ne (x : Fin 3) : x + 2 ≠ x := by revert x; decide

/-! ### Colouring framework -/

structure Col (v : ℕ) where
  a : Fin 3 → Fin v → Fin v → Fin 3
  b : Fin 3 → Fin v → Fin v → Fin v → Fin 3
  c : Fin 3 → Fin v → Fin v → Fin v → Fin 3
  d : Fin 3 → Fin v → Fin v → Fin 3
  e : Fin 3 → Fin v → Fin 3
  f : Fin 3 → Fin v → Fin 3
  g : Fin 3 → Fin v → Fin 3
  h : Fin 3 → Fin v → Fin 3

def Col.toFun (K : Col v) : Vtx v → Fin 3
  | .A τ i j => K.a τ i j
  | .B τ i j x => K.b τ i j x
  | .C τ k l y => K.c τ k l y
  | .D τ k l => K.d τ k l
  | .E τ i => K.e τ i
  | .F τ i => K.f τ i
  | .G τ k => K.g τ k
  | .H τ k => K.h τ k

structure Col.Good (K : Col v) (Ex : Vtx v → Vtx v → Prop) : Prop where
  aa : ∀ τ i j i' j', CycSucc i j i' j' → K.a τ i j ≠ K.a τ i' j'
  ab : ∀ τ i j x, ¬ Ex (.A τ i j) (.B τ i j x) → K.a τ i j ≠ K.b τ i j x
  bc : ∀ τ i j x l, ¬ Ex (.B τ i j x) (.C τ x l i) → K.b τ i j x ≠ K.c τ x l i
  dc : ∀ τ k l y, K.d τ k l ≠ K.c τ k l y
  dd : ∀ τ k l k' l', CycSucc k l k' l' → K.d τ k l ≠ K.d τ k' l'
  ea : ∀ τ i (j : Fin v), j.val = 0 → K.e τ i ≠ K.a τ i j
  fa : ∀ τ i (j : Fin v), j.val + 1 = v → K.f τ i ≠ K.a τ i j
  gd : ∀ τ k (l : Fin v), l.val = 0 → K.g τ k ≠ K.d τ k l
  hd : ∀ τ k (l : Fin v), l.val + 1 = v → K.h τ k ≠ K.d τ k l
  ef : ∀ τ i j, ¬ Ex (.E τ i) (.F (τ + 1) j) → K.e τ i ≠ K.f (τ + 1) j
  gh : ∀ τ k l, K.g τ k ≠ K.h (τ + 1) l

lemma Col.Good.R_ne {K : Col v} {p q : Vtx v} (hK : K.Good (fun x y => s(x, y) = s(p, q)))
    (a b : Vtx v) (hR : R a b) (hex : s(a, b) ≠ s(p, q)) : K.toFun a ≠ K.toFun b := by
  cases a <;> cases b <;> simp only [R] at hR
  · obtain ⟨rfl, h⟩ := hR; exact hK.aa _ _ _ _ _ h
  · obtain ⟨rfl, rfl, rfl⟩ := hR; exact hK.ab _ _ _ _ hex
  · obtain ⟨rfl, rfl, rfl⟩ := hR; exact hK.bc _ _ _ _ _ hex
  · obtain ⟨rfl, rfl, rfl⟩ := hR; exact hK.dc _ _ _ _
  · obtain ⟨rfl, h⟩ := hR; exact hK.dd _ _ _ _ _ h
  · obtain ⟨rfl, rfl, h⟩ := hR; exact hK.ea _ _ _ h
  · rename_i τ i τ' j
    subst hR; exact hK.ef _ _ _ hex
  · obtain ⟨rfl, rfl, h⟩ := hR; exact hK.fa _ _ _ h
  · obtain ⟨rfl, rfl, h⟩ := hR; exact hK.gd _ _ _ h
  · subst hR; exact hK.gh _ _ _
  · obtain ⟨rfl, rfl, h⟩ := hR; exact hK.hd _ _ _ h

/-- `e = s(p, q)` is a critical edge: `W − e` is 3-colourable. -/
def Crit (p q : Vtx v) : Prop :=
  ∃ col : Vtx v → Fin 3, ∀ a b, (W v).Adj a b → s(a, b) ≠ s(p, q) → col a ≠ col b

lemma Col.Good.crit {K : Col v} {p q : Vtx v}
    (hK : K.Good (fun x y => s(x, y) = s(p, q))) : Crit p q := by
  refine ⟨K.toFun, fun a b hab hex => ?_⟩
  rcases hab.2 with h | h
  · exact hK.R_ne a b h hex
  · exact (hK.R_ne b a h (by rwa [Sym2.eq_swap])).symm


/-! ### The standard colouring of `W − e` for `e` an `A–B` or `B–C` edge of block 0 -/

/-- endpoint colours used for periodic blocks. -/
def c1 : ℕ → Fin 3 := exc1 0 0 1 2

lemma c1_proper (hv3 : 3 ≤ v) (hodd : v % 2 = 1) (i i' : ℕ) (_ : i < v) (_ : i' < v)
    (h : i' = i + 1 ∨ (i + 1 = v ∧ i' = 0)) : c1 i ≠ c1 i' :=
  exc1_proper hv3 hodd (by omega) (by decide) (by decide) (by decide) h

/-- `mode = false`: delete `A(i0,j0) – B(i0,j0,x0)`; `mode = true`: delete
`B(i0,j0,x0) – C(x0,l0,i0)`. -/
def Kstd (mode : Bool) (i0 j0 x0 l0 : Fin v) : Col v where
  a τ i j := if τ = 0 then exc2 i0 j0 0 1 2 i j else if τ = 1 then per c1 i j
    else exc2 0 1 1 0 2 i j
  b τ i j x := if τ = 0 then (if i = i0 ∧ j = j0 ∧ (mode = true ∨ x ≠ x0) then 1 else 0)
    else if τ = 1 then c1 i + 2 else third (exc2 0 1 1 0 2 i j) (c1 x + 2)
  c τ k l y := if τ = 0 then (if k = x0 ∧ l = l0 then 1 else 2)
    else if τ = 1 then third (c1 y + 2) (exc2 0 1 2 0 1 k l) else c1 k + 2
  d τ k l := if τ = 0 then exc2 x0 l0 2 0 1 k l else if τ = 1 then exc2 0 1 2 0 1 k l
    else per c1 k l
  e τ i := if τ = 0 then 0 else if τ = 1 then third (c1 i) 1 else 1
  f τ i := if τ = 0 then third (exc2 i0 j0 0 1 2 i (v - 1)) 1
    else if τ = 1 then third (c1 i) 0 else 1
  g τ k := if τ = 0 then third (exc2 x0 l0 2 0 1 k 0) 2 else if τ = 1 then 2
    else third (c1 k) 2
  h τ k := if τ = 0 then 2 else if τ = 1 then 2 else third (c1 k) 2

def stdP (mode : Bool) (i0 j0 x0 : Fin v) : Vtx v :=
  if mode then .B 0 i0 j0 x0 else .A 0 i0 j0
def stdQ (mode : Bool) (i0 j0 x0 l0 : Fin v) : Vtx v :=
  if mode then .C 0 x0 l0 i0 else .B 0 i0 j0 x0

theorem Kstd_good (hv3 : 3 ≤ v) (hodd : v % 2 = 1) (mode : Bool) (i0 j0 x0 l0 : Fin v)
    (hj0 : j0.val ≠ 0) (hl0 : l0.val + 1 ≠ v) :
    (Kstd mode i0 j0 x0 l0).Good
      (fun x y => s(x, y) = s(stdP mode i0 j0 x0, stdQ mode i0 j0 x0 l0)) where
  aa τ i j i' j' h := by
    fin_cases τ <;> simp only [Kstd] <;> norm_num
    · exact exc2_proper hv3 hodd i0.isLt j0.isLt (by decide) (by decide) (by decide) _ _ _ _ h
    · exact per_proper hodd c1 (c1_proper hv3 hodd) _ _ _ _ h
    · exact exc2_proper hv3 hodd (by omega) (by omega) (by decide) (by decide) (by decide)
        _ _ _ _ h
  ab τ i j x hex := by
    fin_cases τ <;> simp only [Kstd] <;> norm_num
    · by_cases hij : i = i0 ∧ j = j0
      · obtain ⟨rfl, rfl⟩ := hij
        rw [exc2_at]
        by_cases hm : mode = true ∨ x ≠ x0
        · simp [hm]
        · push Not at hm
          obtain ⟨hm, rfl⟩ := hm
          exact absurd (by simp [stdP, stdQ, hm]) hex
      · have : exc2 i0 j0 0 1 2 i j ≠ 0 :=
          exc2_ne_w _ _ (by decide) (by decide) (by rw [Fin.ext_iff, Fin.ext_iff] at hij; exact hij)
        simp only [show ¬(i = i0 ∧ j = j0 ∧ (mode = true ∨ x ≠ x0)) from
          fun h => hij ⟨h.1, h.2.1⟩, ite_false]
        exact this
    · exact per_ne_add2 _ _ _
    · exact (third_ne_left _ _).symm
  bc τ i j x l hex := by
    fin_cases τ <;> simp only [Kstd] <;> norm_num
    · split_ifs with h1 h2 <;> try decide
      obtain ⟨rfl, rfl, hm⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      have hm : mode = true := by simpa using hm
      exact absurd (by simp [stdP, stdQ, hm]) hex
    · exact (third_ne_left _ _).symm
    · exact third_ne_right _ _
  dc τ k l y := by
    fin_cases τ <;> simp only [Kstd] <;> norm_num
    · split_ifs with h1
      · obtain ⟨rfl, rfl⟩ := h1; rw [exc2_at]; decide
      · exact exc2_ne_w _ _ (by decide) (by decide)
          (by rw [Fin.ext_iff, Fin.ext_iff] at h1; exact h1)
    · exact (third_ne_right _ _).symm
    · exact per_ne_add2 _ _ _
  dd τ k l k' l' h := by
    fin_cases τ <;> simp only [Kstd] <;> norm_num
    · exact exc2_proper hv3 hodd x0.isLt l0.isLt (by decide) (by decide) (by decide) _ _ _ _ h
    · exact exc2_proper hv3 hodd (by omega) (by omega) (by decide) (by decide) (by decide)
        _ _ _ _ h
    · exact per_proper hodd c1 (c1_proper hv3 hodd) _ _ _ _ h
  ea τ i j hj := by
    fin_cases τ <;> simp only [Kstd] <;> norm_num
    · exact (exc2_ne_w _ _ (by decide) (by decide) (by omega)).symm
    · rw [per_even c1 (by omega)]; exact third_ne_left _ _
    · exact (exc2_ne_w _ _ (by decide) (by decide) (by omega)).symm
  fa τ i j hj := by
    have hj' : j.val = v - 1 := by omega
    fin_cases τ <;> simp only [Kstd] <;> norm_num
    · rw [hj']; exact third_ne_left _ _
    · rw [per_even c1 (by omega)]; exact third_ne_left _ _
    · exact (exc2_ne_w _ _ (by decide) (by decide) (by omega)).symm
  gd τ k l hl := by
    fin_cases τ <;> simp only [Kstd] <;> norm_num
    · rw [hl]; exact third_ne_left _ _
    · exact (exc2_ne_w _ _ (by decide) (by decide) (by omega)).symm
    · rw [per_even c1 (by omega)]; exact third_ne_left _ _
  hd τ k l hl := by
    fin_cases τ <;> simp only [Kstd] <;> norm_num
    · exact (exc2_ne_w _ _ (by decide) (by decide) (by omega)).symm
    · exact (exc2_ne_w _ _ (by decide) (by decide) (by omega)).symm
    · rw [per_even c1 (by omega)]; exact third_ne_left _ _
  ef τ i j _ := by
    fin_cases τ <;> simp only [Kstd] <;> norm_num
    · exact (third_ne_right _ _).symm
    · exact third_ne_right _ _
    · exact (third_ne_right _ _).symm
  gh τ k l := by
    fin_cases τ <;> simp only [Kstd] <;> norm_num
    · exact third_ne_right _ _
    · exact (third_ne_right _ _).symm
    · exact third_ne_right _ _


/-! ### The colouring of `W − e` for `e = E(0,i0) – F(1,j0)` -/

def Kef (i0 j0 : Fin v) : Col v where
  a τ i j := if τ = 0 then per (exc1 i0 0 1 2) i j else if τ = 1 then per (exc1 j0 1 0 2) i j
    else exc2 0 1 1 0 2 i j
  b τ i j x := if τ = 0 then exc1 i0 0 1 2 i + 2 else if τ = 1 then exc1 j0 1 0 2 i + 2
    else third (exc2 0 1 1 0 2 i j) (c1 x + 2)
  c τ k l y := if τ = 0 then third (exc1 i0 0 1 2 y + 2) (exc2 0 1 2 0 1 k l)
    else if τ = 1 then third (exc1 j0 1 0 2 y + 2) (exc2 0 1 0 1 2 k l) else c1 k + 2
  d τ k l := if τ = 0 then exc2 0 1 2 0 1 k l else if τ = 1 then exc2 0 1 0 1 2 k l
    else per c1 k l
  e τ i := if τ = 0 then (if i = i0 then 2 else 0) else if τ = 1 then third (exc1 j0 1 0 2 i) 1
    else 1
  f τ i := if τ = 0 then third (exc1 i0 0 1 2 i) 1 else if τ = 1 then (if i = j0 then 2 else 1)
    else 1
  g τ k := if τ = 0 then 2 else if τ = 1 then 0 else third (c1 k) 2
  h τ k := if τ = 0 then 2 else if τ = 1 then 0 else third (c1 k) 0

theorem Kef_good (hv3 : 3 ≤ v) (hodd : v % 2 = 1) (i0 j0 : Fin v) :
    (Kef i0 j0).Good (fun x y => s(x, y) = s(.E 0 i0, .F 1 j0)) where
  aa τ i j i' j' h := by
    fin_cases τ <;> simp only [Kef] <;> norm_num
    · exact per_proper hodd _ (fun _ _ _ _ h => exc1_proper hv3 hodd i0.isLt (by decide)
        (by decide) (by decide) h) _ _ _ _ h
    · exact per_proper hodd _ (fun _ _ _ _ h => exc1_proper hv3 hodd j0.isLt (by decide)
        (by decide) (by decide) h) _ _ _ _ h
    · exact exc2_proper hv3 hodd (by omega) (by omega) (by decide) (by decide) (by decide)
        _ _ _ _ h
  ab τ i j x _ := by
    fin_cases τ <;> simp only [Kef] <;> norm_num
    · exact per_ne_add2 _ _ _
    · exact per_ne_add2 _ _ _
    · exact (third_ne_left _ _).symm
  bc τ i j x l _ := by
    fin_cases τ <;> simp only [Kef] <;> norm_num
    · exact (third_ne_left _ _).symm
    · exact (third_ne_left _ _).symm
    · exact third_ne_right _ _
  dc τ k l y := by
    fin_cases τ <;> simp only [Kef] <;> norm_num
    · exact (third_ne_right _ _).symm
    · exact (third_ne_right _ _).symm
    · exact per_ne_add2 _ _ _
  dd τ k l k' l' h := by
    fin_cases τ <;> simp only [Kef] <;> norm_num
    · exact exc2_proper hv3 hodd (by omega) (by omega) (by decide) (by decide) (by decide)
        _ _ _ _ h
    · exact exc2_proper hv3 hodd (by omega) (by omega) (by decide) (by decide) (by decide)
        _ _ _ _ h
    · exact per_proper hodd c1 (c1_proper hv3 hodd) _ _ _ _ h
  ea τ i j hj := by
    fin_cases τ <;> simp only [Kef] <;> norm_num
    · rw [per_even _ (by omega)]
      split_ifs with hi
      · subst hi; rw [exc1_at]; decide
      · exact (exc1_ne_w _ (by decide) (by decide) (fun h => hi (Fin.ext h))).symm
    · rw [per_even _ (by omega)]; exact third_ne_left _ _
    · exact (exc2_ne_w _ _ (by decide) (by decide) (by omega)).symm
  fa τ i j hj := by
    fin_cases τ <;> simp only [Kef] <;> norm_num
    · rw [per_even _ (by omega)]; exact third_ne_left _ _
    · rw [per_even _ (by omega)]
      split_ifs with hi
      · subst hi; rw [exc1_at]; decide
      · exact (exc1_ne_w _ (by decide) (by decide) (fun h => hi (Fin.ext h))).symm
    · exact (exc2_ne_w _ _ (by decide) (by decide) (by omega)).symm
  gd τ k l hl := by
    fin_cases τ <;> simp only [Kef] <;> norm_num
    · exact (exc2_ne_w _ _ (by decide) (by decide) (by omega)).symm
    · exact (exc2_ne_w _ _ (by decide) (by decide) (by omega)).symm
    · rw [per_even c1 (by omega)]; exact third_ne_left _ _
  hd τ k l hl := by
    fin_cases τ <;> simp only [Kef] <;> norm_num
    · exact (exc2_ne_w _ _ (by decide) (by decide) (by omega)).symm
    · exact (exc2_ne_w _ _ (by decide) (by decide) (by omega)).symm
    · rw [per_even c1 (by omega)]; exact third_ne_left _ _
  ef τ i j hex := by
    fin_cases τ <;> simp only [Kef] <;> norm_num
    · split_ifs with h1 h2 <;> try decide
      subst h1; subst h2; exact absurd rfl hex
    · exact third_ne_right _ _
    · exact (third_ne_right _ _).symm
  gh τ k l := by
    fin_cases τ <;> simp only [Kef] <;> norm_num
    · exact (third_ne_right _ _).symm
    · exact third_ne_right _ _


/-! ### Symmetries of `W` -/

lemma crit_map {p q : Vtx v} (φ ψ : Vtx v → Vtx v)
    (hψ : ∀ a b, (W v).Adj a b → (W v).Adj (ψ a) (ψ b)) (hφψ : ∀ a, φ (ψ a) = a)
    (h : Crit p q) : Crit (φ p) (φ q) := by
  obtain ⟨col, hcol⟩ := h
  refine ⟨col ∘ ψ, fun a b hab hex => hcol _ _ (hψ a b hab) fun he => hex ?_⟩
  have := congrArg (Sym2.map φ) he
  simpa [hφψ] using this

lemma adj_of_R_map (φ : Vtx v → Vtx v) (hinj : Function.Injective φ)
    (hR : ∀ a b, R a b → R (φ a) (φ b) ∨ R (φ b) (φ a)) (a b : Vtx v) (h : (W v).Adj a b) :
    (W v).Adj (φ a) (φ b) := by
  refine ⟨fun e => h.1 (hinj e), ?_⟩
  rcases h.2 with h | h
  · exact hR a b h
  · exact (hR b a h).symm

/-- rotation of the blocks. -/
def rot : Vtx v → Vtx v
  | .A τ i j => .A (τ + 1) i j
  | .B τ i j x => .B (τ + 1) i j x
  | .C τ k l y => .C (τ + 1) k l y
  | .D τ k l => .D (τ + 1) k l
  | .E τ i => .E (τ + 1) i
  | .F τ i => .F (τ + 1) i
  | .G τ k => .G (τ + 1) k
  | .H τ k => .H (τ + 1) k

lemma rot_inj : Function.Injective (rot (v := v)) := by
  intro a b h
  cases a <;> cases b <;> simp only [rot, Vtx.A.injEq, Vtx.B.injEq, Vtx.C.injEq, Vtx.D.injEq,
    Vtx.E.injEq, Vtx.F.injEq, Vtx.G.injEq, Vtx.H.injEq, reduceCtorEq, add_left_inj] at h ⊢ <;>
    tauto

lemma rot_R (a b : Vtx v) (h : R a b) : R (rot a) (rot b) ∨ R (rot b) (rot a) := by
  left
  cases a <;> cases b <;> simp only [R, rot, add_left_inj] at h ⊢ <;>
    tauto

lemma rot_adj (a b : Vtx v) (h : (W v).Adj a b) : (W v).Adj (rot a) (rot b) :=
  adj_of_R_map rot rot_inj rot_R a b h

lemma rot_rot_rot (a : Vtx v) : rot (rot (rot a)) = a := by
  have h3 : ∀ τ : Fin 3, τ + 1 + 1 + 1 = τ := by decide
  cases a <;> simp [rot, h3]

lemma crit_rot {p q : Vtx v} (h : Crit p q) : Crit (rot p) (rot q) :=
  crit_map rot (fun a => rot (rot a)) (fun _ _ hab => rot_adj _ _ (rot_adj _ _ hab))
    rot_rot_rot h

/-- the swap `A ↔ D`, `B ↔ C`, `E ↔ G`, `F ↔ H`. -/
def sig : Vtx v → Vtx v
  | .A τ i j => .D τ i j
  | .B τ i j x => .C τ i j x
  | .C τ k l y => .B τ k l y
  | .D τ k l => .A τ k l
  | .E τ i => .G τ i
  | .F τ i => .H τ i
  | .G τ k => .E τ k
  | .H τ k => .F τ k

lemma sig_sig (a : Vtx v) : sig (sig a) = a := by cases a <;> rfl

lemma sig_R (a b : Vtx v) (h : R a b) : R (sig a) (sig b) ∨ R (sig b) (sig a) := by
  cases a <;> cases b <;> simp only [R, sig] at h ⊢ <;> tauto

lemma sig_adj (a b : Vtx v) (h : (W v).Adj a b) : (W v).Adj (sig a) (sig b) :=
  adj_of_R_map sig (Function.LeftInverse.injective sig_sig) sig_R a b h

lemma crit_sig {p q : Vtx v} (h : Crit p q) : Crit (sig p) (sig q) :=
  crit_map sig sig sig_adj sig_sig h

/-- the mirror: reverse every index and negate the block. -/
def mir : Vtx v → Vtx v
  | .A τ i j => .A (-τ) i.rev j.rev
  | .B τ i j x => .B (-τ) i.rev j.rev x.rev
  | .C τ k l y => .C (-τ) k.rev l.rev y.rev
  | .D τ k l => .D (-τ) k.rev l.rev
  | .E τ i => .F (-τ) i.rev
  | .F τ i => .E (-τ) i.rev
  | .G τ k => .H (-τ) k.rev
  | .H τ k => .G (-τ) k.rev

lemma mir_mir (a : Vtx v) : mir (mir a) = a := by cases a <;> simp [mir]

lemma cycSucc_rev {i j i' j' : Fin v} (h : CycSucc i j i' j') :
    CycSucc i'.rev j'.rev i.rev j.rev := by
  unfold CycSucc at *
  simp only [Fin.val_rev]
  have := i.isLt; have := j.isLt; have := i'.isLt; have := j'.isLt
  omega

lemma mir_R (a b : Vtx v) (h : R a b) : R (mir a) (mir b) ∨ R (mir b) (mir a) := by
  have hneg : ∀ τ : Fin 3, -τ = -(τ + 1) + 1 := by decide
  cases a <;> cases b <;> simp only [R, mir] at h ⊢
  · obtain ⟨rfl, h⟩ := h; exact Or.inr ⟨rfl, cycSucc_rev h⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, h⟩ := h; exact Or.inr ⟨rfl, cycSucc_rev h⟩
  · obtain ⟨rfl, rfl, h⟩ := h
    refine Or.inl ⟨rfl, rfl, ?_⟩; simp only [Fin.val_rev]; omega
  · subst h; exact Or.inr (hneg _)
  · obtain ⟨rfl, rfl, h⟩ := h
    refine Or.inl ⟨rfl, rfl, ?_⟩; simp only [Fin.val_rev]; omega
  · obtain ⟨rfl, rfl, h⟩ := h
    refine Or.inl ⟨rfl, rfl, ?_⟩; simp only [Fin.val_rev]; omega
  · subst h; exact Or.inr (hneg _)
  · obtain ⟨rfl, rfl, h⟩ := h
    refine Or.inl ⟨rfl, rfl, ?_⟩; simp only [Fin.val_rev]; omega

lemma mir_adj (a b : Vtx v) (h : (W v).Adj a b) : (W v).Adj (mir a) (mir b) :=
  adj_of_R_map mir (Function.LeftInverse.injective mir_mir) mir_R a b h

lemma crit_mir {p q : Vtx v} (h : Crit p q) : Crit (mir p) (mir q) :=
  crit_map mir mir mir_adj mir_mir h


/-! ### Critical edges at every vertex -/

lemma crit_symm {p q : Vtx v} (h : Crit p q) : Crit q p := by
  obtain ⟨col, hcol⟩ := h
  exact ⟨col, fun a b hab hex => hcol a b hab (by rwa [Sym2.eq_swap (a := q)] at hex)⟩

lemma crit_rot_all {P : Fin 3 → Prop} (h0 : P 0) (hs : ∀ τ, P τ → P (τ + 1)) (τ : Fin 3) :
    P τ := by
  fin_cases τ
  · exact h0
  · exact hs 0 h0
  · exact hs 1 (hs 0 h0)

lemma crit_AB (hv3 : 3 ≤ v) (hodd : v % 2 = 1) (τ : Fin 3) (i j x : Fin v) :
    Crit (.A τ i j) (.B τ i j x) := by
  revert i j x
  refine crit_rot_all (P := fun τ => ∀ i j x : Fin v, Crit (.A τ i j) (.B τ i j x)) ?_ ?_ τ
  · intro i j x
    by_cases hj : j.val = 0
    · have := crit_mir ((Kstd_good hv3 hodd false i.rev j.rev x.rev ⟨0, by omega⟩
        (by simp [Fin.val_rev]; omega) (by simp; omega)).crit)
      simpa [stdP, stdQ, mir] using this
    · exact (Kstd_good hv3 hodd false i j x ⟨0, by omega⟩ hj (by simp; omega)).crit
  · intro τ h i j x
    simpa [rot] using crit_rot (h i j x)

lemma crit_BC (hv3 : 3 ≤ v) (hodd : v % 2 = 1) (τ : Fin 3) (i j x l : Fin v)
    (h1 : ¬ (j.val = 0 ∧ l.val = 0)) (h2 : ¬ (j.val + 1 = v ∧ l.val + 1 = v)) :
    Crit (.B τ i j x) (.C τ x l i) := by
  revert i j x l
  refine crit_rot_all (P := fun τ => ∀ i j x l : Fin v, ¬ (j.val = 0 ∧ l.val = 0) →
    ¬ (j.val + 1 = v ∧ l.val + 1 = v) → Crit (.B τ i j x) (.C τ x l i)) ?_ ?_ τ
  · intro i j x l h1 h2
    by_cases hj : j.val ≠ 0 ∧ l.val + 1 ≠ v
    · exact (Kstd_good hv3 hodd true i j x l hj.1 hj.2).crit
    · have := crit_mir ((Kstd_good hv3 hodd true i.rev j.rev x.rev l.rev
        (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega)).crit)
      simpa [stdP, stdQ, mir] using this
  · intro τ h i j x l h1 h2
    simpa [rot] using crit_rot (h i j x l h1 h2)

lemma crit_DC (hv3 : 3 ≤ v) (hodd : v % 2 = 1) (τ : Fin 3) (k l y : Fin v) :
    Crit (.D τ k l) (.C τ k l y) := by
  simpa [sig] using crit_sig (crit_AB hv3 hodd τ k l y)

lemma crit_EF (hv3 : 3 ≤ v) (hodd : v % 2 = 1) (τ : Fin 3) (i j : Fin v) :
    Crit (.E τ i) (.F (τ + 1) j) := by
  revert i j
  refine crit_rot_all (P := fun τ => ∀ i j : Fin v, Crit (.E τ i) (.F (τ + 1) j)) ?_ ?_ τ
  · intro i j; exact (Kef_good hv3 hodd i j).crit
  · intro τ h i j
    simpa [rot] using crit_rot (h i j)

lemma crit_GH (hv3 : 3 ≤ v) (hodd : v % 2 = 1) (τ : Fin 3) (k l : Fin v) :
    Crit (.G τ k) (.H (τ + 1) l) := by
  simpa [sig] using crit_sig (crit_EF hv3 hodd τ k l)


lemma crit_nbrs (hv3 : 3 ≤ v) (hodd : v % 2 = 1) (a : Vtx v) :
    ∃ S : Finset (Vtx v), v - 1 ≤ S.card ∧ ∀ b ∈ S, (W v).Adj a b ∧ Crit a b := by
  have hv0 : 0 < v := by omega
  cases a with
  | A τ i j =>
    refine ⟨Finset.univ.image (fun x => Vtx.B τ i j x), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]; simp
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff]
      exact fun x => ⟨W_adj_of_R (by simp) ⟨rfl, rfl, rfl⟩, crit_AB hv3 hodd τ i j x⟩
  | B τ i j x =>
    let ls : Fin v := if j.val = 0 then ⟨0, hv0⟩ else ⟨v - 1, by omega⟩
    refine ⟨(Finset.univ.erase ls).image (fun l => Vtx.C τ x l i), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]; simp
    · simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      intro l hl
      refine ⟨W_adj_of_R (by simp) ⟨rfl, rfl, rfl⟩, crit_BC hv3 hodd τ i j x l ?_ ?_⟩
      · rintro ⟨h1, h2⟩; apply hl; simp only [ls, h1, ite_true]; exact Fin.ext h2
      · rintro ⟨h1, h2⟩; apply hl; simp only [ls, show j.val ≠ 0 by omega, ite_false]
        exact Fin.ext (by simp; omega)
  | C τ k l y =>
    let js : Fin v := if l.val = 0 then ⟨0, hv0⟩ else ⟨v - 1, by omega⟩
    refine ⟨(Finset.univ.erase js).image (fun j => Vtx.B τ y j k), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]; simp
    · simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      intro j hj
      refine ⟨(W_adj_of_R (a := .B τ y j k) (b := .C τ k l y) (by simp) ⟨rfl, rfl, rfl⟩).symm,
        crit_symm (crit_BC hv3 hodd τ y j k l ?_ ?_)⟩
      · rintro ⟨h1, h2⟩; apply hj; simp only [js, h2, ite_true]; exact Fin.ext h1
      · rintro ⟨h1, h2⟩; apply hj; simp only [js, show l.val ≠ 0 by omega, ite_false]
        exact Fin.ext (by simp; omega)
  | D τ k l =>
    refine ⟨Finset.univ.image (fun y => Vtx.C τ k l y), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]; simp
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff]
      exact fun y => ⟨W_adj_of_R (by simp) ⟨rfl, rfl, rfl⟩, crit_DC hv3 hodd τ k l y⟩
  | E τ i =>
    refine ⟨Finset.univ.image (fun j => Vtx.F (τ + 1) j), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]; simp
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff]
      exact fun j => ⟨W_adj_of_R (by simp) rfl, crit_EF hv3 hodd τ i j⟩
  | F τ j =>
    refine ⟨Finset.univ.image (fun i => Vtx.E (τ - 1) i), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]; simp
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff]
      intro i
      have h := crit_EF hv3 hodd (τ - 1) i j
      rw [sub_add_cancel] at h
      exact ⟨(W_adj_of_R (a := .E (τ - 1) i) (b := .F τ j) (by simp)
        (sub_add_cancel τ 1).symm).symm, crit_symm h⟩
  | G τ k =>
    refine ⟨Finset.univ.image (fun l => Vtx.H (τ + 1) l), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]; simp
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff]
      exact fun l => ⟨W_adj_of_R (by simp) rfl, crit_GH hv3 hodd τ k l⟩
  | H τ l =>
    refine ⟨Finset.univ.image (fun k => Vtx.G (τ - 1) k), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)]; simp
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff]
      intro k
      have h := crit_GH hv3 hodd (τ - 1) k l
      rw [sub_add_cancel] at h
      exact ⟨(W_adj_of_R (a := .G (τ - 1) k) (b := .H τ l) (by simp)
        (sub_add_cancel τ 1).symm).symm, crit_symm h⟩

/-! ### Extracting an edge-minimal 4-chromatic subgraph -/

lemma colorable_of_crit {p q : Vtx v} (h : Crit p q) :
    ((W v).deleteEdges {s(p, q)}).Colorable 3 := by
  obtain ⟨col, hcol⟩ := h
  exact ⟨SimpleGraph.Coloring.mk col fun {a b} hab => by
    rw [SimpleGraph.deleteEdges_adj] at hab
    exact hcol a b hab.1 (by simpa using hab.2)⟩

theorem exists_min_sub {V : Type*} [Finite V] (G : SimpleGraph V) (hG : ¬ G.Colorable 3) :
    ∃ H ≤ G, ¬ H.Colorable 3 ∧ ∀ e ∈ H.edgeSet, (H.deleteEdges {e}).Colorable 3 := by
  classical
  have hex : ∃ n, ∃ H ≤ G, ¬ H.Colorable 3 ∧ H.edgeSet.ncard = n := ⟨_, G, le_rfl, hG, rfl⟩
  obtain ⟨H, hHG, hH, hcard⟩ := Nat.find_spec hex
  refine ⟨H, hHG, hH, fun e he => ?_⟩
  by_contra hc
  have hlt : (H.deleteEdges {e}).edgeSet.ncard < Nat.find hex := by
    rw [← hcard, SimpleGraph.edgeSet_deleteEdges]
    exact Set.ncard_sdiff_singleton_lt_of_mem he
  exact Nat.find_min hex hlt ⟨_, (SimpleGraph.deleteEdges_le _).trans hHG, hc, rfl⟩


/-- injection used to bound the number of vertices. -/
def enc (hv : 0 < v) : Vtx v → Fin 8 × Fin 3 × Fin v × Fin v × Fin v
  | .A τ i j => (0, τ, i, j, ⟨0, hv⟩)
  | .B τ i j x => (1, τ, i, j, x)
  | .C τ k l y => (2, τ, k, l, y)
  | .D τ k l => (3, τ, k, l, ⟨0, hv⟩)
  | .E τ i => (4, τ, i, ⟨0, hv⟩, ⟨0, hv⟩)
  | .F τ i => (5, τ, i, ⟨0, hv⟩, ⟨0, hv⟩)
  | .G τ k => (6, τ, k, ⟨0, hv⟩, ⟨0, hv⟩)
  | .H τ k => (7, τ, k, ⟨0, hv⟩, ⟨0, hv⟩)

lemma enc_inj (hv : 0 < v) : Function.Injective (enc hv) := by
  intro a b h
  cases a <;> cases b <;> simp_all [enc, Prod.ext_iff]

lemma card_le (hv : 0 < v) : Fintype.card (Vtx v) ≤ 24 * v ^ 3 := by
  have := Fintype.card_le_of_injective _ (enc_inj hv)
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  nlinarith

lemma card_ge : v ≤ Fintype.card (Vtx v) := by
  have := Fintype.card_le_of_injective (fun i : Fin v => Vtx.E 0 i)
    (fun i j h => by simpa using h)
  simpa using this

end Erdos1032.ST

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

variable (G) in
/-- A set of edges is critical if deleting them reduces the chromatic number. -/
def IsCriticalEdges (edges : Set (Sym2 V)) : Prop :=
  (G.deleteEdges edges).chromaticNumber < G.chromaticNumber

variable (G) in
/-- An edge is critical if deleting it reduces the chromatic number. -/
def IsCriticalEdge (e : Sym2 V) : Prop := G.IsCriticalEdges ({e} : Set (Sym2 V))

/--
A set of vertices is critical if deleting them reduces the chromatic number.
-/
def Subgraph.IsCriticalVerts (verts : Set V) (G' : G.Subgraph) : Prop :=
  (G'.deleteVerts verts).coe.chromaticNumber < G'.coe.chromaticNumber

/--
A vertex is critical if deleting it reduces the chromatic number.
-/
def Subgraph.IsCriticalVertex (v : V) (G' : G.Subgraph) : Prop := G'.IsCriticalVerts {v}

variable (G)

/--
A graph `G` is `k`-critical (or vertex-critical) if its chromatic number is `k`,
and deleting any single vertex reduces the chromatic number.
-/
def IsCritical (k : ℕ) : Prop := G.chromaticNumber = k ∧ ∀ v, (⊤ : G.Subgraph).IsCriticalVertex v

end SimpleGraph

namespace Erdos1032

open Filter

def IsKCritical {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.IsCritical k ∧ ∀ e ∈ G.edgeSet, G.IsCriticalEdge e

lemma chromaticNumber_le_three {V : Type*} {G : SimpleGraph V} (h : G.Colorable 3) :
    G.chromaticNumber < 4 :=
  lt_of_le_of_lt (h.chromaticNumber_le) (by norm_num)

lemma isKCritical_four {V : Type*} (G : SimpleGraph V) (h1 : ¬ G.Colorable 3)
    (h2 : ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).Colorable 3) (h3 : ∀ a, ∃ b, G.Adj a b) :
    IsKCritical G 4 := by
  classical
  have hc4 : G.Colorable 4 := by
    rcases isEmpty_or_nonempty V with hV | ⟨⟨a⟩⟩
    · exact ⟨SimpleGraph.Coloring.mk (fun x => isEmptyElim x) (fun {x} => isEmptyElim x)⟩
    obtain ⟨b, hab⟩ := h3 a
    obtain ⟨c⟩ := h2 s(a, b) hab
    refine ⟨SimpleGraph.Coloring.mk (fun x => if x = a then Fin.last 3 else (c x).castSucc)
      fun {x y} hxy => ?_⟩
    by_cases hx : x = a
    · subst hx
      have hy : y ≠ x := fun h => hxy.ne h.symm
      simp only [hy, ↓reduceIte]
      exact fun h => (Fin.castSucc_lt_last _).ne h.symm
    by_cases hy : y = a
    · subst hy; simp only [hx, ↓reduceIte]
      exact (Fin.castSucc_lt_last _).ne
    simp only [hx, hy, ↓reduceIte, ne_eq, Fin.castSucc_inj]
    apply c.valid
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hxy, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    tauto
  have hχ : G.chromaticNumber = 4 := by
    apply le_antisymm hc4.chromaticNumber_le
    have : ¬ G.chromaticNumber ≤ 3 := fun h =>
      h1 (SimpleGraph.chromaticNumber_le_iff_colorable.mp h)
    have h3' : (3 : ℕ∞) < G.chromaticNumber := lt_of_not_ge this
    exact Order.add_one_le_of_lt h3'
  refine ⟨⟨by exact_mod_cast hχ, fun x => ?_⟩, fun e he => ?_⟩
  · show _ < _
    rw [SimpleGraph.chromaticNumber_congr SimpleGraph.Subgraph.topIso, hχ]
    obtain ⟨b, hxb⟩ := h3 x
    obtain ⟨c⟩ := h2 s(x, b) hxb
    refine chromaticNumber_le_three ⟨SimpleGraph.Coloring.mk (fun y => c y.1)
      fun {y z} hyz => ?_⟩
    simp only [SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj,
      SimpleGraph.Subgraph.verts_top, Set.mem_univ, Set.mem_singleton_iff, true_and,
      SimpleGraph.Subgraph.top_adj] at hyz
    apply c.valid
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hyz.2.2, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    tauto
  · show _ < _
    rw [hχ]
    exact chromaticNumber_le_three (h2 e he)

open scoped Classical in
/--
Simonovits [Si72] and Toft [To72] independently constructed $4$-chromatic critical graphs with
minimum degree $\gg n^{1/3}$.

We state this as in [Ma15, Problem 5.1]: there are $4$-critical graphs on $n$ vertices with minimum
degree at least $c n^{1/3}$ for infinitely many $n$, for a fixed constant $c > 0$.

Proof: Simonovits' graph `W̃` with three blocks and all parameters `v` (odd, `v ≥ 3`) is not
3-colourable, every vertex has at least `v - 1` critical edges, and it has at most `24 v³`
vertices; an edge-minimal non-3-colourable subgraph keeps all critical edges and is 4-critical.
-/
theorem erdos_1032.variants.simonovits_toft :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n),
        IsKCritical G 4 ∧ c * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (G.minDegree : ℝ) := by
  refine ⟨1 / 6, by norm_num, ?_⟩
  rw [Filter.frequently_atTop]
  intro N
  set v := 2 * N + 3 with hvdef
  have hv3 : 3 ≤ v := by omega
  have hodd : v % 2 = 1 := by omega
  obtain ⟨H, hHW, hH, hHcrit⟩ := ST.exists_min_sub (ST.W v) (ST.W_not_colorable hv3 hodd)
  have hin : ∀ a b, (ST.W v).Adj a b → ST.Crit a b → H.Adj a b := by
    intro a b hab hc
    by_contra hn
    apply hH
    refine (ST.colorable_of_crit hc).mono_left fun {x y} hxy => ?_
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hHW hxy, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hn hxy
    · exact hn hxy.symm
  let e := Fintype.equivFin (ST.Vtx v)
  let G : SimpleGraph (Fin (Fintype.card (ST.Vtx v))) := H.comap e.symm
  have hdeg : ∀ x, v - 1 ≤ G.degree x := by
    intro x
    obtain ⟨S, hS, hSa⟩ := ST.crit_nbrs hv3 hodd (e.symm x)
    refine hS.trans ?_
    rw [← Finset.card_map e.toEmbedding, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card fun y hy => ?_
    simp only [Equiv.toEmbedding_apply, Finset.mem_map] at hy
    obtain ⟨b, hb, rfl⟩ := hy
    rw [SimpleGraph.mem_neighborFinset]
    show H.Adj (e.symm x) (e.symm (e b))
    rw [Equiv.symm_apply_apply]
    exact hin _ _ (hSa b hb).1 (hSa b hb).2
  refine ⟨Fintype.card (ST.Vtx v), le_trans (by omega) ST.card_ge, G, ?_, ?_⟩
  · apply isKCritical_four
    · rintro ⟨c⟩
      exact hH ⟨SimpleGraph.Coloring.mk (fun a => c (e a)) fun {a b} hab =>
        c.valid (show H.Adj (e.symm (e a)) (e.symm (e b)) by simpa using hab)⟩
    · intro f hf
      induction f using Sym2.ind with
      | h x y =>
        have hxy : H.Adj (e.symm x) (e.symm y) := hf
        obtain ⟨c⟩ := hHcrit s(e.symm x, e.symm y) hxy
        refine ⟨SimpleGraph.Coloring.mk (fun z => c (e.symm z)) fun {z w} hzw => ?_⟩
        rw [SimpleGraph.deleteEdges_adj] at hzw
        apply c.valid
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hzw.1, ?_⟩
        simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hzw ⊢
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hzw.2 (Or.inl ⟨e.symm.injective h1, e.symm.injective h2⟩)
        · exact hzw.2 (Or.inr ⟨e.symm.injective h1, e.symm.injective h2⟩)
    · intro x
      obtain ⟨S, hS, hSa⟩ := ST.crit_nbrs hv3 hodd (e.symm x)
      obtain ⟨b, hb⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
      refine ⟨e b, ?_⟩
      show H.Adj (e.symm x) (e.symm (e b))
      rw [Equiv.symm_apply_apply]
      exact hin _ _ (hSa b hb).1 (hSa b hb).2
  · have hne : Nonempty (Fin (Fintype.card (ST.Vtx v))) :=
      ⟨⟨0, lt_of_lt_of_le (by omega) ST.card_ge⟩⟩
    have hmin : v - 1 ≤ G.minDegree := SimpleGraph.le_minDegree_of_forall_le_degree _ _ hdeg
    have hcard : (Fintype.card (ST.Vtx v) : ℝ) ≤ (3 * v : ℝ) ^ 3 := by
      have := ST.card_le (v := v) (by omega)
      have : (Fintype.card (ST.Vtx v) : ℝ) ≤ 24 * (v : ℝ) ^ 3 := by exact_mod_cast this
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) v) 3]
    have hroot : (Fintype.card (ST.Vtx v) : ℝ) ^ ((1 : ℝ) / 3) ≤ 3 * v := by
      calc (Fintype.card (ST.Vtx v) : ℝ) ^ ((1 : ℝ) / 3)
          ≤ ((3 * v : ℝ) ^ 3) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) hcard (by norm_num)
        _ = 3 * v := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
    have hmin' : ((v : ℝ) - 1) ≤ (G.minDegree : ℝ) := by
      have : ((v - 1 : ℕ) : ℝ) ≤ (G.minDegree : ℝ) := by exact_mod_cast hmin
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    have hv3' : (3 : ℝ) ≤ v := by exact_mod_cast hv3
    calc 1 / 6 * (Fintype.card (ST.Vtx v) : ℝ) ^ ((1 : ℝ) / 3) ≤ 1 / 6 * (3 * v) := by
          gcongr
      _ ≤ (v : ℝ) - 1 := by linarith
      _ ≤ _ := hmin'

end Erdos1032
