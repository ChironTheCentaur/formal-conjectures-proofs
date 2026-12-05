module

public import Mathlib

/-!
# Snake-in-the-box and coil-in-the-box upper bounds

We prove `SnakeInBox.snake_upper_bound` (`LongestSnakeInTheBox n ≤ 2 ^ (n - 1)` for `n ≥ 1`) and
the small-dimension range `2 ≤ n ≤ 10583` of `SnakeInBox.coil_upper_bound` (Zémor's bound). The
statements and the definitions they use are copied verbatim from
`google-deepmind/formal-conjectures` @ `5df6107b116f` (`FormalConjectures/Wikipedia/SnakeInTheBox.lean`);
the `category`/`AMS` attributes are dropped since this repository does not define them.

## Route (our own; [DK67] and [Ze97] were not consulted)

We use the linear algebra of Huang's proof of the sensitivity conjecture, copied (namespace
renamed, nothing else changed) from Mathlib's `Archive/Sensitivity.lean` (Apache 2.0, authors
Reid Barton, Johan Commelin, Jesse Michael Han, Chris Hughes, Robert Y. Lewis, Patrick Massot).
There `f (m + 1)` is a signed adjacency operator of `Q (m + 1)` whose `√(m + 1)`-eigenspace
`range (g m)` has dimension `2 ^ m`.

* If `H ⊆ Q (m + 1)` has `|H| ≥ 2 ^ m + 2`, the eigenspace meets the span of the basis vectors of
  `H` in dimension `≥ 2`, so some nonzero eigenvector `y` supported on `H` vanishes at any one
  prescribed vertex.
* If `H` is the vertex set of an induced path `u₀, …, u_L`, the eigen-equation at `uᵢ` reads
  `√(m+1) yᵢ = ±yᵢ₋₁ ± yᵢ₊₁`: a three-term recurrence. Taking `y` to vanish at `u₀` forces
  `y = 0`. Hence an induced path has at most `2 ^ m + 1` vertices: `snake_upper_bound`.
* Dropping one vertex of an induced cycle leaves an induced path, so a coil has length at most
  `2 ^ (n - 1) + 2`. That is below Zémor's right-hand side exactly while `√n / (6√6) < 7`,
  i.e. for `n ≤ 10583`. For `n ≥ 10584` the right-hand side is below `1 + 2 ^ (n - 1)` and the
  statement is Zémor's theorem itself; we record that range as the named `Prop`
  `ZemorCoilBoundLarge` and prove `coil_upper_bound` from it.

*References:*
- [DK67] L. Danzer and V. Klee, *Lengths of snakes in boxes*, J. Combin. Theory 2 (1967), 258–265.
- [Ze97] G. Zémor, *An upper bound on the size of the snake-in-the-box*, Combinatorica 17 (1997),
  287–298.
- H. Huang, *Induced subgraphs of hypercubes and a proof of the Sensitivity Conjecture*,
  Ann. of Math. 190 (2019), 949–955.
-/

@[expose] public section

universe u

namespace SnakeInBox

open SimpleGraph symmDiff

/--
A graph on the power set of `Fin n`, where two sets are adjacent if they differ by a single element.
-/
def Hypercube (n : ℕ) : SimpleGraph (Finset (Fin n)) := fromRel fun a b => (a ∆ b).card = 1

/--
A subgraph `G'` is a 'snake' of length `k` in graph `G` if it is an induced path of length `k`.
-/
def IsSnakeInGraphOfLength {V : Type u} [DecidableEq V] (G : SimpleGraph V) (G' : Subgraph G)
    (k : ℕ) : Prop :=
  G'.IsInduced ∧ ∃ u v : V, ∃ (P : G.Walk u v), P.IsPath ∧ G' = P.toSubgraph ∧ P.length = k

/--
The length of the longest induced path (or 'snake') in a graph `G`.
-/
noncomputable def LongestSnakeInGraph {V : Type u} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ (S : Subgraph G), IsSnakeInGraphOfLength G S k}

/--
The length of the longest snake for the `Hypercube n` graph.
-/
noncomputable def LongestSnakeInTheBox (n : ℕ) : ℕ := LongestSnakeInGraph <| Hypercube n

/--
A subgraph `G'` is a 'coil' of length `k` in graph `G` if it is an induced cycle of length `k`.
-/
def IsCoilInGraphOfLength {V : Type u} [DecidableEq V] (G : SimpleGraph V) (G' : Subgraph G)
    (k : ℕ) : Prop :=
  G'.IsInduced ∧ ∃ u : V, ∃ (P : G.Walk u u), P.IsCycle ∧ G' = P.toSubgraph ∧ P.length = k

/--
The length of the longest induced cycle (or 'coil') in a graph `G`.
-/
noncomputable def LongestCoilInGraph {V : Type u} [DecidableEq V] (G : SimpleGraph V) : ℕ :=
  sSup {k | ∃ (S : Subgraph G), IsCoilInGraphOfLength G S k}

/--
The length of the longest coil for the `Hypercube n` graph.
-/
noncomputable def LongestCoilInTheBox (n : ℕ) : ℕ := LongestCoilInGraph <| Hypercube n


/-! ### Huang's operator (copied from Mathlib `Archive/Sensitivity.lean`) -/

namespace HuangSensitivity

noncomputable section

local notation "√" => Real.sqrt

open Bool Finset Fintype Function LinearMap Module Module.DualBases

/-- The hypercube in dimension `n`. -/
abbrev Q (n : ℕ) :=
  Fin n → Bool

/-- The projection from `Q n.succ` to `Q n` forgetting the first value
(i.e. the image of zero). -/
def π {n : ℕ} : Q n.succ → Q n := fun p => p ∘ Fin.succ

namespace Q

@[ext]
theorem ext {n} {f g : Q n} (h : ∀ x, f x = g x) : f = g := funext h

/-! `n` will always denote a natural number. -/

variable (n : ℕ)

/-- `Q 0` has a unique element. -/
instance : Unique (Q 0) :=
  ⟨⟨fun _ => true⟩, by intro; ext x; fin_cases x⟩

/-- `Q n` has 2^n elements. -/
theorem card : card (Q n) = 2 ^ n := by simp

/-! Until the end of this namespace, `n` will be an implicit argument (still
a natural number). -/

variable {n}

theorem succ_n_eq (p q : Q n.succ) : p = q ↔ p 0 = q 0 ∧ π p = π q := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h₀, h⟩
    ext x
    by_cases hx : x = 0
    · rwa [hx]
    · rw [← Fin.succ_pred x hx]
      convert! congr($h (Fin.pred x hx))

/-- The adjacency relation defining the graph structure on `Q n`:
`p.adjacent q` if there is an edge from `p` to `q` in `Q n`. -/
def adjacent {n : ℕ} (p : Q n) : Set (Q n) := { q | ∃! i, p i ≠ q i }

/-- In `Q 0`, no two vertices are adjacent. -/
theorem not_adjacent_zero (p q : Q 0) : q ∉ p.adjacent := by rintro ⟨v, _⟩; apply finZeroElim v

/-- If `p` and `q` in `Q n.succ` have different values at zero then they are adjacent
iff their projections to `Q n` are equal. -/
theorem adj_iff_proj_eq {p q : Q n.succ} (h₀ : p 0 ≠ q 0) : q ∈ p.adjacent ↔ π p = π q := by
  constructor
  · rintro ⟨i, _, h_uni⟩
    ext x; by_contra hx
    apply Fin.succ_ne_zero x
    rw [h_uni _ hx, h_uni _ h₀]
  · intro heq
    use 0, h₀
    intro y hy
    contrapose! hy
    rw [← Fin.succ_pred _ hy]
    apply congr_fun heq

/-- If `p` and `q` in `Q n.succ` have the same value at zero then they are adjacent
iff their projections to `Q n` are adjacent. -/
theorem adj_iff_proj_adj {p q : Q n.succ} (h₀ : p 0 = q 0) :
    q ∈ p.adjacent ↔ π q ∈ (π p).adjacent := by
  constructor
  · rintro ⟨i, h_eq, h_uni⟩
    have h_i : i ≠ 0 := fun h_i => absurd h₀ (by rwa [h_i] at h_eq)
    use i.pred h_i,
      show p (Fin.succ (Fin.pred i _)) ≠ q (Fin.succ (Fin.pred i _)) by rwa [Fin.succ_pred]
    intro y hy
    simp [Eq.symm (h_uni _ hy)]
  · rintro ⟨i, h_eq, h_uni⟩
    use i.succ, h_eq
    intro y hy
    rw [← Fin.pred_inj (ha := (?ha : y ≠ 0)) (hb := (?hb : i.succ ≠ 0)),
      Fin.pred_succ]
    case ha =>
      contrapose hy
      rw [hy, h₀]
    case hb =>
      apply Fin.succ_ne_zero
    apply h_uni
    simp [π, hy]

@[symm]
theorem adjacent.symm {p q : Q n} : q ∈ p.adjacent ↔ p ∈ q.adjacent := by
  simp only [adjacent, ne_comm, Set.mem_ofPred_eq]

end Q

/-! ### The vector space -/


/-- The free vector space on vertices of a hypercube, defined inductively. -/
def V : ℕ → Type
  | 0 => ℝ
  | n + 1 => V n × V n

@[simp]
theorem V_zero : V 0 = ℝ := rfl

@[simp]
theorem V_succ {n : ℕ} : V (n + 1) = (V n × V n) := rfl

namespace V

@[ext]
theorem ext {n : ℕ} {p q : V n.succ} (h₁ : p.1 = q.1) (h₂ : p.2 = q.2) : p = q := Prod.ext h₁ h₂

variable (n : ℕ)

/-! `V n` is a real vector space whose equality relation is computable. -/


instance : DecidableEq (V n) := by induction n <;> · dsimp only [V]; infer_instance

instance : AddCommGroup (V n) := by induction n <;> · dsimp only [V]; infer_instance

set_option backward.isDefEq.respectTransparency false in
instance : Module ℝ (V n) := by induction n <;> · dsimp only [V]; infer_instance

end V

/-- The basis of `V` indexed by the hypercube, defined inductively. -/
noncomputable def e : ∀ {n}, Q n → V n
  | 0 => fun _ => (1 : ℝ)
  | Nat.succ _ => fun x => cond (x 0) (e (π x), 0) (0, e (π x))

@[simp]
theorem e_zero_apply (x : Q 0) : e x = (1 : ℝ) :=
  rfl

/-- The dual basis to `e`, defined inductively. -/
noncomputable def ε : ∀ {n : ℕ}, Q n → V n →ₗ[ℝ] ℝ
  | 0, _ => LinearMap.id
  | Nat.succ _, p =>
    cond (p 0) ((ε <| π p).comp <| LinearMap.fst _ _ _) ((ε <| π p).comp <| LinearMap.snd _ _ _)

variable {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem duality (p q : Q n) : ε p (e q) = if p = q then 1 else 0 := by
  induction n with
  | zero => simp [Subsingleton.elim (α := Q 0) p q, ε, e]
  | succ n IH =>
    dsimp [ε, e]
    cases hp : p 0 <;> cases hq : q 0
    all_goals
      simp only [Bool.cond_true, Bool.cond_false, LinearMap.fst_apply, LinearMap.snd_apply,
        LinearMap.comp_apply, IH]
      congr 1; simp [Q.succ_n_eq, hp, hq]

/-- Any vector in `V n` annihilated by all `ε p`'s is zero. -/
theorem epsilon_total {v : V n} (h : ∀ p : Q n, (ε p) v = 0) : v = 0 := by
  induction n with
  | zero => dsimp [ε] at h; exact h fun _ => true
  | succ n ih =>
    obtain ⟨v₁, v₂⟩ := v
    ext <;> change _ = (0 : V n) <;> simp only <;> apply ih <;> intro p <;>
      [let q : Q n.succ := fun i => if h : i = 0 then true else p (i.pred h);
      let q : Q n.succ := fun i => if h : i = 0 then false else p (i.pred h)]
    all_goals
      specialize h q
      first
      | rw [ε, show q 0 = true from rfl, Bool.cond_true] at h
      | rw [ε, show q 0 = false from rfl, Bool.cond_false] at h
      rwa [show p = π q by ext; simp [q, Fin.succ_ne_zero, π]]

open Module

/-- `e` and `ε` are dual families of vectors. It implies that `e` is indeed a basis
and `ε` computes coefficients of decompositions of vectors on that basis. -/
theorem dualBases_e_ε (n : ℕ) : DualBases (@e n) (@ε n) where
  eval_same := by simp [duality]
  eval_of_ne _ _ h := by simp [duality, h]
  total h := sub_eq_zero.mp <| epsilon_total fun i ↦ by
    simpa only [map_sub, sub_eq_zero] using h i

/-! We will now derive the dimension of `V`, first as a cardinal in `dim_V` and,
since this cardinal is finite, as a natural number in `finrank_V` -/


theorem dim_V : Module.rank ℝ (V n) = 2 ^ n := by
  have : Module.rank ℝ (V n) = (2 ^ n : ℕ) := by
    rw [rank_eq_card_basis (dualBases_e_ε _).basis, Q.card]
  assumption_mod_cast

instance : FiniteDimensional ℝ (V n) :=
  (dualBases_e_ε _).basis.finiteDimensional_of_finite

theorem finrank_V : finrank ℝ (V n) = 2 ^ n := by
  have := @dim_V n
  rw [← finrank_eq_rank] at this; assumption_mod_cast

/-! ### The linear map -/


/-- The linear operator $f_n$ corresponding to Huang's matrix $A_n$,
defined inductively as a ℝ-linear map from `V n` to `V n`. -/
noncomputable def f : ∀ n, V n →ₗ[ℝ] V n
  | 0 => 0
  | n + 1 =>
    LinearMap.prod (LinearMap.coprod (f n) LinearMap.id) (LinearMap.coprod LinearMap.id (-f n))

/-! The preceding definition uses linear map constructions to automatically
get that `f` is linear, but its values are somewhat buried as a side-effect.
The next two lemmas unbury them. -/


@[simp]
theorem f_zero : f 0 = 0 :=
  rfl

theorem f_succ_apply (v : V n.succ) : f n.succ v = (f n v.1 + v.2, v.1 - f n v.2) := by
  cases v
  rw [f]
  simp only [sub_eq_add_neg]
  exact rfl

/-! In the next statement, the explicit conversion `(n : ℝ)` of `n` to a real number
is necessary since otherwise `n • v` refers to the multiplication defined
using only the addition of `V`. -/


set_option backward.isDefEq.respectTransparency false in
theorem f_squared (v : V n) : (f n) (f n v) = (n : ℝ) • v := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_smul, f_zero, LinearMap.zero_apply]
  | succ n IH =>
    cases v; rw [f_succ_apply, f_succ_apply]; simp [IH, add_smul (n : ℝ) 1, add_assoc]; abel

/-! We now compute the matrix of `f` in the `e` basis (`p` is the line index,
`q` the column index). -/

set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
theorem f_matrix (p q : Q n) : |ε q (f n (e p))| = if p ∈ q.adjacent then 1 else 0 := by
  induction n with
  | zero =>
    dsimp [f]
    simp [Q.not_adjacent_zero]
    rfl
  | succ n IH =>
    have ite_nonneg : ite (π q = π p) (1 : ℝ) 0 ≥ 0 := by split_ifs <;> norm_num
    dsimp only [e, ε, f, V]; rw [LinearMap.prod_apply]; dsimp; cases hp : p 0 <;> cases hq : q 0
    all_goals
      repeat rw [Bool.cond_true]
      repeat rw [Bool.cond_false]
      simp [hp, hq, IH, duality, abs_of_nonneg ite_nonneg, Q.adj_iff_proj_eq,
        Q.adj_iff_proj_adj]

/-- The linear operator $g_m$ corresponding to Knuth's matrix $B_m$. -/
noncomputable def g (m : ℕ) : V m →ₗ[ℝ] V m.succ :=
  LinearMap.prod (f m + √(m + 1) • LinearMap.id) LinearMap.id

/-! In the following lemmas, `m` will denote a natural number. -/


variable {m : ℕ}

/-! Again we unpack what are the values of `g`. -/


set_option backward.isDefEq.respectTransparency false in
theorem g_apply : ∀ v, g m v = (f m v + √(m + 1) • v, v) := by
  delta g; intro v; simp

set_option backward.isDefEq.respectTransparency false in
theorem g_injective : Injective (g m) := by
  rw [g]
  intro x₁ x₂ h
  simp only [V, LinearMap.prod_apply, LinearMap.id_apply, Prod.mk_inj, Function.prod_apply] at h
  exact h.right

set_option backward.isDefEq.respectTransparency false in
theorem f_image_g (w : V m.succ) (hv : ∃ v, g m v = w) : f m.succ w = √(m + 1) • w := by
  rcases hv with ⟨v, rfl⟩
  have : √(m + 1) * √(m + 1) = m + 1 := Real.mul_self_sqrt (mod_cast zero_le)
  rw [f_succ_apply, g_apply]
  simp [this, f_squared, smul_add, add_smul, smul_smul]
  abel


end

end HuangSensitivity

/-! ### The three-term recurrence along an induced path -/

namespace HuangSensitivity

open Bool Finset Fintype Function LinearMap Module Module.DualBases

variable {m : ℕ}

/-- The `√(m+1)`-eigenspace `range (g m)` meets the span of `H` in dimension at least
`|H| - 2 ^ m`. -/
theorem card_le_finrank_inf_add (H : Finset (Q (m + 1))) :
    H.card ≤ finrank ℝ ↥(Submodule.span ℝ (e '' (H : Set (Q (m + 1)))) ⊓ range (g m)) + 2 ^ m := by
  set W := Submodule.span ℝ (e '' (H : Set (Q (m + 1))))
  set img := range (g m)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W img
  have h2 : finrank ℝ ↥(W ⊔ img) ≤ 2 ^ (m + 1) := by
    rw [← finrank_V (n := m + 1)]; exact Submodule.finrank_le _
  have h3 : finrank ℝ ↥img = 2 ^ m := by
    rw [LinearMap.finrank_range_of_inj g_injective, finrank_V]
  have h4 : finrank ℝ ↥W = H.card := by
    have li : LinearIndependent ℝ (fun p : (H : Set (Q (m + 1))) => e p.1) := by
      have := (dualBases_e_ε (m + 1)).basis.linearIndependent.comp _
        (Subtype.val_injective (p := fun x => x ∈ (H : Set (Q (m + 1)))))
      rw [(dualBases_e_ε _).coe_basis] at this
      exact this
    have := finrank_span_eq_card li
    rw [← Set.image_eq_range] at this
    rw [this]; simp
  rw [pow_succ] at h2
  rw [h3, h4] at h1
  omega

/-- An eigenvector for `f`, written in the dual basis. -/
theorem eps_f_eq_sum (y : V (m + 1)) (q : Q (m + 1)) :
    ε q (f (m + 1) y) = ∑ p, ε p y * ε q (f (m + 1) (e p)) := by
  have hy : y = ∑ p, ε p y • e p := by
    apply sub_eq_zero.mp
    apply epsilon_total
    intro r
    rw [map_sub, map_sum]
    simp only [map_smul, duality, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, sub_self]
  conv_lhs => rw [hy]
  rw [map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]

theorem eps_f_e_of_not_adj {p q : Q (m + 1)} (h : p ∉ q.adjacent) :
    ε q (f (m + 1) (e p)) = 0 := by
  classical
  have := f_matrix p q
  simp only [h, ite_false] at this
  exact abs_eq_zero.mp this

theorem abs_eps_f_e_of_adj {p q : Q (m + 1)} (h : p ∈ q.adjacent) :
    |ε q (f (m + 1) (e p))| = 1 := by
  classical
  have := f_matrix p q
  simpa only [h, ite_true] using this

/-- **Induced paths in `Q (m + 1)` have at most `2 ^ m + 1` vertices.** Here `u 0, …, u L` are
distinct vertices and `u j` is adjacent to `u i` exactly when `|i - j| = 1`. -/
theorem induced_path_length_le (u : ℕ → Q (m + 1)) (L : ℕ)
    (hinj : ∀ i ≤ L, ∀ j ≤ L, u i = u j → i = j)
    (hadj : ∀ i ≤ L, ∀ j ≤ L, (u j ∈ (u i).adjacent ↔ (i + 1 = j ∨ j + 1 = i))) :
    L ≤ 2 ^ m := by
  classical
  by_contra hL
  have hL : 2 ^ m < L := Nat.lt_of_not_le hL
  set H : Finset (Q (m + 1)) := (Finset.range (L + 1)).image u with hHdef
  have hcard : H.card = L + 1 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      exact hinj i (by omega) j (by omega) hij
  set S := Submodule.span ℝ (e '' (H : Set (Q (m + 1)))) ⊓ range (g m) with hS
  have hdim : 2 ≤ finrank ℝ ↥S := by
    have := card_le_finrank_inf_add (m := m) H
    rw [hcard] at this
    change L + 1 ≤ finrank ℝ ↥S + 2 ^ m at this
    omega
  -- a nonzero vector of `S` vanishing at `u 0`
  set φ : ↥S →ₗ[ℝ] ℝ := (ε (u 0)).domRestrict S
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hr : finrank ℝ ↥(LinearMap.range φ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range φ)
    simpa using this
  have hk : 0 < finrank ℝ ↥(LinearMap.ker φ) := by omega
  obtain ⟨z, hz0⟩ : ∃ z : LinearMap.ker φ, z ≠ 0 := Module.finrank_pos_iff_exists_ne_zero.mp hk
  set y : V (m + 1) := ((z : S) : V (m + 1))
  have hyS : y ∈ S := (z : S).2
  have hy0 : ε (u 0) y = 0 := by
    exact LinearMap.mem_ker.mp z.2
  have hyne : y ≠ 0 := by
    intro h; apply hz0
    have h' : (z : S) = 0 := Subtype.ext h
    exact Subtype.ext h'
  have hspan : y ∈ Submodule.span ℝ (e '' (H : Set (Q (m + 1)))) := hyS.1
  have hrange : y ∈ range (g m) := hyS.2
  have hsupp : ∀ p, ε p y ≠ 0 → p ∈ H := by
    intro p hp
    exact (dualBases_e_ε _).mem_of_mem_span hspan p hp
  have heig : f (m + 1) y = √(m + 1) • y := f_image_g y (LinearMap.mem_range.mp hrange)
  -- the recurrence
  have key : ∀ i ≤ L, ∀ j ≤ i, ε (u j) y = 0 := by
    intro i
    induction i with
    | zero => intro _ j hj; rw [Nat.le_zero.mp hj]; exact hy0
    | succ i ih =>
      intro hi j hj
      rcases Nat.lt_or_ge j (i + 1) with hj' | hj'
      · exact ih (by omega) j (by omega)
      have hj : j = i + 1 := by omega
      subst hj
      have hiL : i ≤ L := by omega
      have hEq := eps_f_eq_sum y (u i)
      rw [heig, map_smul, ih hiL i le_rfl, smul_zero] at hEq
      rw [Finset.sum_eq_single (u (i + 1))] at hEq
      · have habs := abs_eps_f_e_of_adj (m := m) ((hadj i hiL (i + 1) hi).mpr (Or.inl rfl))
        have hne : ε (u i) (f (m + 1) (e (u (i + 1)))) ≠ 0 := by
          intro h0; rw [h0] at habs; simp at habs
        exact (mul_eq_zero.mp hEq.symm).resolve_right hne
      · intro p _ hp
        by_cases hpy : ε p y = 0
        · exact mul_eq_zero.mpr (Or.inl hpy)
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hsupp p hpy)
        rw [Finset.mem_range] at ht
        rcases Nat.lt_or_ge t (i + 1) with htl | htl
        · exact mul_eq_zero.mpr (Or.inl (ih hiL t (by omega)))
        · have htne : t ≠ i + 1 := fun h => hp (by rw [h])
          have hna : u t ∉ (u i).adjacent := by
            rw [hadj i hiL t (by omega)]; omega
          exact mul_eq_zero.mpr (Or.inr (eps_f_e_of_not_adj hna))
      · intro h; exact absurd (Finset.mem_univ _) h
  apply hyne
  apply epsilon_total
  intro p
  by_contra hp
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hsupp p hp)
  rw [Finset.mem_range] at ht
  exact hp (key L le_rfl t (by omega))

end HuangSensitivity

/-! ### From the upstream definitions to the core lemma -/

open HuangSensitivity in
/-- The coordinate map `Finset (Fin n) → Q n`. -/
def toQ {n : ℕ} (s : Finset (Fin n)) : Q n := fun i => decide (i ∈ s)

theorem toQ_injective {n : ℕ} : Function.Injective (toQ (n := n)) := by
  intro a b h
  ext i
  have := congrFun h i
  simpa [toQ] using this

theorem hypercube_adj_iff {n : ℕ} (a b : Finset (Fin n)) :
    (Hypercube n).Adj a b ↔ toQ b ∈ (toQ a).adjacent := by
  have hcard : (a ∆ b).card = 1 ↔ ∃! i, toQ a i ≠ toQ b i := by
    have hmem : ∀ i, i ∈ a ∆ b ↔ toQ a i ≠ toQ b i := by
      intro i
      simp only [Finset.mem_symmDiff, toQ, ne_eq, decide_eq_decide]
      tauto
    rw [Finset.card_eq_one]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, (hmem x).mp (by simp [hx]), fun y hy => ?_⟩
      have := (hmem y).mpr hy
      rw [hx] at this
      simpa using this
    · rintro ⟨x, hx, huniq⟩
      refine ⟨x, ?_⟩
      ext y
      rw [hmem y, Finset.mem_singleton]
      exact ⟨huniq y, fun h => h ▸ hx⟩
  simp only [Hypercube, SimpleGraph.fromRel_adj, HuangSensitivity.Q.adjacent, Set.mem_ofPred_eq]
  rw [← hcard, symmDiff_comm b a, or_self]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    simp at h

/-- The vertices of an induced path `P` with indices `≤ P.length`, mapped to `Q`. Two of them are
adjacent exactly when their indices differ by one. -/
theorem induced_path_adj {V : Type*} {G : SimpleGraph V} {a b : V} (P : G.Walk a b)
    (hP : P.IsPath) (hind : P.toSubgraph.IsInduced) {i j : ℕ} (hi : i ≤ P.length)
    (hj : j ≤ P.length) : G.Adj (P.getVert i) (P.getVert j) ↔ (i + 1 = j ∨ j + 1 = i) := by
  constructor
  · intro h
    have h' := hind (by simp [P.getVert_mem_support]) (by simp [P.getVert_mem_support]) h
    obtain ⟨t, ht, htl⟩ := (P.toSubgraph_adj_iff).mp h'
    have inj := hP.getVert_injOn
    rw [Sym2.eq_iff] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 := inj (by simp; omega) (by simpa using hi) h1
      have e2 := inj (by simp; omega) (by simpa using hj) h2
      omega
    · have e1 := inj (by simp; omega) (by simpa using hj) h1
      have e2 := inj (by simp; omega) (by simpa using hi) h2
      omega
  · rintro (h | h)
    · subst h; exact P.adj_getVert_succ (by omega)
    · subst h; exact (P.adj_getVert_succ (by omega)).symm

/-- **An induced path in the `n`-cube, `n ≥ 1`, has length at most `2 ^ (n - 1)`.** -/
theorem snake_length_le {m : ℕ} {a b : Finset (Fin (m + 1))} (P : (Hypercube (m + 1)).Walk a b)
    (hP : P.IsPath) (hind : P.toSubgraph.IsInduced) : P.length ≤ 2 ^ m := by
  apply HuangSensitivity.induced_path_length_le (fun i => toQ (P.getVert i)) P.length
  · intro i hi j hj h
    exact hP.getVert_injOn (by simpa using hi) (by simpa using hj) (toQ_injective h)
  · intro i hi j hj
    rw [← hypercube_adj_iff]
    exact induced_path_adj P hP hind hi hj

/-- **A coil in the `n`-cube, `n ≥ 1`, has length at most `2 ^ (n - 1) + 2`**: dropping its last
vertex leaves an induced path. -/
theorem coil_length_le {m : ℕ} {a : Finset (Fin (m + 1))} (P : (Hypercube (m + 1)).Walk a a)
    (hP : P.IsCycle) (hind : P.toSubgraph.IsInduced) : P.length ≤ 2 ^ m + 2 := by
  have h3 := hP.three_le_length
  have inj := hP.getVert_injOn'
  suffices P.length - 2 ≤ 2 ^ m by omega
  apply HuangSensitivity.induced_path_length_le (fun i => toQ (P.getVert i)) (P.length - 2)
  · intro i hi j hj h
    exact inj (by simp; omega) (by simp; omega) (toQ_injective h)
  · intro i hi j hj
    rw [← hypercube_adj_iff]
    constructor
    · intro h
      have h' := hind (by simp [P.getVert_mem_support]) (by simp [P.getVert_mem_support]) h
      obtain ⟨t, ht, htl⟩ := (P.toSubgraph_adj_iff).mp h'
      rw [Sym2.eq_iff] at ht
      by_cases htk : t + 1 = P.length
      · -- the closing edge `s(v_{k-1}, v_0)` does not join two of the kept vertices
        rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩
        · have := inj (by simp; omega) (by simp; omega) h1; omega
        · have := inj (by simp; omega) (by simp; omega) h1; omega
      · rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have e1 := inj (by simp; omega) (by simp; omega) h1
          have e2 := inj (by simp; omega) (by simp; omega) h2
          omega
        · have e1 := inj (by simp; omega) (by simp; omega) h1
          have e2 := inj (by simp; omega) (by simp; omega) h2
          omega
    · rintro (h | h)
      · subst h; exact P.adj_getVert_succ (by omega)
      · subst h; exact (P.adj_getVert_succ (by omega)).symm

theorem longestSnake_le (m : ℕ) : LongestSnakeInTheBox (m + 1) ≤ 2 ^ m := by
  apply csSup_le'
  rintro k ⟨S, hind, a, b, P, hP, rfl, rfl⟩
  exact snake_length_le P hP hind

theorem longestCoil_le (m : ℕ) : LongestCoilInTheBox (m + 1) ≤ 2 ^ m + 2 := by
  apply csSup_le'
  rintro k ⟨S, hind, a, P, hP, rfl, rfl⟩
  exact coil_length_le P hP hind

/--
For $n \geq 1$, an upper bound on the length of the longest snake in a box is $2^{n-1}$
(see [DK67, Theorem B]).
-/
theorem snake_upper_bound (n : ℕ) (hn : 1 ≤ n) : LongestSnakeInTheBox n ≤ 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using longestSnake_le m

/-! ### Zémor's coil bound: the range `2 ≤ n ≤ 10583` -/

/-- The right-hand side of `coil_upper_bound`, copied from the upstream statement. -/
noncomputable def zemorRHS (n : ℕ) : ℝ :=
  (1 : ℝ) + 2 ^ (n - 1) * (6 * n) / (6 * n + (1 / (6 * √6) * √n) - 7)

private theorem zemor_c_sq (n : ℕ) : (1 / (6 * √6) * √(n : ℝ)) ^ 2 = n / 216 := by
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

/-- For `2 ≤ n ≤ 10583`, `2 ^ (n - 1) + 2` is at most Zémor's right-hand side. -/
theorem two_pow_add_two_le_zemorRHS (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 10583) :
    ((2 ^ (n - 1) + 2 : ℕ) : ℝ) ≤ zemorRHS n := by
  unfold zemorRHS
  set c : ℝ := 1 / (6 * √6) * √(n : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc2 : c ^ 2 = n / 216 := zemor_c_sq n
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnR' : (n : ℝ) ≤ 10583 := by exact_mod_cast hn'
  set a : ℝ := (2 : ℝ) ^ (n - 1) with ha
  have hcast : ((2 ^ (n - 1) + 2 : ℕ) : ℝ) = a + 2 := by simp [ha]
  rw [hcast]
  have hc7 : c < 7 := by nlinarith
  have hD : 0 < 6 * (n : ℝ) + c - 7 := by linarith
  -- it suffices that `a (7 - c) ≥ 6n - 7 + c`
  suffices h : 6 * (n : ℝ) - 7 + c ≤ a * (7 - c) by
    rw [mul_div_assoc]
    have : a * (6 * n / (6 * n + c - 7)) = a + a * (7 - c) / (6 * n + c - 7) := by
      field_simp; ring
    rw [this]
    have : 1 ≤ a * (7 - c) / (6 * n + c - 7) := by
      rw [le_div_iff₀ hD]; linarith
    linarith
  by_cases hsmall : n ≤ 216
  · have hc1 : c ≤ 1 := by
      have : (n : ℝ) ≤ 216 := by exact_mod_cast hsmall
      nlinarith
    have hpow : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
    have haN : ((n : ℝ) - 1) ≤ a := by
      have : ((n - 1 : ℕ) : ℝ) ≤ ((2 ^ (n - 1) : ℕ) : ℝ) := by exact_mod_cast hpow.le
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this
      simpa [ha] using this
    have ha0 : 0 ≤ a := by positivity
    nlinarith [mul_nonneg ha0 (by linarith : (0 : ℝ) ≤ 1 - c)]
  · have hsmall : 216 < n := by omega
    -- `2 ^ (n - 1) ≥ 3024 (6n + 7)`
    have hbig : 3024 * (6 * n + 7) ≤ 2 ^ (n - 1) := by
      have h1 : 2 ^ (n - 1) = 2 ^ 20 * 2 ^ (n - 21) := by
        rw [← pow_add]; congr 1; omega
      have h2 : n - 21 < 2 ^ (n - 21) := Nat.lt_two_pow_self
      rw [h1]; omega
    have hbigR : 3024 * (6 * (n : ℝ) + 7) ≤ a := by
      have : ((3024 * (6 * n + 7) : ℕ) : ℝ) ≤ ((2 ^ (n - 1) : ℕ) : ℝ) := by exact_mod_cast hbig
      push_cast at this
      simpa [ha] using this
    have h7c : 1 / 3024 ≤ 7 - c := by nlinarith
    have ha0 : 0 ≤ a := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h7c ha0]

/-- **Zémor's coil bound for `2 ≤ n ≤ 10583`** (unconditional). -/
theorem coil_upper_bound_of_le (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 10583) : LongestCoilInTheBox n
    ≤ (1 : ℝ) + 2 ^ (n - 1) * (6 * n) / (6 * n + (1 / (6 * √6) * √n) - 7) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : LongestCoilInTheBox (m + 1) ≤ 2 ^ (m + 1 - 1) + 2 := by
    simpa using longestCoil_le m
  have h2 := two_pow_add_two_le_zemorRHS (m + 1) hn hn'
  unfold zemorRHS at h2
  exact le_trans (by exact_mod_cast h1) h2

/-- For `n ≥ 10584` Zémor's right-hand side is at most `1 + 2 ^ (n - 1)`, so the bound
`2 ^ (n - 1) + 2` proved here cannot reach it: this range needs Zémor's argument itself. -/
theorem zemorRHS_le_of_ge (n : ℕ) (hn : 10584 ≤ n) : zemorRHS n ≤ 1 + 2 ^ (n - 1) := by
  unfold zemorRHS
  set c : ℝ := 1 / (6 * √6) * √(n : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc2 : c ^ 2 = n / 216 := zemor_c_sq n
  have hnR : (10584 : ℝ) ≤ n := by exact_mod_cast hn
  have hc7 : 7 ≤ c := by nlinarith
  have hD : 0 < 6 * (n : ℝ) + c - 7 := by linarith
  have ha0 : (0 : ℝ) ≤ 2 ^ (n - 1) := by positivity
  have : (2 : ℝ) ^ (n - 1) * (6 * n) / (6 * n + c - 7) ≤ 2 ^ (n - 1) := by
    rw [div_le_iff₀ hD]; nlinarith
  linarith

/-- **Named open input.** Zémor's coil bound in the range `n ≥ 10584`, where the right-hand side
drops below `1 + 2 ^ (n - 1)` ([Ze97]; not proved here). -/
def ZemorCoilBoundLarge : Prop :=
  ∀ n : ℕ, 10584 ≤ n → (LongestCoilInTheBox n : ℝ)
    ≤ (1 : ℝ) + 2 ^ (n - 1) * (6 * n) / (6 * n + (1 / (6 * √6) * √n) - 7)

/-- `coil_upper_bound`, with exactly the upstream conclusion, from the large-`n` range of Zémor's
theorem; the range `2 ≤ n ≤ 10583` is proved above. -/
theorem coil_upper_bound_of_zemorLarge (hZ : ZemorCoilBoundLarge) (n : ℕ) (hn : 2 ≤ n) :
    LongestCoilInTheBox n
    ≤ (1 : ℝ) + 2 ^ (n - 1) * (6 * n) / (6 * n + (1 / (6 * √6) * √n) - 7) := by
  by_cases h : n ≤ 10583
  · exact coil_upper_bound_of_le n hn h
  · exact hZ n (by omega)

end SnakeInBox
