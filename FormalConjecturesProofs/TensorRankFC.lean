module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Holor

@[expose] public section

set_option autoImplicit false

namespace Arxiv.«0805.3777»

noncomputable scoped instance instTopologicalSpaceHolor {ds : List ℕ} :
    TopologicalSpace (Holor ℂ ds) :=
  inferInstanceAs <| TopologicalSpace (HolorIndex ds → ℂ)

def IsGenericRank (ds : List ℕ) (r : ℕ) : Prop :=
  ∃ U : Set (Holor ℂ ds), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank = r

def IsMaxRank (ds : List ℕ) (r : ℕ) : Prop :=
  IsGreatest (Set.range fun T : Holor ℂ ds => T.cprank) r

private lemma cprank_spec {ds : List ℕ} (x : Holor ℂ ds) : Holor.CPRankMax x.cprank x :=
  @Nat.find_spec (fun n => Holor.CPRankMax n x) (Classical.decPred _)
    ⟨ds.prod, Holor.cprankMax_upper_bound x⟩

private lemma cprank_le_of_cprankMax {ds : List ℕ} {x : Holor ℂ ds} {n : ℕ}
    (h : Holor.CPRankMax n x) : x.cprank ≤ n :=
  letI := Classical.decPred fun n : ℕ => Holor.CPRankMax n x
  Nat.find_min' ⟨ds.prod, show (fun n => Holor.CPRankMax n x) ds.prod from
    Holor.cprankMax_upper_bound x⟩ h

private lemma cprank_add_le {ds : List ℕ} (x y : Holor ℂ ds) :
    (x + y).cprank ≤ x.cprank + y.cprank :=
  cprank_le_of_cprankMax (Holor.cprankMax_add (cprank_spec x) (cprank_spec y))

theorem isMaxRank_le_two_mul_isGenericRank {ds : List ℕ} {r R : ℕ} (hr : IsGenericRank ds r)
    (hR : IsMaxRank ds R) : R ≤ 2 * r := by
  rcases hr with ⟨U, hU_open, hU_dense, hU_rank⟩
  rcases hR.1 with ⟨T, hT⟩
  let f : Holor ℂ ds → Holor ℂ ds := fun S => T - S
  have hf_cont : Continuous f := by
    change Continuous fun S : HolorIndex ds → ℂ => fun i => T i - S i
    exact continuous_pi fun i => continuous_const.sub (continuous_apply i)
  have hV_open : IsOpen (f ⁻¹' U) := hU_open.preimage hf_cont
  have hU_nonempty : U.Nonempty := hU_dense.nonempty
  rcases hU_nonempty with ⟨S₀, hS₀⟩
  have hV_nonempty : (f ⁻¹' U).Nonempty := ⟨T - S₀, by simpa [f] using hS₀⟩
  rcases hU_dense.inter_open_nonempty (f ⁻¹' U) hV_open hV_nonempty with ⟨S, hS_V, hS_U⟩
  have hS_rank : S.cprank = r := hU_rank S hS_U
  have hTS_rank : (T - S).cprank = r := hU_rank (T - S) hS_V
  calc
    R = T.cprank := hT.symm
    _ = ((T - S) + S).cprank := by rw [sub_add_cancel]
    _ ≤ (T - S).cprank + S.cprank := cprank_add_le (T - S) S
    _ = r + r := by rw [hTS_rank, hS_rank]
    _ = 2 * r := (two_mul r).symm

end Arxiv.«0805.3777»

