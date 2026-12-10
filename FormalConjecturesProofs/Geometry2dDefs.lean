module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.LinearAlgebra.Orientation

@[expose] public section

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry

open Module in
noncomputable instance Module.orientedEuclideanSpaceFinTwo : Module.Oriented ℝ ℝ² (Fin 2) :=
  ⟨Basis.orientation <| PiLp.basisFun 2 _ _⟩

instance fact_finrank_euclideanSpace_fin_two : Fact (Module.finrank ℝ ℝ² = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

namespace EuclideanGeometry
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Module.Oriented ℝ V (Fin 2)] [Fact (Module.finrank ℝ V = 2)]

noncomputable def triangle_area (a b c : P) : ℝ :=
  Module.Oriented.positiveOrientation.areaForm (a -ᵥ c) (b -ᵥ c) / 2
end EuclideanGeometry

namespace Erdos856

/-- The exponent $c_k = \frac{k-2}{e\,((k-2)!)^{1/(k-2)}}$ of [TaZh25b, Theorem 1.2]. -/
noncomputable def tangZhangExponent (k : ℕ) : ℝ :=
  ((k : ℝ) - 2) / (Real.exp 1 * ((Nat.factorial (k - 2) : ℕ) : ℝ) ^ (1 / ((k : ℝ) - 2)))

end Erdos856
