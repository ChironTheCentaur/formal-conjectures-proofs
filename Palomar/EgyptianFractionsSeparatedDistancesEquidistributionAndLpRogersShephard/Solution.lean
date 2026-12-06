module

public import FormalConjecturesProofs.Erdos304EgyptianFractionsFC
public import FormalConjecturesProofs.Erdos670SeparatedDistancesFC
public import FormalConjecturesProofs.EquidistributionThreeHalvesPowFC
public import FormalConjecturesProofs.LpRogersShephardFC

/-!
Re-exports `Arxiv.«2607.03582».volume_lpSum_le` and
`Arxiv.«2607.03582».volume_lpSum_eq_of_isParallelogramAtOrigin` under the canonical ASCII
namespace `Arxiv2607_03582` for Palomar comparator identifier compatibility.
-/

@[expose] public section

namespace Arxiv2607_03582

open MeasureTheory Real Arxiv.«2607.03582»

theorem volume_lpSum_le (K : Set (EuclideanSpace ℝ (Fin 2))) (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) (hsym : HasCentreOfSymmetry K) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K)
    (p q : ℝ) (hp : 1 < p) (hq : 1 / p + 1 / q = 1) :
    volume (lpSum p K (-K)) ≤ ENNReal.ofReal (rsConstant q) * volume K :=
  Arxiv.«2607.03582».volume_lpSum_le K hK hKc hKi hsym h0 p q hp hq

theorem volume_lpSum_eq_of_isParallelogramAtOrigin (K : Set (EuclideanSpace ℝ (Fin 2)))
    (hpar : IsParallelogramAtOrigin K) (p q : ℝ) (hp : 1 < p) (hq : 1 / p + 1 / q = 1) :
    volume (lpSum p K (-K)) = ENNReal.ofReal (rsConstant q) * volume K :=
  Arxiv.«2607.03582».volume_lpSum_eq_of_isParallelogramAtOrigin K hpar p q hp hq

end Arxiv2607_03582
