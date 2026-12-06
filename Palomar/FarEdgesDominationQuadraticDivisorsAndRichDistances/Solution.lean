module

public import FormalConjecturesProofs.Erdos934FarEdgesFC
public import FormalConjecturesProofs.IndependentDominationFC
public import FormalConjecturesProofs.Erdos975DivisorQuadraticFC
public import FormalConjecturesProofs.Erdos756RichDistancesFC

/-!
Re-exports `Arxiv.«2107.00295».independentDominationEven` and `independentDominationOdd`
under the canonical ASCII namespace `Arxiv2107_00295` for Palomar comparator identifier
compatibility.
-/

@[expose] public section

namespace Arxiv2107_00295

section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem independentDominationEven (hIso : 0 < G.minDegree) (hEven : Even G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 2)^2 * i ≤ (D^2 + 4) * n :=
  Arxiv.«2107.00295».independentDominationEven G hIso hEven

theorem independentDominationOdd (hIso : 0 < G.minDegree) (hOdd : Odd G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 1) * (D + 3) * i ≤ (D^2 + 3) * n :=
  Arxiv.«2107.00295».independentDominationOdd G hIso hOdd

end

end Arxiv2107_00295
