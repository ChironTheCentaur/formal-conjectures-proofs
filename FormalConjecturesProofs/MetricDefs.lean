module

public import Mathlib.Data.Finset.Sym
public import Mathlib.Topology.MetricSpace.Defs

@[expose] public section

open scoped Finset

/-- The number of pairs of points of a finite set `s` in a metric space that are distance 1 apart. -/
noncomputable def unitDistNum {X : Type*} [MetricSpace X] (s : Finset X) : ℕ :=
  #{p ∈ s.sym2 | dist p.out.1 p.out.2 = 1}
