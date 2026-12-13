# Finite $p$-Group Outer Automorphisms, Right-Angled Artin–Tits Groups, and Rota's Basis (Rank $\le 3$)

This Palomar bundle formalizes 5 unconditional classical theorems from
`google-deepmind/formal-conjectures` @ `81d5b5b` under Lean 4.35.0 / Mathlib using only standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `native_decide`.

## Compared Theorems

1. **`NonInnerAutomorphism.gaschutz_non_inner_p_power_automorphism`** (Gaschütz 1966): Every
   non-abelian finite $p$-group admits a non-inner automorphism of $p$-power order.
2. **`NonInnerAutomorphism.gaschutz_hasNonInnerAut_of_card_gt_prime`** (Gaschütz Corollary 1966):
   Every finite $p$-group of cardinality $> p$ admits a non-inner automorphism.
3. **`NonInnerAutomorphism.abdollahi_class_two_non_inner_order_p`** (Abdollahi 2007): Every
   non-abelian finite $p$-group of nilpotency class $2$ admits a non-inner automorphism of order $p$.
4. **`ArtinTitsGroup.right_angled_torsion_free`** (Charney 2007): Every finite-rank right-angled
   Artin–Tits group is torsion-free (`Monoid.IsTorsionFree`).
5. **`RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three`** (Chan 1995): Rota's
   basis conjecture holds for every matroid of rank $n \le 3$.
