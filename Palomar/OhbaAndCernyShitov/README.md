# Ohba's Conjecture (Noel–Reed–Wu) and Shitov's Černý Bound

This Palomar bundle provides complete, **unconditional** (zero custom hypotheses), sorry-free Lean 4.35.0 / Mathlib proofs of two theorems matching `google-deepmind/formal-conjectures` @ `5df6107b116f` verbatim:

1. **`OhbaConjecture.ohba_conjecture`** (Noel–Reed–Wu 2015, `FormalConjecturesProofs.OhbaConjectureFC`): every finite graph $G$ with $|V| \le 2\chi(G) + 1$ is $\chi(G)$-choosable.
2. **`CernyConjecture.shitov_upper_bound`** (Shitov 2019, `FormalConjecturesProofs.CernyShitovFC`): every synchronizing $n$-state DFA has a synchronizing word of length $\le \left(\frac{7}{48} + \frac{2 \cdot 15625}{1597536}\right) n^3 + o(n^3)$ (witnessed explicitly by $f(n) = 3n^2$, uniform over all alphabets).
