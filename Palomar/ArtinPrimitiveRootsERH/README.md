# Hooley's Theorem on Artin's Primitive Root Conjecture under ERH

This Palomar bundle formalizes all four ERH-conditional density theorems for Artin's conjecture on
primitive roots from `google-deepmind/formal-conjectures`
(`FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean` at commit
`18f6ef9d92b92f79bfa97afddfd781152d51db89`).

## Common Definitions and ERH Hypothesis

- **Primitive-root prime set `S a`:** For an integer $a \in \mathbb{Z}$,
  $$S(a) = \{p \in \mathbb{N} : p \text{ prime and } \operatorname{ord}_p(a) = p - 1\}.$$
- **Density relative to the primes:** `(S a).HasDensity α {p | p.Prime}` asserts that the
  asymptotic natural density of $S(a)$ *inside the set of all primes* equals $\alpha$:
  $$\lim_{b \to \infty} \frac{\#\{p < b : p \in S(a)\}}{\#\{p < b : p \text{ prime}\}} = \alpha.$$
- **Common ERH hypothesis (`HooleyHypothesis a`):** For every squarefree natural number $k$, the
  Extended Riemann Hypothesis (`ERH.ExtendedRiemannHypothesis`) holds for the Kummer splitting field
  $$K_k = \operatorname{SplittingField}(X^k - a / \mathbb{Q}) = \mathbb{Q}(\zeta_k, a^{1/k}).$$
  Specifically, for every function $Z : \mathbb{C} \to \mathbb{C}$ holomorphic on
  $\mathbb{C} \setminus \{1\}$ that agrees with `NumberField.dedekindZeta K_k` on
  $\operatorname{Re}(s) > 1$, every zero $s$ in $0 < \operatorname{Re}(s) < 1$ satisfies
  $\operatorname{Re}(s) = 1/2$. The formalization also proves unconditionally that such an analytic
  continuation exists for every `[NumberField K]`, so `HooleyHypothesis a` is non-vacuous.
- **Constants and correction factors:**
  - **Artin's constant:**
    $$A = \texttt{ArtinConstant} = \prod_{p \text{ prime}} \left(1 - \frac{1}{p(p - 1)}\right).$$
  - **Odd-power correction factor:** For $m \in \mathbb{N}$,
    $$\texttt{powCorrectionFactor}\ m = \prod_{p \mid m} \frac{p(p - 2)}{p^2 - p - 1}.$$
  - **Quadratic entanglement factor:** For $b, m \in \mathbb{N}$ with squarefree part
    $b_0 = \texttt{b.squarefreePart} = \prod_p p^{v_p(b) \bmod 2}$,
    $$\texttt{entanglementFactor}\ b\ m = 1 - \left(\prod_{p \mid \gcd(b_0, m)} \frac{1}{2 - p}\right)
      \left(\prod_{\substack{p \mid b_0 \\ p \nmid m}} \frac{1}{1 + p - p^2}\right).$$

## Plain-Language Account of the Four Compared Theorems

1. **`ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.parts.i` (Positive Relative Prime Density)**
   - **Domain and exclusions:** Any integer $a \in \mathbb{Z}$ that is **not a perfect square**
     (`¬IsSquare a`) and **not equal to $-1$** (`a ≠ -1`), assuming `HooleyHypothesis a`.
     *(When $a$ is a perfect square or $a = -1$, $S(a) \subseteq \{2, 3\}$ is finite and has
     relative prime density $0$.)*
   - **Statement:** There exists a real number $x > 0$ such that $S(a)$ has relative prime density
     $x$.

2. **`ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.parts.ii` (Artin's Constant for Non-Powers with $a_0 \not\equiv 1 \pmod 4$)**
   - **Domain and exclusions:** Integers $a, a_0, b \in \mathbb{Z}$ with $a = a_0 b^2$ such that
     **$a$ is not a perfect power** (`∀ n : ℤ, ∀ m : ℕ, m ≠ 1 → a ≠ n ^ m`, excluding $0$, $\pm 1$,
     squares, and all higher powers), **$a_0$ is squarefree**, and **$a_0 \not\equiv 1 \pmod 4$**,
     assuming `HooleyHypothesis a`.
   - **Statement and correction factors:** $S(a)$ has relative prime density equal to **Artin's
     constant $A$** alone (neither `powCorrectionFactor` nor `entanglementFactor` appears).

3. **`ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one` (Odd Powers with $b_0 \not\equiv 1 \pmod 4$)**
   - **Domain and exclusions:** Natural numbers $a, m, b \in \mathbb{N}$ with $a = b^m$ such that
     the base **$b$ is free of proper powers** (`∀ u v : ℕ, 1 < u → b ≠ v ^ u`), **$m > 1$**,
     **$m$ is odd**, and the squarefree part $b_0 = \texttt{b.squarefreePart}$ satisfies
     **$b_0 \not\equiv 1 \pmod 4$**, assuming `HooleyHypothesis (a : ℤ)`.
     *(Requiring $b$ to be free of proper powers guarantees that $m$ is maximal and uniquely fixes
     the primes $p \mid m$ entering the correction factor—e.g. $3^{15}$ must be written with
     $b = 3, m = 15$ rather than $b = 243, m = 3$.)*
   - **Statement and correction factors:** $S(a)$ has relative prime density
     $$A \cdot \texttt{powCorrectionFactor}\ m,$$
     applying only the odd-power correction factor over primes $p \mid m$ (no entanglement factor,
     since $b_0 \not\equiv 1 \pmod 4$ avoids $\mathbb{Q}(\sqrt{b_0}) \subseteq \mathbb{Q}(\zeta_{b_0})$).

4. **`ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one` (Odd Powers with $b_0 \equiv 1 \pmod 4$)**
   - **Domain and exclusions:** Natural numbers $a, m, b \in \mathbb{N}$ with $a = b^m$ such that
     the base **$b$ is free of proper powers** (`∀ u v : ℕ, 1 < u → b ≠ v ^ u`, making $m$
     maximal), **$m > 1$**, **$m$ is odd**, and $b_0 = \texttt{b.squarefreePart}$ satisfies
     **$b_0 \equiv 1 \pmod 4$**, assuming `HooleyHypothesis (a : ℤ)`.
   - **Statement and correction factors:** $S(a)$ has relative prime density
     $$A \cdot \texttt{powCorrectionFactor}\ m \cdot \texttt{entanglementFactor}\ b\ m,$$
     multiplying Artin's constant $A$ by **both** the odd-power correction factor over $p \mid m$
     and the quadratic entanglement factor arising from the field inclusion
     $\mathbb{Q}(\sqrt{b_0}) \subseteq \mathbb{Q}(\zeta_{b_0})$ when $b_0 \equiv 1 \pmod 4$.
