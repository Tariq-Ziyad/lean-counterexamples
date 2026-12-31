# Lean 4 Counterexamples & Formal Proofs

Formally verified counterexamples and infinite family proofs for OEIS conjectures, checked in Lean 4 + Mathlib with zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## OEIS A134492 — Fibonacci Numbers $F_{6n+3}$ as Pythagorean Perimeters

Disproof of Felix Huber's Nov 2023 conjecture that no Fibonacci number of the form $F_{6n+3}$ is a Pythagorean perimeter:

- **Minimal counterexample:** $F_{45} = 1134903170 = 320443248 + 344191945 + 470267977$ (scaling $(2928, 3145, 4297)$ by $109441$).
- **Infinite family:** For every $t \ge 0$, $n = 15t + 7$ gives $6n + 3 = 45(2t + 1)$, so $F_{45} \mid F_{6n+3}$, yielding infinitely many Pythagorean perimeters.
- **Minimal primitive counterexample:** $F_{81} = 37889062373143906 = 9436211397630465 + 12661695021600608 + 15791155953912833$.

### Files
- `oeis_a134492_counterexample.lean` — Verified witnesses for $F_{45}$ and $F_{81}$.
- `oeis_a134492_infinite_family.lean` — Formal proof of `oeis_a134492_infinitely_many_counterexamples` (`Set.Infinite`).
- `A134492_Fibonacci_Pythagorean_Perimeters.pdf` — Short note summarizing the proofs and verification.

### Axioms
```text
'oeis_a134492_infinite_family_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'oeis_a134492_infinitely_many_counterexamples' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Author
**Tariq Ziyad** (2026)

### OEIS A306571 — Sums of Pronic and Even-Degree Figurate Numbers
- **Disproof**: $a(41215718) = 0$ (exhaustive sieve up to $5 \times 10^9$ finds exactly three counterexamples: `41215718`, `218934104`, `333928358`).
- **Formal verification**: [`A306571.lean`](A306571.lean) (toolchain `leanprover/lean4:v4.37.1`, pure kernel `decide`, zero `sorry`, zero `native_decide`, standard axioms only).
- **Write-up**: [`OEIS_A306571_Counterexamples.pdf`](OEIS_A306571_Counterexamples.pdf)
