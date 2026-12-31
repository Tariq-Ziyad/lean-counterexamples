# Lean 4 Counterexamples & Formal Proofs

Formally verified counterexamples and infinite family proofs for OEIS conjectures, checked in Lean 4 + Mathlib with zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## OEIS A306571 — Sums of Pronic and Even-Degree Figurate Numbers
- **Disproof**: $a(41215718) = 0$ (exhaustive sieve up to $5 \times 10^9$ finds exactly three counterexamples: `41215718`, `218934104`, `333928358`).
- **Formal verification**: [`A306571.lean`](A306571.lean) (toolchain `leanprover/lean4:v4.37.1`, pure kernel `decide`, zero `sorry`, zero `native_decide`, standard axioms only).
- **Write-up**: [`OEIS_A306571_Counterexamples.pdf`](OEIS_A306571_Counterexamples.pdf)

## Author
**Tariq Ziyad** (2026)
