import Mathlib

/-!
# Infinite family of counterexamples to Felix Huber's conjecture on OEIS A134492

Felix Huber (Nov 2023) conjectured on OEIS A134492 that every Fibonacci number that is the
perimeter of a Pythagorean triangle has index divisible by 6 (i.e., no `F_{6n+3}` is a
Pythagorean perimeter).

Using the witness `F_{45} = 1134903170 = 320443248 + 344191945 + 470267977` and Fibonacci
divisibility `F_{45} ∣ F_{45 * (2t + 1)}`, every odd multiple `45 * (2t + 1) = 6 * (15t + 7) + 3`
yields a scaled Pythagorean triple with perimeter `F_{6(15t+7)+3}`, giving infinitely many
counterexamples.
-/

private lemma fib_45_eq : Nat.fib 45 = 1134903170 := by
  decide

/-- For every `t : ℕ`, `F_{6(15t+7)+3} = F_{45(2t+1)}` is the perimeter of a Pythagorean triangle. -/
theorem oeis_a134492_infinite_family_explicit (t : ℕ) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      a ^ 2 + b ^ 2 = c ^ 2 ∧
      a + b + c = Nat.fib (6 * (15 * t + 7) + 3) := by
  have hdvd : Nat.fib 45 ∣ Nat.fib (45 * (2 * t + 1)) :=
    Nat.fib_dvd 45 (45 * (2 * t + 1)) (dvd_mul_right 45 (2 * t + 1))
  obtain ⟨q, hq⟩ := hdvd
  have hfib_pos : 0 < Nat.fib (45 * (2 * t + 1)) := Nat.fib_pos.mpr (by omega)
  have hq_pos : 0 < q := by
    rw [hq, fib_45_eq] at hfib_pos
    omega
  refine ⟨q * 320443248, q * 344191945, q * 470267977, ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · positivity
  · positivity
  · calc
      (q * 320443248) ^ 2 + (q * 344191945) ^ 2
          = q ^ 2 * (320443248 ^ 2 + 344191945 ^ 2) := by ring
      _ = q ^ 2 * 470267977 ^ 2 := by norm_num
      _ = (q * 470267977) ^ 2 := by ring
  · calc
      q * 320443248 + q * 344191945 + q * 470267977
          = 1134903170 * q := by ring
      _ = Nat.fib 45 * q := by rw [fib_45_eq]
      _ = Nat.fib (45 * (2 * t + 1)) := hq.symm
      _ = Nat.fib (6 * (15 * t + 7) + 3) := by congr 1; ring

/-- Infinitely many indices `n` have `F_{6n+3}` equal to the perimeter of a Pythagorean triangle. -/
theorem oeis_a134492_infinitely_many_counterexamples :
    Set.Infinite {n : ℕ | ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      a ^ 2 + b ^ 2 = c ^ 2 ∧
      a + b + c = Nat.fib (6 * n + 3)} := by
  refine Set.infinite_of_injective_forall_mem (f := fun t => 15 * t + 7) ?_ ?_
  · intro t₁ t₂ h
    dsimp at h
    omega
  · intro t
    exact oeis_a134492_infinite_family_explicit t

#print axioms oeis_a134492_infinite_family_explicit
#print axioms oeis_a134492_infinitely_many_counterexamples
