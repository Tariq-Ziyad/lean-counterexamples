import Mathlib

private lemma fib_45_eq : Nat.fib 45 = 1134903170 := by
  decide

private lemma fib_81_eq : Nat.fib 81 = 37889062373143906 := by
  decide

theorem oeis_a134492_f45_counterexample :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      a^2 + b^2 = c^2 ∧
      a + b + c = Nat.fib 45 ∧
      ¬ (6 ∣ 45) := by
  refine ⟨320443248, 344191945, 470267977, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · rw [fib_45_eq]
  · norm_num

theorem oeis_a134492_f81_primitive_counterexample :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      Nat.gcd a (Nat.gcd b c) = 1 ∧
      a^2 + b^2 = c^2 ∧
      a + b + c = Nat.fib 81 ∧
      ¬ (6 ∣ 81) := by
  refine ⟨9436211397630465, 12661695021600608, 15791155953912833, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · rw [fib_81_eq]
  · norm_num

#print axioms oeis_a134492_f45_counterexample
#print axioms oeis_a134492_f81_primitive_counterexample
