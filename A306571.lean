import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace A306571

def N : ℕ := 41215718

def f4 (x : ℕ) : ℕ := (x + 3) * (x + 2) * (x + 1) * x / 24
def f6 (y : ℕ) : ℕ := (y + 5) * (y + 4) * (y + 3) * (y + 2) * (y + 1) * y / 720
def f8 (z : ℕ) : ℕ := (z + 7) * (z + 6) * (z + 5) * (z + 4) * (z + 3) * (z + 2) * (z + 1) * z / 40320

lemma choose4_eq (x : ℕ) : Nat.choose (x + 3) 4 = f4 x := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (x + 3) 4
  have h4 : Nat.factorial 4 = 24 := by decide
  have hd : Nat.descFactorial (x + 3) 4 = (x + 3) * (x + 2) * (x + 1) * x := by
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
  rw [h4, hd] at h
  unfold f4
  rw [h, Nat.mul_div_cancel_left _ (by decide)]

lemma choose6_eq (y : ℕ) : Nat.choose (y + 5) 6 = f6 y := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (y + 5) 6
  have h6 : Nat.factorial 6 = 720 := by decide
  have hd : Nat.descFactorial (y + 5) 6 = (y + 5) * (y + 4) * (y + 3) * (y + 2) * (y + 1) * y := by
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
  rw [h6, hd] at h
  unfold f6
  rw [h, Nat.mul_div_cancel_left _ (by decide)]

lemma choose8_eq (z : ℕ) : Nat.choose (z + 7) 8 = f8 z := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (z + 7) 8
  have h8 : Nat.factorial 8 = 40320 := by decide
  have hd : Nat.descFactorial (z + 7) 8 =
      (z + 7) * (z + 6) * (z + 5) * (z + 4) * (z + 3) * (z + 2) * (z + 1) * z := by
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
  rw [h8, hd] at h
  unfold f8
  rw [h, Nat.mul_div_cancel_left _ (by decide)]

def pronicMod18 (r : ℕ) : Bool := r == 0 || r == 2 || r == 6 || r == 12
def pronicMod5  (r : ℕ) : Bool := r == 0 || r == 1 || r == 2
def pronicMod7  (r : ℕ) : Bool := r == 0 || r == 2 || r == 5 || r == 6
def pronicMod11 (r : ℕ) : Bool := r == 0 || r == 1 || r == 2 || r == 6 || r == 8 || r == 9

lemma pronicMod18_of_eq {w m : ℕ} (h : w * (w + 1) = m) : pronicMod18 (m % 18) = true := by
  subst h
  have hmod : (w * (w + 1)) % 18 = ((w % 18) * (w % 18 + 1)) % 18 := by
    simp [Nat.mul_mod, Nat.add_mod]
  rw [hmod]
  have hw : w % 18 < 18 := Nat.mod_lt _ (by decide)
  revert hw; generalize w % 18 = r; intro hw; interval_cases r <;> decide

lemma pronicMod5_of_eq {w m : ℕ} (h : w * (w + 1) = m) : pronicMod5 (m % 5) = true := by
  subst h
  have hmod : (w * (w + 1)) % 5 = ((w % 5) * (w % 5 + 1)) % 5 := by
    simp [Nat.mul_mod, Nat.add_mod]
  rw [hmod]
  have hw : w % 5 < 5 := Nat.mod_lt _ (by decide)
  revert hw; generalize w % 5 = r; intro hw; interval_cases r <;> decide

lemma pronicMod7_of_eq {w m : ℕ} (h : w * (w + 1) = m) : pronicMod7 (m % 7) = true := by
  subst h
  have hmod : (w * (w + 1)) % 7 = ((w % 7) * (w % 7 + 1)) % 7 := by
    simp [Nat.mul_mod, Nat.add_mod]
  rw [hmod]
  have hw : w % 7 < 7 := Nat.mod_lt _ (by decide)
  revert hw; generalize w % 7 = r; intro hw; interval_cases r <;> decide

lemma pronicMod11_of_eq {w m : ℕ} (h : w * (w + 1) = m) : pronicMod11 (m % 11) = true := by
  subst h
  have hmod : (w * (w + 1)) % 11 = ((w % 11) * (w % 11 + 1)) % 11 := by
    simp [Nat.mul_mod, Nat.add_mod]
  rw [hmod]
  have hw : w % 11 < 11 := Nat.mod_lt _ (by decide)
  revert hw; generalize w % 11 = r; intro hw; interval_cases r <;> decide

lemma not_pronic_of_between {w m : ℕ} (h1 : w * (w + 1) < m) (h2 : m < (w + 1) * (w + 2)) :
    ∀ u : ℕ, u * (u + 1) ≠ m := by
  intro u hu
  rcases le_or_gt u w with hle | hgt
  · have : u * (u + 1) ≤ w * (w + 1) := Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)
    omega
  · have hge : w + 1 ≤ u := hgt
    have : (w + 1) * (w + 2) ≤ u * (u + 1) := Nat.mul_le_mul hge (Nat.add_le_add_right hge 1)
    omega

def isqrtStep (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => ((w + 1) + m / (w + 1)) / 2

def isqrtApprox (m : ℕ) : ℕ :=
  let w := 4096
  let w := isqrtStep m w; let w := isqrtStep m w; let w := isqrtStep m w
  let w := isqrtStep m w; let w := isqrtStep m w; let w := isqrtStep m w
  let w := isqrtStep m w; let w := isqrtStep m w; let w := isqrtStep m w
  let w := isqrtStep m w; let w := isqrtStep m w; let w := isqrtStep m w
  let w := isqrtStep m w; isqrtStep m w

def checkNotPronic (m : ℕ) : Bool :=
  if !pronicMod18 (m % 18) then true
  else if !pronicMod5 (m % 5) then true
  else if !pronicMod7 (m % 7) then true
  else if !pronicMod11 (m % 11) then true
  else
    let w := isqrtApprox m
    (decide (w * (w + 1) < m) && decide (m < (w + 1) * (w + 2))) ||
    (decide (0 < w) && decide ((w - 1) * w < m) && decide (m < w * (w + 1)))

lemma checkNotPronic_sound {m : ℕ} (h : checkNotPronic m = true) :
    ∀ w : ℕ, w * (w + 1) ≠ m := by
  unfold checkNotPronic at h
  split_ifs at h with h18 h5 h7 h11
  · intro w hw; simp [pronicMod18_of_eq hw] at h18
  · intro w hw; simp [pronicMod5_of_eq hw] at h5
  · intro w hw; simp [pronicMod7_of_eq hw] at h7
  · intro w hw; simp [pronicMod11_of_eq hw] at h11
  · dsimp only at h
    set w := isqrtApprox m
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | ⟨⟨hpos, h1⟩, h2⟩
    · exact not_pronic_of_between h1 h2
    · have hsub : w - 1 + 1 = w := Nat.sub_add_cancel hpos
      have hsub2 : w - 1 + 2 = w + 1 := by omega
      exact not_pronic_of_between (w := w - 1) (by rwa [hsub]) (by rwa [hsub, hsub2])

def checkX (rem : ℕ) : ℕ → Bool
  | 0 => true
  | x + 1 =>
    let xv := f4 x
    if xv ≤ rem then
      checkNotPronic (rem - xv) && checkX rem x
    else
      checkX rem x

lemma checkX_sound {rem bound : ℕ} (h : checkX rem bound = true) :
    ∀ x < bound, f4 x ≤ rem → ∀ w : ℕ, w * (w + 1) ≠ rem - f4 x := by
  induction bound with
  | zero => intro x hx; omega
  | succ k ih =>
    unfold checkX at h; dsimp only at h
    split_ifs at h with hle
    · simp only [Bool.and_eq_true] at h
      intro x hx hfx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
      · exact ih h.2 x hlt hfx
      · exact checkNotPronic_sound h.1
    · intro x hx hfx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
      · exact ih h x hlt hfx
      · exact absurd hfx hle

def checkY (rem1 : ℕ) : ℕ → Bool
  | 0 => true
  | y + 1 =>
    let yv := f6 y
    if yv ≤ rem1 then
      checkX (rem1 - yv) 176 && checkY rem1 y
    else
      checkY rem1 y

lemma checkY_sound {rem1 bound : ℕ} (h : checkY rem1 bound = true) :
    ∀ y < bound, f6 y ≤ rem1 → ∀ x < 176, f4 x ≤ rem1 - f6 y →
      ∀ w : ℕ, w * (w + 1) ≠ rem1 - f6 y - f4 x := by
  induction bound with
  | zero => intro y hy; omega
  | succ k ih =>
    unfold checkY at h; dsimp only at h
    split_ifs at h with hle
    · simp only [Bool.and_eq_true] at h
      intro y hy hfy
      rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | rfl
      · exact ih h.2 y hlt hfy
      · exact checkX_sound h.1
    · intro y hy hfy
      rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | rfl
      · exact ih h y hlt hfy
      · exact absurd hfy hle

def checkZ : ℕ → Bool
  | 0 => true
  | z + 1 =>
    let zv := f8 z
    if zv ≤ N then
      checkY (N - zv) 54 && checkZ z
    else
      checkZ z

lemma checkZ_sound {bound : ℕ} (h : checkZ bound = true) :
    ∀ z < bound, f8 z ≤ N → ∀ y < 54, f6 y ≤ N - f8 z →
      ∀ x < 176, f4 x ≤ N - f8 z - f6 y →
        ∀ w : ℕ, w * (w + 1) ≠ N - f8 z - f6 y - f4 x := by
  induction bound with
  | zero => intro z hz; omega
  | succ k ih =>
    unfold checkZ at h; dsimp only at h
    split_ifs at h with hle
    · simp only [Bool.and_eq_true] at h
      intro z hz hfz
      rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hlt | rfl
      · exact ih h.2 z hlt hfz
      · exact checkY_sound h.1
    · intro z hz hfz
      rcases Nat.lt_succ_iff_lt_or_eq.mp hz with hlt | rfl
      · exact ih h z hlt hfz
      · exact absurd hfz hle

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem checkZ_31 : checkZ 31 = true := by decide

theorem a306571_counterexample :
    ∀ w x y z : ℕ,
      w * (w + 1) + Nat.choose (x + 3) 4 + Nat.choose (y + 5) 6 + Nat.choose (z + 7) 8 ≠ 41215718 := by
  intro w x y z h
  have hz : z < 31 := by
    by_contra hge
    push Not at hge
    have h1 : Nat.choose 38 8 ≤ Nat.choose (z + 7) 8 := Nat.choose_le_choose 8 (by omega)
    have h2 : Nat.choose 38 8 = 48903492 := by
      have := choose8_eq 31; rw [this]; decide
    omega
  have hy : y < 54 := by
    by_contra hge
    push Not at hge
    have h1 : Nat.choose 59 6 ≤ Nat.choose (y + 5) 6 := Nat.choose_le_choose 6 (by omega)
    have h2 : Nat.choose 59 6 = 45057474 := by
      have := choose6_eq 54; rw [this]; decide
    omega
  have hx : x < 176 := by
    by_contra hge
    push Not at hge
    have h1 : Nat.choose 179 4 ≤ Nat.choose (x + 3) 4 := Nat.choose_le_choose 4 (by omega)
    have h2 : Nat.choose 179 4 = 41356876 := by
      have := choose4_eq 176; rw [this]; decide
    omega
  rw [choose4_eq, choose6_eq, choose8_eq] at h
  have hfz : f8 z ≤ N := by unfold N; omega
  have hfy : f6 y ≤ N - f8 z := by unfold N; omega
  have hfx : f4 x ≤ N - f8 z - f6 y := by unfold N; omega
  have hne := checkZ_sound checkZ_31 z hz hfz y hy hfy x hx hfx w
  unfold N at hne
  omega

#print axioms a306571_counterexample

end A306571
