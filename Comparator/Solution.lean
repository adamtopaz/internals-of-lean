import InternalsOfLean.Part1_Authoring

/-! # An honest solution -/

open InternalsOfLean

theorem sum_of_odds (n : Nat) : sumOdds n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumOdds, ih, Nat.succ_mul, Nat.mul_succ]; omega
