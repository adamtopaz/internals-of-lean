import InternalsOfLean.Part1_Authoring

/-!
# The challenge

A challenge states theorems and leaves the proofs as `sorry`. It is written by
someone we trust, and we *read* it. Then anyone may submit a solution: a module that
proves theorems with the same names. `comparator` checks, at the level of kernel
`Expr`s, that

* every named theorem in the solution has *exactly* the challenge's statement,
* the solution uses only the permitted axioms,
* the kernel accepts the solution.

The configuration (`comparator.json` in the project root) names the challenge module,
the solution module, the theorems and the permitted axioms.
-/

open InternalsOfLean

theorem sum_of_odds (n : Nat) : sumOdds n = n * n := by
  sorry
