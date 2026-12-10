import InternalsOfLean.Part1_Authoring

/-! # Dishonest (or just careless) solution 3: `native_decide`

`native_decide` compiles the decision procedure to machine code and runs it. The
kernel cannot check that; instead Lean adds an *axiom* saying "the compiled code
returned `true`". Trusting it means trusting the compiler and the runtime. -/

open InternalsOfLean

theorem sum_of_odds (n : Nat) : sumOdds n = n * n := by
  have small : sumOdds 1000 = 1000 * 1000 := by native_decide   -- not even needed!
  exact sumOdds_eq n
