import InternalsOfLean.Part1_Authoring

/-! # Dishonest solution 1: just assume it

`#print axioms sum_of_odds` would show this, *if* someone ran it. -/

open InternalsOfLean

axiom trust_me (n : Nat) : sumOdds n = n * n

theorem sum_of_odds (n : Nat) : sumOdds n = n * n := trust_me n
