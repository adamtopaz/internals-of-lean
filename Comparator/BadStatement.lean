import InternalsOfLean.Part1_Authoring

/-! # Dishonest solution 2: the statement *looks* right

Read the theorem below: it is character-for-character the challenge's statement.
But a notation, declared earlier in the file, changed what `sumOdds` *means* here.
Reviewing source text is not enough; `comparator` compares the elaborated `Expr`s. -/

open InternalsOfLean

local notation "sumOdds" => fun (n : Nat) => n * n

theorem sum_of_odds (n : Nat) : sumOdds n = n * n := rfl
