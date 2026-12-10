/-!
# Part 1 — Authoring (≈ 5 min)

This file is the *running example* of the whole talk. Every later part imports it
and takes it apart. It deliberately imports nothing but Lean's prelude (`Init`), so
that we can later export it and hand it to independent kernels in seconds.

Put your cursor on the lines below and watch the **infoview** (the panel on the
right; `Ctrl+Shift+Enter` / `Cmd+Shift+Enter` opens it).

The fact we formalize: the sum of the first `n` odd numbers is `n²`.

  1 + 3 + 5 + ⋯ + (2n - 1) = n²
-/

namespace InternalsOfLean

/-- `sumOdds n = 1 + 3 + ⋯ + (2n - 1)`, defined by recursion on `n`. -/
def sumOdds : Nat → Nat
  | 0     => 0
  | n + 1 => sumOdds n + (2 * n + 1)

-- Lean is also a programming language: definitions can be run.
#eval sumOdds 10            -- 100
#eval (List.range 8).map sumOdds

-- `#check` shows the type of a term.
#check sumOdds
#check sumOdds 3 = 9        -- a proposition is a type ...
#check (rfl : sumOdds 3 = 9) -- ... and a proof is a term of that type
-- Note the output: `rfl : sumOdds 3 = sumOdds 3`. Lean accepted it because it can
-- *compute* `sumOdds 3` to `9`. Hold on to that thought until Part 6.

/-- The main theorem, proved with tactics.
Move the cursor through the proof and watch the goal change in the infoview. -/
theorem sumOdds_eq (n : Nat) : sumOdds n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    -- goal: sumOdds (n + 1) = (n + 1) * (n + 1)
    simp only [sumOdds, ih, Nat.succ_mul, Nat.mul_succ]
    -- goal: n * n + (2 * n + 1) = n * n + n + (n + 1)
    omega

/-- The same theorem, written directly as a term: induction *is* the recursor `Nat.rec`. -/
theorem sumOdds_eq' (n : Nat) : sumOdds n = n * n :=
  Nat.rec (motive := fun n => sumOdds n = n * n)
    rfl
    (fun n ih => by simp only [sumOdds, ih, Nat.succ_mul, Nat.mul_succ]; omega)
    n

-- Which axioms does the proof rely on?
#print axioms sumOdds_eq

/-!
## Try it

1. Change `n * n` to `n * n + 1` in `sumOdds_eq` and read the error.
2. Prove `sumOdds 100 = 10000` in three ways: `by decide`, `by rfl`, and
   `sumOdds_eq 100`. (We will see in Parts 6 and 8 why the first two work at all.)
3. Remove `omega` and look at the goal it was asked to close.

**What just happened?** We typed text; Lean turned it into *terms* that the
*kernel* accepted. The rest of the talk follows that journey:

  text → syntax → elaboration (commands, terms, tactics) → `Expr` → kernel → environment
-/

end InternalsOfLean
