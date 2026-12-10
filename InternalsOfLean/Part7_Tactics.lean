import Lean
import InternalsOfLean.Part6_Unification

/-!
# Part 7 — Elaboration of tactics (≈ 7 min)

`by tac` is just another *term* elaborator. It

1. creates a metavariable `?g : T` for the expected type `T` (the *goal*),
2. postpones itself until `T` is known, then
3. runs the tactic program `tac` (in `TacticM`), whose job is to **assign** `?g`.

A goal *is* a metavariable. "The goals" is a list of unassigned metavariables.
Tactics assign them, often creating new ones (the subgoals). When no goals remain,
the term is the instantiated `?g`, and it goes to the kernel like any other term.
-/

open Lean Elab Tactic Meta

namespace InternalsOfLean

/-- A tactic that prints each goal as the metavariable it is. -/
elab "show_goals_as_mvars" : tactic => do
  for g in ← getGoals do
    logInfo m!"{Expr.mvar g} : {← g.getType}"

/-- `watch tac` runs `tac` and shows what it assigned to the main goal. -/
elab "watch " t:tactic : tactic => do
  let g ← getMainGoal
  let name ← ppExpr (.mvar g)            -- render the name *before* it gets assigned
  evalTactic t
  logInfo m!"{name} := {← instantiateMVars (.mvar g)}"

example (n : Nat) : sumOdds 1 = 1 ∧ sumOdds n = n * n := by
  show_goals_as_mvars
  watch constructor          -- the goal is assigned `⟨?left, ?right⟩`: two new holes
  show_goals_as_mvars
  · watch rfl
  · watch exact sumOdds_eq n

/-! ## What term did the tactics build? -/

example : sumOdds 3 = 9 := by show_term decide
example (n : Nat) : sumOdds (n + 1) = sumOdds n + (2 * n + 1) := by show_term rfl
example (a b : Nat) (h : a = b) : b = a := by show_term exact h.symm
example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by show_term constructor <;> assumption

/-! ## Writing tactics

The easy way: a *macro*, i.e. a tactic that expands to other tactics.
-/

macro "crush" : tactic => `(tactic| first | rfl | decide | omega | simp_all [sumOdds])

example : sumOdds 4 = 16 := by crush
example (n : Nat) (h : n = 3) : sumOdds n = 9 := by crush

/-!
The real way: a program in `TacticM`. Here is a tactic that closes a goal `a = b`
with the term `Eq.refl a` — **without checking** that `a` and `b` are definitionally
equal. A buggy (or malicious) tactic, in other words.
-/

elab "trust_me_rfl" : tactic => do
  let goal ← getMainGoal
  let some (_, lhs, _) := (← goal.getType).eq? | throwError "trust_me_rfl: not an equation"
  goal.assign (← mkEqRefl lhs)          -- no `isDefEq` check!
  replaceMainGoal []

example : sumOdds 3 = 9 := by trust_me_rfl       -- fine: really true by computation

/-- error: (kernel) declaration type mismatch, 'InternalsOfLean._example' has type
  sumOdds 3 = sumOdds 3
but it is expected to have type
  sumOdds 3 = 10 -/
#guard_msgs in
example : sumOdds 3 = 10 := by trust_me_rfl      -- the tactic "succeeds" … the kernel says no
-- (Delete the `#guard_msgs in` line above to see the error live.)

/-! ## `sorry` is just an axiom -/

theorem cheating : sumOdds 5 = 26 := by sorry
#print axioms cheating                   -- `sorryAx`

/-!
## Try it

1. Write `macro "odd_auto" : tactic => ...` that tries `simp [sumOdds_eq]` then `omega`,
   and use it to prove `sumOdds n + 2 * n + 1 = (n + 1) * (n + 1)`.
2. `show_term` the proof of `sumOdds_eq` from Part 1 (copy it here). How big is it?
3. Make `trust_me_rfl` safe: check `← isDefEq lhs rhs` before assigning.

**Takeaway.** Tactics are untrusted programs that construct terms. Whatever they do,
the result is an `Expr` that must get past the kernel. Next: the kernel.
-/

end InternalsOfLean
