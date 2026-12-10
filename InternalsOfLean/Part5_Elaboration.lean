import Lean
import InternalsOfLean.Part4_Environment

/-!
# Part 5 — Elaboration: commands and terms (≈ 9 min)

**Elaboration** turns `Syntax` into `Expr`, filling in everything the user left out:
implicit arguments, type class instances, coercions, universe levels, the meaning
of overloaded notation, …

It happens in a stack of monads, each extending the one below:

```
CommandElabM   -- elaborates commands: `def`, `theorem`, `#check`, `open`, `notation`, …
  TermElabM    -- elaborates terms: postponement, coercions, instances, `by` blocks
    MetaM      -- metavariables, local contexts, unification (`isDefEq`), `whnf`
      CoreM    -- the environment, options, name generator, `addDecl`
```

## Command elaboration

Each syntax kind of command has an elaborator registered for it. You have already
written three: `#parse`, `#show_expr`, `#consts`. The built-in `def` is no different
in kind, just bigger: elaborate the header, elaborate the body, compile recursion,
send the result to the kernel (`addDecl`), generate equation lemmas, compile code, …
-/

open Lean Elab Command Term Meta

namespace InternalsOfLean

set_option trace.Elab.command true in
def double (n : Nat) : Nat := 2 * n

/-- A command elaborator in three lines: `#hello x` greets an identifier. -/
elab "#hello " x:ident : command => logInfo m!"Hello, {x.getId}!"
#hello world

/-!
## Term elaboration

`elabTerm stx expectedType?` produces an `Expr` *with holes*: metavariables `?m`
standing for things not yet known (an implicit argument, an instance, the type of
a `fun` binder). Some holes are filled by **unification** as soon as possible (Part 6);
others are *postponed* and filled at the end ("synthetic" holes: instances,
coercions, tactic blocks).

`#elab_steps t` shows the term right after `elabTerm`, and again after the
postponed problems were solved.
-/

elab "#elab_steps " t:term : command => liftTermElabM do
  let e ← elabTerm t none
  let before ← ppExpr (← instantiateMVars e)   -- render *now*, holes and all
  synthesizeSyntheticMVarsNoPostponing
  let after ← ppExpr (← instantiateMVars e)
  logInfo m!"right after elabTerm:\n  {before}\n\nafter solving postponed problems:\n  {after}"

set_option pp.explicit true in
#elab_steps [1, 2, 3].map sumOdds
-- The implicit `{α β}` of `List.map` were solved at once, by unification against
-- `sumOdds : Nat → Nat`. The instances for the numerals (`?m.3`, …) were postponed.

set_option pp.explicit true in
#elab_steps fun x => x + 1
-- Right after `elabTerm` nobody knows the type of `x` (`?m.8`). At the very end the
-- elaborator gives up waiting and applies a *default instance*: numerals are `Nat`.

/-! ### Implicit arguments -/

#check List.map                      -- `{α β}` are implicit …
#check @List.map                     -- … `@` makes them explicit
#check @List.map Nat Nat sumOdds

/-! ### Type class instances: a Prolog-like search, run by the elaborator -/

#synth Mul Nat
set_option trace.Meta.synthInstance true in
#synth HMul Nat Nat Nat              -- `n * n` needs this: found via `instHMul` from `Mul Nat`

/-! ### Coercions: inserted when the types don't match -/

#check fun (n : Nat) (i : Int) => i + n      -- `↑n`
set_option pp.coercions false in
#check fun (n : Nat) (i : Int) => i + n      -- what `↑` really is

/-! ### Order matters: the elaborator needs to know types to resolve dot notation -/

#check_failure fun x => x.succ               -- `x : ?α` — no idea what `.succ` means
#check (fun x => x.succ : Nat → Nat)         -- with an expected type it works
#check fun (x : Nat) => x.succ

/-!
## Try it

1. `#elab_steps (fun x => x) 3` and `#elab_steps ((fun x => x) : Nat → Nat) 3`.
2. Turn on `set_option trace.Elab.step true in` before a small `#check` and skim it.
3. Find an expression where `set_option pp.explicit true` reveals an instance argument
   you did not know was there (try `fun (l : List Nat) => l.sum`).

**Takeaway.** Elaboration is a *search*: it guesses, postpones, backtracks, runs type
class resolution and user code. None of it is trusted. Its output is an `Expr` that
will be re-checked by the kernel. The workhorse inside all of this is unification.
-/

end InternalsOfLean
