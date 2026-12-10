import Lean
import InternalsOfLean.Part1_Authoring

/-!
# Part 2 — Syntax (≈ 7 min)

A `.lean` file is processed **one command at a time**: parse a command, elaborate
it, update the environment, move on. (That is why a later command can change how
an earlier-*defined* notation parses the *rest* of the file.)

The parser turns text into a `Lean.Syntax` tree. `Syntax` knows nothing about
types or meaning: it is just a tree of *nodes* (labelled by a *syntax kind*),
*atoms* (keywords, symbols) and *identifiers*.

To see it, we write our own command `#parse`. (How commands like this work is the
subject of Part 5; for now just use it.)
-/

open Lean Elab Command

namespace InternalsOfLean

/-- Render a `Syntax` tree compactly: `(kind child₁ child₂ …)`. -/
partial def syntaxTree : Syntax → Format
  | .node _ kind args =>
    let kind := kind.toString.replace "Lean.Parser.Term." ""
    if args.isEmpty then f!"({kind})"
    else .paren (.text kind ++ .nest 2 (.join (args.toList.map (fun a => .line ++ syntaxTree a))))
  | .atom _ val => repr val
  | .ident _ _ val _ => f!"`{val}"
  | .missing => "<missing>"

/-- `#parse t` shows the syntax tree the parser produced for the term `t`. -/
elab "#parse " t:term : command => logInfo (syntaxTree t.raw)

#parse sumOdds n + 1
#parse fun n => sumOdds n
#parse 2 * n + 1 = n * n     -- precedence is decided here, by the parser

/-!
## The grammar is extensible

`notation`, `infix`, `syntax`, `macro` all add parser rules *at runtime*, while the
file is being processed. Mathematicians mostly use `notation`.
-/

/-- Postfix squaring: `n²`. -/
notation:max n:max "²" => n * n

#parse n²
example (n : Nat) : sumOdds n = n² := sumOdds_eq n

/-!
## Macros: syntax → syntax

A *macro* rewrites syntax into other syntax, before any type checking happens.
`notation` above was really a macro. Here is one written out in full: a new
syntax kind, plus a rule saying what it expands to.
-/

syntax "∑odd " term:max : term
macro_rules
  | `(∑odd $n) => `(sumOdds $n)

#eval ∑odd 10

/-- `#expand t` runs all macros in `t` and shows the result. -/
elab "#expand " t:term : command => do
  let t' ← liftMacroM (expandMacros t)
  logInfo m!"{t}\n  ↦\n{t'}"

#expand ∑odd 10
#expand n²
#expand if n = 0 then 1 else 2
#expand a + b    -- `+` is not a function call yet: it becomes `binop% HAdd.hAdd a b`

/-!
## Hygiene

Names introduced by a macro cannot capture the user's names. The `x` inside
`twice` is a *different* `x` from the user's `x`, even though they print alike.
-/

macro "twice " t:term:max : term => `(let x := $t; x + x)

#eval let x := 10; twice (x + 1)   -- 22, not 2 * (22 + 1) or anything stranger
#expand twice (x + 1)              -- look for the `✝` mark on the macro's `x`

/-!
## Try it

1. `#parse` your favourite term: a `match`, a `∀`, a set-builder-like `{x | p x}`.
2. Define `notation "⟪" a ", " b "⟫" => a * b + b * a` and `#parse` / `#eval` it.
3. Write a macro `swap! a b` that expands to `(b, a)`.

**Takeaway.** After parsing and macro expansion we still only have *syntax*:
no types, no resolved names. Turning syntax into meaning is *elaboration* (Part 5).
Next: what elaboration produces.
-/

end InternalsOfLean
