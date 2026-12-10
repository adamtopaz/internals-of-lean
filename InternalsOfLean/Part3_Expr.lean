import Lean
import InternalsOfLean.Part1_Authoring

/-!
# Part 3 — Expressions (≈ 6 min)

Elaboration turns `Syntax` into `Lean.Expr`, the one data type for *everything*:
types, terms, propositions and proofs alike. It is small:

```
inductive Expr where
  | bvar    : Nat → Expr                          -- bound variable (de Bruijn index)
  | fvar    : FVarId → Expr                       -- free variable (in a local context)
  | mvar    : MVarId → Expr                       -- metavariable: a hole to be filled
  | sort    : Level → Expr                        -- Sort u   (Prop = Sort 0, Type = Sort 1)
  | const   : Name → List Level → Expr            -- a constant from the environment
  | app     : Expr → Expr → Expr                  -- f a
  | lam     : Name → Expr → Expr → BinderInfo → Expr  -- fun x : A => b
  | forallE : Name → Expr → Expr → BinderInfo → Expr  -- (x : A) → B   (∀ and → alike)
  | letE    : Name → Expr → Expr → Expr → Bool → Expr
  | lit     : Literal → Expr                      -- 37, "hello"
  | mdata   : MData → Expr → Expr                 -- annotations, ignored by the kernel
  | proj    : Name → Nat → Expr → Expr            -- structure projection
```

The kernel only ever sees `Expr`s. It never sees `fvar`s or `mvar`s in a finished
declaration: those exist only *during* elaboration.

Our tool for this part: `#show_expr t` elaborates `t` and prints the raw tree.
-/

open Lean Elab Command Meta

namespace InternalsOfLean

/-- A compact rendering of the constructors of an `Expr`. -/
partial def exprTree : Expr → Format
  | .bvar i            => f!"#{i}"
  | .fvar id           => f!"(fvar {id.name})"
  | .mvar id           => f!"?{id.name}"
  | .sort u            => f!"(Sort {u})"
  | .const n []        => f!"{n}"
  | .const n us        => f!"{n}.\{{", ".intercalate (us.map toString)}}"
  | e@(.app ..)        =>
    Format.paren (.join ((e.getAppFn :: e.getAppArgs.toList).map exprTree |>.intersperse .line)) |>.group
  | .lam n t b _       => Format.paren (f!"λ {n.eraseMacroScopes} : {exprTree t} ↦" ++ .nest 2 (.line ++ exprTree b)) |>.group
  | .forallE n t b _   => Format.paren (f!"Π {n.eraseMacroScopes} : {exprTree t}," ++ .nest 2 (.line ++ exprTree b)) |>.group
  | .letE n t v b _    => Format.paren (f!"let {n} : {exprTree t} := {exprTree v};" ++ .line ++ exprTree b)
  | .lit (.natVal n)   => f!"{n}"
  | .lit (.strVal s)   => repr s
  | .mdata _ e         => exprTree e
  | .proj s i e        => f!"({exprTree e}).{s}.{i}"

/-- `#show_expr t` : elaborate `t`, then print its raw `Expr`. -/
elab "#show_expr " t:term : command => liftTermElabM do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  logInfo m!"{e}\n\n{exprTree e}"

/-! ## Variables are numbers: de Bruijn indices -/

#show_expr fun (x : Nat) => x
#show_expr fun (x : Nat) (_y : Nat) => x     -- `#1`: "the binder one level further out"
#show_expr ∀ n : Nat, n = n                  -- `∀` is `Π`; so is `→`
#show_expr Nat → Nat

/-! ## Notation is gone: everything is an application of a constant -/

#show_expr 2 * 3                  -- numerals are `OfNat.ofNat`, `*` is `HMul.hMul` + an instance
#show_expr ∀ n : Nat, sumOdds n = n * n

/-! ## Universes

Every type lives in a `Sort`. `Prop = Sort 0`, `Type = Sort 1`, `Type 1 = Sort 2`, …
Constants can be *universe polymorphic*; `List.{u}` takes a level argument.
-/

#show_expr Prop
#show_expr Type
#show_expr List Nat
#show_expr @List.nil.{0}

/-! The standard pretty-printer can also show (almost) all of it: -/

set_option pp.all true in
#check ∀ n : Nat, sumOdds n = n * n

/-!
## Try it

1. `#show_expr` the term `fun (f : Nat → Nat) => f (f 0)`. Which `#i` is `f`?
2. Find out how `(3 : Int)` and `(3 : Nat)` differ as `Expr`s.
3. `#show_expr (1, 2).1` — is there a `proj`? What about `#show_expr fun (p : Nat × Nat) => p.1`?

**Takeaway.** `Expr` is tiny and contains no notation, no implicit arguments and no
type classes: all of those were *resolved* during elaboration. The constants an
`Expr` mentions live in the *environment* — next.
-/

end InternalsOfLean
