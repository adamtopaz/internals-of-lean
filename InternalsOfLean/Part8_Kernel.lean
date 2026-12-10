import Lean
import InternalsOfLean.Part7_Tactics

/-!
# Part 8 — The kernel (≈ 5 min)

At the end of `theorem foo : T := v` the elaborator has an `Expr` for `T` and one for
`v`, with all metavariables instantiated. It wraps them in a `Declaration` and calls
`addDecl`, which hands them to the **kernel** (C++, a few thousand lines). The kernel:

* checks `T` is a type and infers the type `T'` of `v`,
* checks `T'` and `T` are **definitionally equal** (by its *own* defeq algorithm),
* checks names, universe parameters, absence of free variables and metavariables,
* for `inductive`s: checks positivity and universe constraints, then generates the
  recursor and its computation rules.

Only then does the declaration enter the environment.

The kernel knows: `Expr`, inductive types and recursors, quotients, the reduction rules
(β δ ι ζ η, proof irrelevance, structure eta), and fast arithmetic on `Nat` literals.

The kernel does **not** know: syntax, notation, metavariables, tactics, type classes
(instances are just arguments), `match`, recursion (already compiled away),
`@[reducible]`/`@[irreducible]`, `simp` sets, … None of that needs to be trusted.
-/

open Lean Elab Command Term Meta

namespace InternalsOfLean

/-! ## Talking to the kernel directly -/

/-- A theorem `sumOdds 3 = 9` built by hand as raw `Expr`s, with proof `Eq.refl 9`. -/
def handMadeDecl (name : Name) (rhs : Nat) : Declaration :=
  let nat := Lean.mkConst ``Nat
  let lhs := mkApp (Lean.mkConst ``sumOdds) (mkNatLit 3)
  .thmDecl {
    name, levelParams := []
    type  := mkApp3 (Lean.mkConst ``Eq [1]) nat lhs (mkNatLit rhs)  -- sumOdds 3 = rhs
    value := mkApp2 (Lean.mkConst ``Eq.refl [1]) nat (mkNatLit 9)   -- Eq.refl 9 : 9 = 9
  }

-- The kernel must compute `sumOdds 3` to `9` to accept this:
#eval show CommandElabM Unit from liftCoreM <| addDecl (handMadeDecl `handMade 9)
#check handMade

/-- error: (kernel) declaration type mismatch, 'handMadeWrong' has type
  9 = 9
but it is expected to have type
  sumOdds 3 = 10 -/
#guard_msgs in
#eval show CommandElabM Unit from liftCoreM <| addDecl (handMadeDecl `handMadeWrong 10)

/-! ## The kernel's definitional equality is not the elaborator's -/

/-- `#kernel_defeq a =?= b` asks the *kernel's* `isDefEq` (no metavariables allowed). -/
elab "#kernel_defeq " a:term " =?= " b:term : command => liftTermElabM do
  let a ← elabTerm a none
  synthesizeSyntheticMVarsNoPostponing
  let b ← elabTerm b (← inferType a)
  synthesizeSyntheticMVarsNoPostponing
  let a ← instantiateMVars a
  let b ← instantiateMVars b
  match Kernel.isDefEq (← getEnv) {} a b with
  | .ok r    => logInfo m!"kernel: {a} =?= {b}  ↦  {r}"
  | .error e => throwError "kernel exception: {e.toMessageData {}}"

#kernel_defeq sumOdds 3 =?= 9
#unify        secret =?= 5      -- elaborator: `secret` is irreducible, so no (Part 6)
#kernel_defeq secret =?= 5      -- kernel: ignores reducibility annotations, so yes

/-! ## Some things the kernel does by itself -/

example (p : Prop) (h₁ h₂ : p) : h₁ = h₂ := rfl                 -- proof irrelevance
example (x : Nat × Nat) : x = (x.1, x.2) := rfl                 -- structure eta
example (f : Nat → Nat) : (fun x => f x) = f := rfl             -- function eta
example : 123456789 * 987654321 = 121932631112635269 := by decide   -- GMP-backed `Nat`

-- `sumOdds` has no fast path: it is computed by unfolding, one step at a time.
-- `by decide` fails here (try it!): the *elaborator* first evaluates the decision
-- procedure itself and runs into its recursion limit. `decide +kernel` skips that
-- step and lets the kernel do the computation:
example : sumOdds 200 = 40000 := by decide +kernel
example : sumOdds 2000 = 4000000 := by decide +kernel

/-!
## Try it

1. Change `handMadeDecl` so that `value` is `Eq.refl (sumOdds 3)`. Still accepted?
2. `#kernel_defeq (fun (x : Nat) => x + 0) =?= (fun x => x)` and
   `#kernel_defeq (fun (x : Nat) => 0 + x) =?= (fun x => x)`. Why the difference?
   (Look at how `Nat.add` recurses.)
3. How large can you make `n` in `sumOdds n = n * n` by `decide` before it gets slow?

**Takeaway.** The kernel is small, and it is the only thing we *must* trust. But: the
kernel only checks what is *given* to it. Who decides what is given to it? Next.
-/

end InternalsOfLean
