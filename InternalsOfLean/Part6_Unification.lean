import Lean
import InternalsOfLean.Part5_Elaboration

/-!
# Part 6 — Unification and definitional equality (≈ 6 min)

`isDefEq a b` (written `a =?= b`) is the workhorse of elaboration. It answers
"are `a` and `b` equal *by computation*?", and while doing so it may **assign
metavariables** to make them equal. That is how holes get filled.

"By computation" means up to the reduction rules of the type theory:

* β : `(fun x => t) a  ⟶  t[a/x]`
* δ : unfold a definition, e.g. `sumOdds 3 ⟶ Nat.brecOn 3 …`
* ι : a recursor applied to a constructor computes (`Nat.rec z s 0 ⟶ z`)
* ζ : `let x := v; t  ⟶  t[v/x]`
* η : `fun x => f x ≡ f`, and `p ≡ ⟨p.1, p.2⟩` for structures
* proof irrelevance: any two proofs of the same proposition are equal

The elaborator's `isDefEq` is *heuristic*: it has caches, it postpones, and it
respects **transparency** settings (`@[reducible]`, `@[irreducible]`, …) that the
kernel ignores. The kernel has its own, simpler, definitional equality check.
-/

open Lean Elab Command Term Meta

namespace InternalsOfLean

/-- `#unify a =?= b` elaborates both sides (`_` makes a hole), runs `isDefEq` and
shows the result and what the holes were assigned.
`#unify_reducible` may only unfold `@[reducible]` definitions.
`#unify_trace` also shows the trace of `isDefEq`. -/
def runUnify (a b : Syntax) (reducibleOnly trace : Bool := false) : CommandElabM Unit :=
  liftTermElabM do
    let a ← elabTerm a none
    synthesizeSyntheticMVarsNoPostponing
    let b ← elabTerm b (← inferType a)
    synthesizeSyntheticMVarsNoPostponing
    let a0 ← ppExpr (← instantiateMVars a)
    let b0 ← ppExpr (← instantiateMVars b)
    let holes ← ((← getMVars a) ++ (← getMVars b)).mapM fun h => return (h, ← ppExpr (.mvar h))
    let go := if reducibleOnly then withReducible (isDefEq a b) else isDefEq a b
    let ok ← withOptions (fun o => o.setBool `trace.Meta.isDefEq trace) go
    let mut msg := m!"{a0}  =?=  {b0}\n  ↦ {ok}"
    for (h, name) in holes do
      if let some v ← getExprMVarAssignment? h then
        msg := msg ++ m!"\n  {name} := {← instantiateMVars v}"
    logInfo msg

elab "#unify " a:term " =?= " b:term : command => runUnify a b
elab "#unify_reducible " a:term " =?= " b:term : command => runUnify a b (reducibleOnly := true)
elab "#unify_trace " a:term " =?= " b:term : command => runUnify a b (trace := true)

/-! ## Unification fills holes -/

#unify _ + 1 =?= sumOdds 3 + 1           -- first-order: match the structure
#unify (_ : Nat) * _ =?= 4 * 5
#unify [_, 2] =?= [1, _]

/-! ## …by computing when needed -/

#unify sumOdds 3 =?= 9                   -- δ, ι, β, … until both sides are `9`
#unify (fun x => x + 1) 2 =?= 3
#unify_reducible sumOdds 3 =?= 9         -- `sumOdds` is not `@[reducible]`: no

/-! ## Higher-order problems have many solutions; Lean picks one -/

#unify (_ : Nat → Nat) 3 =?= sumOdds 3   -- `?f := sumOdds`? or `?f := fun _ => sumOdds 3`?

/-! ## Watching it work -/

#unify_trace sumOdds 2 =?= 4

/-!
## `rfl`, `decide`, and transparency

`rfl` asks `isDefEq` whether both sides are equal. `decide` instead evaluates a
`Decidable` instance to `true`. Both end up as *kernel* computations as well (Part 8).
-/

example : sumOdds 3 = 9 := by rfl
example : sumOdds 3 = 9 := by decide
example : sumOdds 3 = 9 := by
  fail_if_success with_reducible rfl      -- not allowed to unfold `sumOdds`
  rfl

/-- An irreducible definition: the elaborator will not unfold it … -/
@[irreducible] def secret : Nat := 5

example : secret = 5 := by
  fail_if_success rfl                     -- the elaborator refuses to look inside
  with_unfolding_all rfl                  -- … unless told to. The kernel never refuses:
                                          -- irreducibility is an elaborator setting, not logic.

/-!
## Try it

1. `#unify _ :: _ =?= [1, 2, 3]`. What were the holes assigned?
2. `#unify _ + 1 =?= 7` finds `6`. What does `#unify (_ : Nat) + _ =?= 7` do, and why?
3. `#unify (fun (x : Nat) => _) =?= (fun (x : Nat) => x + 1)`. The hole is displayed
   as `?m x`: a hole under a binder may depend on the bound variable.
4. Mark a definition `@[reducible]` and see `#unify_reducible` change its answer.

**Takeaway.** Holes are filled by unification, which computes. Elaborator defeq and
kernel defeq are two different implementations of the same idea; only the kernel's
is trusted. Next: tactics, which are just programs that fill holes.
-/

end InternalsOfLean
