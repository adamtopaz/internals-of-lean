import Lean
import InternalsOfLean.Part3_Expr

/-!
# Part 4 — The environment (≈ 5 min)

The **environment** is the state that elaboration builds up, command by command.
At its core it is a map

  `Name ↦ ConstantInfo`

where a `ConstantInfo` is one of: axiom, definition, theorem, opaque, quotient,
inductive type, constructor, recursor. Each has a name, universe parameters and a
type (an `Expr`); definitions and theorems also have a value (an `Expr`).

On top of that sit **environment extensions**: everything else Lean remembers
(simp lemmas, type class instances, notations, docstrings, …).

`import M` loads `M`'s environment from the file `M.olean`, which `lake build` wrote
under `.lake/build/lib/lean/`.
-/

open Lean Elab Command Meta

namespace InternalsOfLean

-- How big is the environment right now? (Includes all of `Lean` itself.)
#eval show CommandElabM Unit from do
  logInfo m!"{(← getEnv).constants.toList.length} constants"

/-- `#consts p` lists the constants whose name starts with `p`, with their kind. -/
elab "#consts " id:ident : command => do
  let env ← getEnv
  let pre := id.getId
  let mut out := #[]
  for (n, c) in env.constants.toList do
    if pre.isPrefixOf n then
      let kind := match c with
        | .axiomInfo _ => "axiom"   | .defnInfo _ => "def"     | .thmInfo _ => "theorem"
        | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"    | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
      out := out.push s!"{kind}\t{n}"
  logInfo (String.intercalate "\n" (out.qsort (· < ·)).toList)

/-! ## What did `def sumOdds` add? Much more than one constant. -/

#consts InternalsOfLean.sumOdds

/-- `#show_const c` prints the declaration of `c` as stored: its type and its value.
`#show_const! c` also prints the raw `Expr` of the value (careful: proofs are big). -/
elab "#show_const" bang:("!")? id:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let c ← getConstInfo n
  let mut msg := m!"{n} : {c.type}"
  if let some v := c.value? (allowOpaque := true) then
    msg := msg ++ m!"\n\n:=\n{v}"
    if bang.isSome then msg := msg ++ m!"\n\nraw:\n{exprTree v}"
  logInfo msg

-- The equation compiler turned pattern matching + recursion into `Nat.brecOn` and a matcher:
#show_const! sumOdds

-- The kernel knows no recursion and no `match`. It knows *recursors*:
#print Nat
#print Nat.rec          -- the induction principle, generated from the `inductive` declaration

/-! ## Theorems are constants too -/

#show_const sumOdds_eq

-- `#print axioms` walks the environment, collecting every axiom a constant depends on.
#print axioms sumOdds_eq

/-! ## Extensions: e.g. the simp set is environment data, not kernel data. -/

/-- Is `c` currently a simp lemma? -/
elab "#is_simp " id:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  logInfo m!"{n} is a simp lemma: {(← getSimpTheorems).isLemma (.decl n)}"

#is_simp sumOdds_eq
attribute [local simp] sumOdds_eq
#is_simp sumOdds_eq

example (n : Nat) : sumOdds n = n * n := by simp

/-!
## Try it

1. `#consts List.map` — what is `List.map.eq_1`, and when was it created?
2. `#show_const Nat.add` and compare with `#print Nat.add`.
3. Declare `structure Point where x : Nat; y : Nat` and run `#consts InternalsOfLean.Point`.

**Takeaway.** The environment is a big table of kernel-level declarations plus a lot
of elaborator-only bookkeeping. Only the table is ever checked by the kernel.
Next: how a single command is elaborated into new entries of that table.
-/

end InternalsOfLean
