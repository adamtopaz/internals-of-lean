import Lean
import InternalsOfLean.Part1_Authoring

/-!
# A cheat: getting a proof of `False` past `#print axioms`

The kernel only checks what it is *given* (Part 8). The elaborator decides what
it is given, and the elaborator runs arbitrary code: every `#eval`, every macro,
every tactic, every `elab` in every imported file. Here we ask it, politely, not to
bother the kernel.

This file is **not** part of `lake build`. Build it with `lake build Cheats`, or just
open it in the editor.
-/

open Lean Elab Command InternalsOfLean

/-- `sumOdds 3 = 10`, "proved" by `Eq.refl 9`. Part 8 showed the kernel rejects this. -/
def bogusDecl : Declaration := .thmDecl {
  name := `sumOdds_three, levelParams := []
  type := mkApp3 (Lean.mkConst ``Eq [1]) (Lean.mkConst ``Nat)
    (mkApp (Lean.mkConst ``sumOdds) (mkNatLit 3)) (mkNatLit 10)
  value := mkApp2 (Lean.mkConst ``Eq.refl [1]) (Lean.mkConst ``Nat) (mkNatLit 9) }

-- So we switch off kernel checking for one command:
set_option debug.skipKernelTC true in
#eval show CommandElabM Unit from liftCoreM <| addDecl bogusDecl

#check sumOdds_three                                    -- sumOdds 3 = 10

theorem oops : False := absurd sumOdds_three (by decide)

#print axioms oops                                      -- "does not depend on any axioms"!

/-!
Everything *inside* Lean now believes `oops : False`, axiom-free. The `.olean` file
that `lake build Cheats` writes contains it too.

To catch this we need to check the environment *again*, outside the process that
built it. See `InternalsOfLean/Part9_Trust.lean`:

    lake env leanchecker Cheats.SkipKernel                   -- replay: rejected
    lake exe verify check Cheats.SkipKernel oops --paranoid  -- six kernels: rejected
-/
