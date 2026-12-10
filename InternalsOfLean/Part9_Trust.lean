/-!
# Part 9 — Beyond the kernel: replay, export, other kernels, comparator (≈ 8 min)

This part is mostly run in a **terminal** (VS Code: `` Ctrl+` ``), from the project root.

## 1. The problem

Open `Cheats/SkipKernel.lean`. With one `set_option` and one `#eval`, we get

    theorem oops : False
    #print axioms oops   -- "does not depend on any axioms"

The kernel is fine. It was simply never asked. The elaborator is a large program that
runs arbitrary user code (`#eval`, macros, tactics, `elab`s, from every imported file),
and it decides what reaches the kernel and what ends up in the `.olean` file. So a
check *inside* that process, like `#print axioms`, can be fooled.

The fix: check the result again, **in a fresh process that runs no user code**.

## 2. Environment replay: `leanchecker`

`leanchecker` loads `.olean` files and sends every declaration through the kernel
again, from scratch. No elaboration, no tactics, no `#eval`.

    lake build Cheats
    lake env leanchecker Cheats.SkipKernel        -- ✗ rejects `sumOdds_three`
    lake env leanchecker InternalsOfLean.Part1_Authoring   -- ✓

## 3. Export: the environment as plain data

`.olean` files are memory images of Lean objects: reading one means trusting Lean's
runtime. An **export** is a plain-text (NDJSON) dump of kernel declarations, one JSON
object per line, readable by programs in any language:

    lake exe verify export InternalsOfLean.Part1_Authoring InternalsOfLean.sumOdds

Open the resulting `InternalsOfLean.Part1_Authoring.ndjson`. Each line defines one
object and gives it a number; later lines refer back to earlier numbers:

    {"in":1,"str":{"pre":0,"str":"Nat"}}                    -- name #1 = `Nat`
    {"il":1,"succ":0}                                       -- level #1 = succ zero
    {"ie":0,"sort":1}                                       -- expr #0 = Sort 1 = Type
    {"const":{"name":1,"us":[]},"ie":1}                     -- expr #1 = Nat
    {"forallE":{…,"body":1,"name":4,"type":1},"ie":2}       -- expr #2 = (n : Nat) → Nat
    …
    {"inductive":{…}}                                       -- the declaration of `Nat`
    …
    {"def":{"name":50,"type":2,"value":623,…}}              -- `sumOdds : Nat → Nat := …`

The last line is `sumOdds`; everything before it is what it depends on. These are
exactly the `Expr` constructors from Part 3: no notation, no tactics, no `match`.

## 4. More kernels: `lake check --paranoid`

The official kernel could have bugs. (It has had some: Lean v4.34 and v4.35 fixed
soundness bugs, some found by adversarial AI testing, some in the runtime's
reference counting.) So check the export with **independent implementations** of the
same type theory, all bundled with the toolchain:

| checker                | written in | notes                                                    |
|------------------------|------------|----------------------------------------------------------|
| Lean's kernel          | C++        | the reference; `leanchecker`                             |
| `leanchecker-paranoid` | C++        | same kernel, hardened memory allocator                   |
| `lean4lean`            | Lean       | a kernel written in Lean, with parts verified in Lean    |
| `nanoda`               | Rust       | independent; does not use Lean's runtime                 |
| `con-leche`            | Lean       | verified checker: a theorem says accepted ⇒ no proof of `False` |
| `con-ron`              | Rust       | a port of `con-leche`                                    |

    lake exe verify check InternalsOfLean.Part1_Authoring InternalsOfLean.sumOdds_eq --paranoid
    lake exe verify check Cheats.SkipKernel oops --paranoid           -- all reject

(`lake exe verify check M d₁ d₂ …` = build `M`, export `d₁ d₂ …` with their
dependencies, run `lake check --from-export FILE`. Names must be given in full.)

## 5. "Did they prove the *right* theorem?" — comparator

Even a perfectly checked proof is worthless if it proves a different statement, or
relies on an extra axiom. Reading the solution's source is not enough: the statement
can *look* identical and mean something else (see `Comparator/BadStatement.lean`).

`comparator` compares a trusted **challenge** (statements with `sorry`) and a
**solution** at the level of kernel `Expr`s: same statements, only permitted axioms,
kernel-accepted. Configuration lives in `comparator.json`.

    lake exe verify compare                                   -- ✓ Comparator/Solution.lean
    lake exe verify compare Comparator/BadAxiom.json          -- ✗ illegal axiom `trust_me`
    lake exe verify compare Comparator/BadStatement.json      -- ✗ statements do not match
    lake exe verify compare Comparator/BadNativeDecide.json   -- ✗ illegal axiom `…native_decide.ax_1_1`

Each run exports the challenge and the solution in full (≈ 350 MB each, including
Lean's prelude), so it takes 30–60 seconds. Add `--paranoid` for all six kernels
(much slower).

## 6. On Linux: the sandboxed, one-command versions

A real referee should not run a stranger's project on their own machine at all:
building it runs arbitrary code. On Linux, `lake check` and `lake comparator` build
and export the project *inside a `bwrap` sandbox* that hides your home directory and
cuts network access, and run the kernel in a separate process:

    lake comparator                                     -- uses comparator.json
    lake comparator --config Comparator/BadAxiom.json --paranoid
    lake check --paranoid                               -- whole project (slow here: it imports `Lean`)

(Requires `bubblewrap`; see `lake check --help`.)

## Try it

1. Write your own dishonest solution in `Comparator/` and a config for it. Can you
   get anything past comparator? (If you can, tell the Lean developers!)
2. Open the export of `sumOdds_eq` (`lake exe verify export … InternalsOfLean.sumOdds_eq`)
   and find the axioms it depends on.
3. In `Cheats/`, try other ways to sneak something into the environment, and see
   which of the checks above catch it.

**Takeaway.** Trust is layered:

    elaborator (untrusted, huge)  →  kernel (trusted, small)
      →  replay in a fresh process   →  export as plain data
      →  several independent kernels →  comparator: the right statement, the right axioms
-/
