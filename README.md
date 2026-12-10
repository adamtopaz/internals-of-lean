# The internals of Lean

An interactive, one-hour tour of what happens between typing a `.lean` file and the
moment a proof is *checked*: syntax, elaboration (commands, terms, tactics),
unification, expressions, the environment, the kernel — and the stricter checks
beyond it: environment replay, exports, independent kernels and `comparator`.

There are no slides. The talk *is* this repository: one Lean file per part, each with
commentary, live examples, and a **Try it** section with exercises at the end.
Everything uses core Lean only (no Mathlib), so setup takes a minute.

## Setup

You need Lean (via [elan](https://github.com/leanprover/elan)) and VS Code with the
Lean 4 extension. Then:

```sh
git clone https://github.com/adamtopaz/internals-of-lean.git
cd internals-of-lean
lake build
```

The first `lake build` downloads the Lean toolchain pinned in `lean-toolchain`
(v4.36.0, a few hundred MB) if you don't have it yet; please do this *before* the talk.
It ends with `Build completed successfully` (two warnings about `sorry` are intended).

Then open the **folder** in VS Code (*File → Open Folder…*) and open
`InternalsOfLean/Part1_Authoring.lean`. Lean's output appears in the *infoview*
(`Ctrl+Shift+Enter`, or `Cmd+Shift+Enter` on macOS).

All commands below work the same on Linux, macOS and Windows.

## The flow

The running example, from Part 1 on: the sum of the first `n` odd numbers is `n²`.

| min | file | topic |
|----:|------|-------|
| 5 | [`Part1_Authoring`](InternalsOfLean/Part1_Authoring.lean) | the running example: a definition, a theorem, the infoview |
| 7 | [`Part2_Syntax`](InternalsOfLean/Part2_Syntax.lean) | parsing to `Syntax`, extensible grammar, macros, hygiene |
| 6 | [`Part3_Expr`](InternalsOfLean/Part3_Expr.lean) | `Expr`: de Bruijn indices, constants, universes; no notation left |
| 5 | [`Part4_Environment`](InternalsOfLean/Part4_Environment.lean) | constants, what `def` really adds, recursors, extensions, `.olean` |
| 9 | [`Part5_Elaboration`](InternalsOfLean/Part5_Elaboration.lean) | commands and terms: metavariables, implicits, instances, coercions |
| 6 | [`Part6_Unification`](InternalsOfLean/Part6_Unification.lean) | `isDefEq`, reduction, transparency, higher-order problems |
| 7 | [`Part7_Tactics`](InternalsOfLean/Part7_Tactics.lean) | goals are metavariables; writing tactics; a lying tactic |
| 5 | [`Part8_Kernel`](InternalsOfLean/Part8_Kernel.lean) | `addDecl`, what the kernel knows, kernel vs elaborator defeq |
| 8 | [`Part9_Trust`](InternalsOfLean/Part9_Trust.lean) | replay, exports, six kernels, `comparator` (in the terminal) |

```
 text of a .lean file
   │  parser (extensible: notation, syntax, macro_rules)            Part 2
   ▼
 Syntax ── macro expansion ──▶ Syntax
   │  elaborator: commands, terms, tactics                          Parts 5, 7
   │    metavariables, unification, type class search               Part 6
   ▼
 Expr  (all holes filled)                                           Part 3
   │  addDecl
   ▼
 kernel: type check                                                 Part 8
   │
   ▼
 environment ── lake build ──▶ .olean files                         Part 4
   │
   ├─ leanchecker: replay every declaration in a fresh process      Part 9
   ├─ leanexport ──▶ .ndjson ──▶ lean4lean · nanoda · con-leche · con-ron · …
   └─ comparator: the right statements? only the allowed axioms?
```

## Part 9 cheat sheet

Run these in a terminal from the project root:

```sh
# Environment replay
lake build Cheats
lake env leanchecker Cheats.SkipKernel          # rejects the bogus theorem
lake env leanchecker InternalsOfLean.Part1_Authoring

# Exports (plain-text kernel declarations)
lake exe verify export InternalsOfLean.Part1_Authoring InternalsOfLean.sumOdds

# Independent kernels (declaration names in full)
lake exe verify check InternalsOfLean.Part1_Authoring InternalsOfLean.sumOdds_eq --paranoid
lake exe verify check Cheats.SkipKernel oops --paranoid

# comparator (each run takes ~30–60 s)
lake exe verify compare                                   # honest solution: accepted
lake exe verify compare Comparator/BadAxiom.json          # rejected
lake exe verify compare Comparator/BadStatement.json      # rejected
lake exe verify compare Comparator/BadNativeDecide.json   # rejected
```

`lake exe verify` ([`Verify.lean`](Verify.lean)) is a small cross-platform wrapper
around tools that ship with every Lean toolchain since v4.35: `leanexport`,
`lake check --from-export`, and `lake comparator`. On Linux, `lake check` and
`lake comparator` can also build and export a project themselves inside a `bwrap`
sandbox (e.g. just `lake comparator`); see Part 9.

## Layout

```
InternalsOfLean/   the talk, Part1 … Part9
Comparator/        a challenge, an honest solution, three dishonest ones, configs
Cheats/            a file that gets `False` past `#print axioms` (not built by default)
Verify.lean        `lake exe verify`: export + check + compare on any OS
comparator.json    the default comparator configuration
```

## Further reading

* [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/) and the
  [Lean Language Reference](https://lean-lang.org/doc/reference/latest/)
* [Metaprogramming in Lean 4](https://leanprover-community.github.io/lean4-metaprogramming-book/):
  syntax, macros, elaborators, `MetaM`, tactics
* [Type Checking in Lean 4](https://ammkrn.github.io/type_checking_in_lean4/): the kernel,
  in detail, by the author of `nanoda`
* M. Carneiro, [Lean4Lean: Verifying a Typechecker for Lean, in Lean](https://arxiv.org/abs/2403.14064)
* [comparator](https://github.com/leanprover/comparator), and the
  [Lean v4.35.0 release notes](https://lean-lang.org/doc/reference/4.36.0/releases/v4.35.0/)
  on `lake check`, `lake comparator` and the bundled checkers
