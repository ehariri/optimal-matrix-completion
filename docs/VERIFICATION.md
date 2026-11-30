# Verification

This page records the checks for the proof and audits in release `v1.0.0`.

## What has to be trusted

1. **The statement.** That `InformationLimit` and the fourteen definitions it
   uses say what they are meant to say. This is a matter for a human reader;
   see [STATEMENT.md](STATEMENT.md).
2. **The Lean kernel**, version `v4.24.0`, which checks every proof term.
3. **Mathlib**, at commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, for the
   real numbers, matrices, finite sums and the rest of the background.
4. **Three axioms**: `propext`, `Classical.choice` and `Quot.sound`. These are
   the standard axioms of Lean and are used throughout Mathlib.

The kernel checks the declarations in all 50 proof files.

## Checking it yourself

Install [elan](https://lean-lang.org/install/), which selects the Lean
version named in `lean-toolchain`. Then, from the repository root:

```bash
lake exe cache get
```

```bash
lake build
```

`lake exe cache get` downloads Mathlib's compiled files. With an empty project
build directory, `lake build` compiles all 52 project library files, including
the umbrella module and the audit.

### The audit

[MatrixCompletion/ProofAudit.lean](../MatrixCompletion/ProofAudit.lean) is
part of the build. It fails unless all three of the following hold.

1. `matrix_completion_information_limit` proves the statement written out in
   full, without the `InformationLimit` abbreviation.
2. `#print axioms` for each of the recovery and minimax theorems lists exactly `propext`,
   `Classical.choice` and `Quot.sound`.
3. Every other declaration in every imported project module depends only on
   those three axioms. A `sorry` anywhere would appear as the axiom `sorryAx`
   and fail this check.

To run it on its own:

```bash
lake env lean MatrixCompletion/ProofAudit.lean
```

After building, run the [kernel replay](../scripts/Replay.lean) to reproduce
the declaration counts below.

```bash
lake env lean --run scripts/Replay.lean
```

### Independent statements and the fixed-pair example

After fetching the pinned Mathlib cache, run `bash audit/check.sh` from the repository root. This builds and kernel-replays the release, compiles the two independently reconstructed statements and their equivalence proofs, and kernel-replays them together with the four-by-four fixed-pair counterexample. The checks live under `audit/` and run separately from the default build. [Statements, provenance and check details](../audit/README.md)

### Searching the sources

The following searches should print nothing. The first looks for unfinished
proofs. The second looks for added axioms and for the Lean features that can
bypass the kernel or change the environment behind its back.

```bash
grep -rnwE "sorry|sorryAx" MatrixCompletion MatrixCompletion.lean
```

```bash
grep -rnE "^\s*(private |protected )?axiom\b|native_decide|ofReduceBool|implemented_by|@\[extern|\bunsafe\b|skipKernelTC|addDeclWithoutChecking" MatrixCompletion
```

The only metaprogram in the proof library is the audit itself, which reads the
environment and changes nothing. The proof files use file-local shorthand of
the form `local notation "E" => Entry n₁ n₂`, and no macros or syntax
extensions.

## Release checks

The released proof includes the [square minimax lower bound](../MatrixCompletion/MinimaxLowerBound.lean) for arbitrary randomized decoders under the same Bernoulli sampling law as the recovery theorem. Appendix D gives the mathematical proof. [Full paper](../paper/full-proof/optimal-matrix-completion-full.pdf)

With an empty project build directory and the pinned dependency cache, the build completed 7,403 jobs. The axiom audit passed for both theorems. Kernel replay checked 691 proof declarations across 50 modules and 105 audit declarations. The [audit guide](../audit/README.md) gives the audited statements and their provenance.

The following checks exercise the repeated-entry trace bound and the compatibility of row and column assignments across factors.

```bash
lake env lean scripts/CheckMixedWord.lean
lake env lean scripts/CheckFrameBoundary.lean
```
