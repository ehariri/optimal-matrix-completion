# Independent audit of the square minimax statement

A fresh agent received the [reconstruction PDF containing Theorem D.1](manuscript-input.pdf) and a Mathlib-only workspace with the release toolchain pins. The PDF was its only project-specific input. Its SHA-256 is `e296edf953e628943c3ef1cb04e99055b57654d93f70c35f9a30d3accd54b058`.

The reader compiled [PaperMinimax.lean](PaperMinimax.lean) and froze it before the bridge was written. Its source SHA-256 is `020125a2e274b1247bd219fa16a4670403b62597aca9336a57fd0cd6513b3965`. The proof compared in the audit is included in `v1.0.0`.

## What the equivalence checks

For every randomized estimator, Theorem D.1 gives a fixed matrix of exactly the prescribed rank and incoherence at most $\mu$. Its error probability includes the draw of the Bernoulli mask and the estimator's private randomness. The independent statement includes the finite hypotheses and the failure bound $(1-\exp(-\sqrt n/2))/2$.

- The paper specification uses an optional real number at each entry. The release uses a mask and a matrix with zero at missing entries. Recovering the mask from the optional entries retains observed zeros. Each direction converts an arbitrary estimator and preserves its error on every fixed input.
- The output laws use the Borel measurable space of finite real matrices in the specification and the coordinatewise product measurable space in the release. Lean proves these measurable spaces equal. Both formulations allow arbitrary output laws for each observation. The risk on a fixed input is a finite sum over masks.
- For each mask, the Bernoulli weights agree. The probability of outputting any matrix different from the input equals one minus the probability of the singleton containing the input.
- The specification uses Mathlib's matrix rank and states both leverage bounds. A compact SVD with positive singular values has exactly that rank. The bridge transports the same matrix in each direction.
- The bound on $\mu$ is converted using $r>0$. The single minimum bounding $p$ is equivalent to the two upper bounds in the release.

[MinimaxBridge.lean](MinimaxBridge.lean) reads the type of the compiled `square_minimax_lower_bound` into `ReleasedClaim`. The theorem `statement_iff` proves both implications by translating estimators, witnesses and risk. The corollary `paper_theorem` applies that equivalence to the released proof. The axiom checks allow only `propext`, `Classical.choice` and `Quot.sound`.

## Reproduce

Run `bash audit/check.sh` from this checkout with the pinned Mathlib dependencies available. It builds and audits the release, replays the release and audit declarations through the kernel, and checks the compiled dependencies. In particular, the equivalence can be used independently of the released lower bound, and the final corollary uses both.

In the original standalone minimax audit, the clean build completed 7,403 jobs. The source axiom audit passed. Kernel replay checked 691 release declarations across 50 modules, skipping seven runtime helpers, followed by all 44 audit declarations. The estimator, matrix-class and proof-dependency checks passed.
