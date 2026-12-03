# Optimal Matrix Completion

Emaan Hariri · [Full paper (PDF)](paper/full-proof/optimal-matrix-completion-full.pdf) · [Short proof sketch (PDF)](paper/optimal-matrix-completion.pdf) · [Paper-to-Lean correspondence](THEOREMS.md) · [Proof map](docs/PROOF_MAP.md)

This repository contains the Lean 4 proofs of both bounds in *Optimal Matrix Completion*.

- **Recovery.** Under standard incoherence and independent Bernoulli sampling, nuclear-norm minimization exactly recovers any fixed real $n_1 \times n_2$ matrix of rank $r$ and incoherence at most $\mu$ with high probability given $O(\mu r \max\{n_1,n_2\}\log(n_1+n_2))$ expected observations. [Lean theorem](MatrixCompletion/RecoveryTheorem.lean)
- **Optimality.** For square $n \times n$ matrices with $\mu r\log n=o(n)$, the matching lower bound holds for every randomized estimator. The minimax rate is $\Theta(\mu r n\log n)$ expected observations. [Lean theorem](MatrixCompletion/MinimaxLowerBound.lean)

The paper’s acknowledgments describe how GPT, Claude, and Gemini contributed to the proof and manuscript.

## Verify the proofs

With [elan](https://lean-lang.org/install/) installed, run these commands from the repository root.

```bash
lake exe cache get
bash audit/check.sh
```

The script builds the project, checks axiom dependencies, replays the proofs, and compares both theorems with independently formalized statements from the paper. GitHub Actions runs the same script on pushes and pull requests. [Audit guide](audit/README.md) · [CI workflow](.github/workflows/lean-ci.yml)
