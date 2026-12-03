# Optimal Matrix Completion

[![Lean CI](https://github.com/ehariri/optimal-matrix-completion/actions/workflows/lean-ci.yml/badge.svg?branch=main&event=push)](https://github.com/ehariri/optimal-matrix-completion/actions/workflows/lean-ci.yml?query=branch%3Amain)
[![cLEANsheet Verified Gold at d1ba7d2](https://img.shields.io/badge/cLEANsheet_Verified-Gold-D4AF37?style=flat-square)](https://anrgusc.github.io/cLEANsheet/?repo=ehariri%2Foptimal-matrix-completion&ref=d1ba7d2032dd94120fd86e4f673b685832a8e8d0&arxiv=2611.40571)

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
