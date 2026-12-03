# Reproducing the statement audits

From the repository root, use the pinned toolchain and Mathlib cache.

```sh
lake exe cache get
bash audit/check.sh
```

The command builds the proof in this checkout, checks its axioms, and replays its declarations through the Lean kernel. It then compiles the following checks from source and replays them.

| Check | Independent input | What Lean proves |
| --- | --- | --- |
| [Rectangular recovery](recovery/README.md) | Section 1 of the full paper | The reconstructed claim is equivalent to the released upper bound at the witnesses $C=2^{38}$ and $c=3$. The released proof supplies the reconstructed claim. |
| [Square minimax lower bound](minimax/README.md) | Theorem D.1 in the reconstruction PDF | Both formulations quantify over the same matrix class. Estimators translate in both directions with the same risk at every fixed input. The released proof supplies the reconstructed claim. |
| [Four-by-four fixed-pair counterexample](fixed-pair/CandesTaoFixedPair.lean) | Theorem 1.7 and equations (I.18) and (I.20) of Candès and Tao | At the parameters below, the theorem's sampling hypothesis holds and every distinct admissible fixed pair collides with probability at most $81/256$. |

At tag `v1.0.0`, kernel replay checked 691 proof declarations and 105 audit declarations. Both paper theorems and the fixed-pair counterexample passed their axiom checks using only `propext`, `Classical.choice` and `Quot.sound`. [Verification record](../docs/VERIFICATION.md)

Each paper statement was written from its mathematical source in a Mathlib-only workspace and frozen before its bridge was constructed. The two audit directories record the original inputs and file digests. The fixed-pair example is a separate mathematical result.

## Which Candès–Tao statement is tested?

Take $n=m=4$, $r=\mu_0=1$, $\delta=2/5$, and independent sampling with $p=m/n^2=1/4$. The file checks the strict failure of condition (I.20) in the 2010 journal version and its logarithmic form in the [arXiv version, Theorem 1.7](https://arxiv.org/pdf/0903.1476#page=11). Its admissible class uses ordinary real matrix rank and the orthogonal projections onto the column and row spaces in (I.18). Its collision event is equality of the two sampled matrices. [Theorem 1.7, p. 2058, published version](https://authors.library.caltech.edu/records/jtnn6-pa456)

The projection bound implies that a vector in either subspace vanishes identically if one of its four coordinates vanishes. If two admissible matrices disagree at fewer than four positions, they share a complete row and a complete column. A zero at the intersection forces both matrices to vanish. A nonzero intersection determines every other entry from the shared row and column. Hence distinct admissible matrices disagree in at least four positions. For a fixed disagreement set of size $d$, a Bernoulli mask gives identical observations with probability $(1-p)^d$. Here that is at most $(3/4)^4=81/256<2/5$. The Lean theorem `CandesTaoFixedPair.counterexample` rules out even one fixed pair meeting the asserted probability.

In their rank-one example, Candès and Tao count the event that some row is missed. Changing that row produces an alternative completion that can depend on the mask. Their appendix describes the pair in Theorem 1.7 as fixed before sampling. [Rank-one example](https://arxiv.org/pdf/0903.1476#page=13) · [Appendix on lower bounds](https://arxiv.org/pdf/0903.1476#page=46)

Appendix D extends the calculation to every $n\ge3$ with $m=n$, $r=\mu_0=1$, and $\delta=2/5$. The largest fixed-pair collision probability is $(1-1/n)^n$, attained by flipping one row of the all-ones matrix. The Lean audit above checks the $n=4$ instance. [Full paper](../paper/full-proof/optimal-matrix-completion-full.pdf)

The minimax theorem has a different quantifier order. For every estimator there is a fixed input with a large error probability. Its proof pairs row signs after conditioning on the mask and then averages to obtain that fixed input. [Minimax statement bridge](minimax/MinimaxBridge.lean)
