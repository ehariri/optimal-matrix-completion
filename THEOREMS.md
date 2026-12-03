# Paper-to-Lean correspondence

The full paper and the short sketch number their results separately. Each table follows the numbering in the linked manuscript. The two main bounds also have independent paper statements, with Lean proofs of equivalence to the released results. [Recovery audit](audit/recovery/StatementBridge.lean#L122) · [Minimax audit](audit/minimax/MinimaxBridge.lean#L123)

## Full paper

[Optimal Matrix Completion, full proof (PDF)](paper/full-proof/optimal-matrix-completion-full.pdf)

| Manuscript claim | Lean declaration | What Lean checks |
| --- | --- | --- |
| Theorem 1.1. Exact recovery | [`recovery_at_release_constants`](MatrixCompletion/RecoveryTheorem.lean#L11) | For a fixed incoherent rectangular matrix, the probability of unique recovery is at least $1-D^{-3}$ with sampling constant $2^{38}$. |
| Theorem 2.1. Sampling error and cutoff | [`endpoint_moment_tail`](MatrixCompletion/EndpointMoment.lean#L17) · [`cutoff_polynomial_tail`](MatrixCompletion/CutoffPolynomial.lean#L30) | Two theorems bound the failure probabilities at thresholds $1/16$ and $3/8$. The first bounds the operator on the ambient matrix space, which gives the bound on the tangent space. |
| Lemma 2.2. Finite polynomial certificate | [`recovery_of_cutoff_at_rate`](MatrixCompletion/FiniteCertificate.lean#L61) | The theorem proves strict nuclear-norm increase for each distinct feasible competitor. Its proof combines the residual and normal-component estimates. The paper also states a quantitative lower bound of half the nuclear norm of the normal component, which has no separate Lean statement here. |
| Lemma 3.1. Rectangular trace coefficient | [`cycle_sum_bound`](MatrixCompletion/DirectMomentTrace.lean#L84) · [`raw_contraction`](MatrixCompletion/DirectMomentTrace.lean#L104) | The first bounds the coefficient sum for any labeling that visits every block. The second packages the bound for the trace-moment proof, whose partition test only requires blocks of size at least two. |
| Lemma 3.2. Tangent trace coefficient | [`endpoint_cycle_contraction`](MatrixCompletion/DirectEndpoint.lean#L32) | Proves the degree-one partition bound with ambient dimension factor $n_1 n_2$. |
| Lemma A.1. Cycle of frame vectors | [`cycleFrame_bessel_trace_bound`](MatrixCompletion/CycleFrame.lean#L214) | For a word visiting all $h$ labels, bounds the summed trace by the frame dimension times $L^{t-h}$. |
| Lemma B.1. Removing one cumulant block | [`trace_moment_of_contractions`](MatrixCompletion/TerminalSingleRepeatTraceTransfer.lean#L67) | Bounds the weighted Bernoulli moment by the partition-contraction hypothesis. The expectation is a finite sum over masks. |
| Theorem D.1. Square minimax lower bound | [`square_minimax_lower_bound`](MatrixCompletion/MinimaxLowerBound.lean#L59) | For every randomized estimator, there is a fixed admissible matrix with failure probability at least $(1-e^{-\sqrt n/2})/2$ in the stated sampling range. |

## Short proof sketch

[Optimal Matrix Completion, short sketch (PDF)](paper/optimal-matrix-completion.pdf)

| Manuscript claim | Lean declaration | What Lean checks |
| --- | --- | --- |
| Theorem 1. Exact recovery | [`matrix_completion_information_limit`](MatrixCompletion/RecoveryTheorem.lean#L52) | Gives absolute positive constants $C$ and $c$ for the rectangular recovery bound. The public proof uses $C=2^{38}$ and $c=3$. |
| Lemma 1. Tail bound for one degree | [`fullPower_tail_at_rate`](MatrixCompletion/DirectMomentDegree.lean#L14) | Bounds the probability of exceeding $4^{-j}$ by $16^{-j}D^{-9}$ for $1\le j\le\log D$. Lean writes the positive degree as `q + 1`. |

## Scope

Both main results use independent Bernoulli sampling. The fixed-size sampling model is outside this formalization. The square asymptotic rate in the sketch and full paper follows from the two finite bounds and the expected sample count $n^2p$. The Lean declarations state the finite bounds. [Statement and assumptions](docs/STATEMENT.md)

The separate fixed-pair calculation in Appendix D has a Lean audit for the $4\times4$ counterexample. The extension to every $n\ge3$ is proved in the paper only. [`CandesTaoFixedPair.counterexample`](audit/fixed-pair/CandesTaoFixedPair.lean#L158)
