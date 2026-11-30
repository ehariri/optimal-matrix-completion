# File index

The 50 proof modules below appear in dependency order. Their 3,373 lines and the 47-line axiom audit give 3,420 lines under `MatrixCompletion/` at tag `v1.0.0`. The last column counts declarations written in the source, including instances. [Verification record](VERIFICATION.md)

[`MatrixCompletion.lean`](../MatrixCompletion.lean) exports the rectangular recovery theorem and the square minimax lower bound, and [`ProofAudit.lean`](../MatrixCompletion/ProofAudit.lean) checks the recovery statement and the axiom dependencies of both proofs. The [proof map](PROOF_MAP.md) explains how the two trace estimates imply recovery.

| # | File | Description | Lines | Source declarations |
| ---: | --- | --- | ---: | ---: |
| 1 | [`Foundations`](../MatrixCompletion/Foundations.lean) | Exact matrix completion under independent entry sampling | 342 | 51 |
| 2 | [`RankOne`](../MatrixCompletion/RankOne.lean) | Rank-one operators for individual projected entries | 49 | 9 |
| 3 | [`RecoveryBounds`](../MatrixCompletion/RecoveryBounds.lean) | Probability of recovery when every entry is sampled | 22 | 1 |
| 4 | [`LocalIsometry`](../MatrixCompletion/LocalIsometry.lean) | From the centered sampling sum to a bound on the tangent error | 35 | 3 |
| 5 | [`ReferenceDrift`](../MatrixCompletion/ReferenceDrift.lean) | Leverage, operator norms and the perpendicular projection | 48 | 5 |
| 6 | [`SparseFluctuations`](../MatrixCompletion/SparseFluctuations.lean) | Bounding operator norm by Frobenius energy | 18 | 1 |
| 7 | [`InverseEntryJumps`](../MatrixCompletion/InverseEntryJumps.lean) | Finite polynomial iterates on the tangent space | 35 | 3 |
| 8 | [`DegreeTwoEntries`](../MatrixCompletion/DegreeTwoEntries.lean) | Signed draws and the entry kernel of the normal operator | 30 | 3 |
| 9 | [`PolynomialDrift`](../MatrixCompletion/PolynomialDrift.lean) | Off-tangent component of the finite polynomial certificate | 15 | 1 |
| 10 | [`RecordedFiberEnergy`](../MatrixCompletion/RecordedFiberEnergy.lean) | Entry formula for the tangent projection in terms of the two frame Gram matrices | 36 | 3 |
| 11 | [`RowMajorBiasEnergy`](../MatrixCompletion/RowMajorBiasEnergy.lean) | Symmetry of the frame Gram matrix | 18 | 1 |
| 12 | [`TerminalDiagonal`](../MatrixCompletion/TerminalDiagonal.lean) | The off-tangent output of the centered sampling operator | 18 | 1 |
| 13 | [`TerminalMoments`](../MatrixCompletion/TerminalMoments.lean) | Bernoulli moment rules for paths on one terminal mask | 29 | 2 |
| 14 | [`TerminalSingleRepeatCumulant`](../MatrixCompletion/TerminalSingleRepeatCumulant.lean) | Cumulants of the centered Bernoulli draw for physical trace contractions | 65 | 5 |
| 15 | [`TerminalSingleRepeatTracePartitions`](../MatrixCompletion/TerminalSingleRepeatTracePartitions.lean) | Distinguished-position recurrence for a product of shared Bernoulli draws | 59 | 4 |
| 16 | [`TerminalSingleRepeatTraceCount`](../MatrixCompletion/TerminalSingleRepeatTraceCount.lean) | Sum over the possible partners in one cumulant block | 43 | 1 |
| 17 | [`TerminalSingleRepeatTraceTransfer`](../MatrixCompletion/TerminalSingleRepeatTraceTransfer.lean) | Signed trace-moment bound by recursive removal of one block | 84 | 3 |
| 18 | [`TerminalFiveJumps`](../MatrixCompletion/TerminalFiveJumps.lean) | The centered terminal sampling operator on the tangent space | 17 | 1 |
| 19 | [`DirectThreeInner`](../MatrixCompletion/DirectThreeInner.lean) | Signed path expansion of the terminal tangent error | 39 | 3 |
| 20 | [`DirectMixedAdjacentKernel`](../MatrixCompletion/DirectMixedAdjacentKernel.lean) | Three-term expansion of the tangent kernel in the two frame coordinates | 24 | 5 |
| 21 | [`TerminalSingleRepeatTraceMatrix`](../MatrixCompletion/TerminalSingleRepeatTraceMatrix.lean) | Rectangular chaos moments from the deterministic partition contractions | 54 | 5 |
| 22 | [`TerminalSingleRepeatTraceReveal`](../MatrixCompletion/TerminalSingleRepeatTraceReveal.lean) | Trace contraction bound for partitions without singleton blocks | 17 | 1 |
| 23 | [`TerminalSingleRepeatTraceClasses`](../MatrixCompletion/TerminalSingleRepeatTraceClasses.lean) | Assigning a free site to each block of a trace partition | 41 | 3 |
| 24 | [`TerminalSingleRepeatTraceScale`](../MatrixCompletion/TerminalSingleRepeatTraceScale.lean) | Dyadic trace order at the original single-log sampling scale | 58 | 2 |
| 25 | [`TerminalHalfCollisionRemainder`](../MatrixCompletion/TerminalHalfCollisionRemainder.lean) | Terminal output as the perpendicular projection of centered draws | 22 | 1 |
| 26 | [`TerminalRegisterTensor`](../MatrixCompletion/TerminalRegisterTensor.lean) | Squared operator bounds for a finite matrix and its transpose | 39 | 2 |
| 27 | [`TerminalRegisterAxisWalk`](../MatrixCompletion/TerminalRegisterAxisWalk.lean) | Coordinate identifications on a physical frame axis | 17 | 2 |
| 28 | [`BernoulliTails`](../MatrixCompletion/BernoulliTails.lean) | Markov’s inequality and the union bound on Bernoulli masks | 37 | 2 |
| 29 | [`DirectMomentGeometry`](../MatrixCompletion/DirectMomentGeometry.lean) | Dimension and leverage estimates at the public sampling rate | 57 | 1 |
| 30 | [`DirectMomentRegroup`](../MatrixCompletion/DirectMomentRegroup.lean) | Assigning one entry to each partition block in the full trace | 52 | 5 |
| 31 | [`DirectMomentWord`](../MatrixCompletion/DirectMomentWord.lean) | The physical degree as a single original-mask matrix polynomial | 44 | 4 |
| 32 | [`FiniteCertificate`](../MatrixCompletion/FiniteCertificate.lean) | Unique recovery from the finite polynomial and its tangent residual | 122 | 5 |
| 33 | [`TerminalCollisionOperatorAxisWalk`](../MatrixCompletion/TerminalCollisionOperatorAxisWalk.lean) | Frame rows and removal of identity edges along a physical axis | 49 | 5 |
| 34 | [`TerminalProperHiddenAxisExpansion`](../MatrixCompletion/TerminalProperHiddenAxisExpansion.lean) | Simultaneous row and column path expansion of the tangent kernel | 59 | 7 |
| 35 | [`EvenWord`](../MatrixCompletion/EvenWord.lean) | Alternating rectangular outer products and their rank-space cycle | 124 | 16 |
| 36 | [`CycleFrame`](../MatrixCompletion/CycleFrame.lean) | First, interior and last visits on one fixed register space | 257 | 25 |
| 37 | [`DirectEndpoint`](../MatrixCompletion/DirectEndpoint.lean) | Trace contraction for projected matrix units using Bessel’s inequality | 61 | 3 |
| 38 | [`EndpointMoment`](../MatrixCompletion/EndpointMoment.lean) | Endpoint concentration for the tangent sampling operator by its trace moments | 47 | 1 |
| 39 | [`EvenRoot`](../MatrixCompletion/EvenRoot.lean) | Coordinate-vector specialization of the alternating outer-product identity | 43 | 4 |
| 40 | [`EvenExpansion`](../MatrixCompletion/EvenExpansion.lean) | Summation over the row and column classes of a full trace | 153 | 24 |
| 41 | [`EvenCount`](../MatrixCompletion/EvenCount.lean) | Coordinate-class bound from connectivity of the augmented incidence graph | 133 | 6 |
| 42 | [`DirectMomentTrace`](../MatrixCompletion/DirectMomentTrace.lean) | Whole polynomial trace contraction at the rectangular recovery bound | 125 | 8 |
| 43 | [`DirectMomentDegree`](../MatrixCompletion/DirectMomentDegree.lean) | Markov bound for each projected degree on the original mask | 52 | 1 |
| 44 | [`CutoffPolynomial`](../MatrixCompletion/CutoffPolynomial.lean) | Geometric union bound over the degrees of the finite certificate | 58 | 3 |
| 45 | [`RecoveryTheorem`](../MatrixCompletion/RecoveryTheorem.lean) | Exact nuclear-norm recovery at the single-log sampling rate | 49 | 1 |
| 46 | [`MinimaxFrame`](../MatrixCompletion/MinimaxFrame.lean) | Sparse equal-leverage frame in every dimension with (n ≥ 4r) | 170 | 6 |
| 47 | [`MinimaxConstruction`](../MatrixCompletion/MinimaxConstruction.lean) | Rank-`r` hard input and its sparse rows | 117 | 4 |
| 48 | [`MinimaxSampling`](../MatrixCompletion/MinimaxSampling.lean) | Exact probability of missing at least one row support | 103 | 7 |
| 49 | [`MinimaxSigns`](../MatrixCompletion/MinimaxSigns.lean) | Pairing sign choices against a randomized decoder | 115 | 10 |
| 50 | [`MinimaxLowerBound`](../MatrixCompletion/MinimaxLowerBound.lean) | Finite minimax risk at the logarithmic sampling threshold | 72 | 2 |
| | **Total** | | **3,373** | **272** |
