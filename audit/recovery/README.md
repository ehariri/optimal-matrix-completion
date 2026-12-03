# Independent statement audit

The original audit used an earlier, 2,839-line version of the recovery proof.
A fresh agent received the mathematical statement and definitions
from Section 1 of the full paper. It wrote [PaperStatement.lean](PaperStatement.lean)
using Mathlib alone. The frozen file has SHA-256 `538d385cf0d0296ffc26a8fe29bb46826016757c075f22085c6055cd272fae77`.

The recovery proof at the explicit constants is named `recovery_at_release_constants`.
The public existential theorem packages that proof with \(C=274877906944\) and
\(c=3\). A syntactic check of its compiled body verifies the witnesses and the
proof it uses. Lean then checks the same proof against the audit statement with
\(C=2^{38}\) and \(c=3\). [Released statement check](ReleasedStatement.lean)

[SpectralBridge.lean](SpectralBridge.lean) constructs a compact SVD from the
eigenbasis of \(X^{\mathsf T}X\) and proves equality of the two nuclear norms
for all real rectangular matrices, including rank zero.
[StatementBridge.lean](StatementBridge.lean) checks the rank and incoherence
hypotheses, identifies the feasible sets and unique minimizers, and reindexes
the probabilities between finite sets and Boolean masks with equal mass for
each outcome. It proves the equivalence of the two claims and proves
`IndependentAudit.paper_theorem` at the independent claim's type.

From the repository root, install the pinned toolchain and download the Mathlib
cache if needed. Run `bash audit/check.sh` to build and replay the release, both independent statement audits, and the fixed-pair example. The final
theorem's axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`.
