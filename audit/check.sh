#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
lake build
lake env lean MatrixCompletion/ProofAudit.lean
lake env lean --run scripts/Replay.lean

lake env bash -s <<'LEAN_AUDITS'
set -euo pipefail
artifact="$PWD/.lake/paper-audits"
mkdir -p "$artifact"
export LEAN_PATH="$artifact${LEAN_PATH:+:$LEAN_PATH}"
for source in recovery/{PaperStatement,ReleasedStatement,SpectralBridge,StatementBridge} \
              minimax/{PaperMinimax,MinimaxBridge} fixed-pair/CandesTaoFixedPair; do
  # Compile from the source directory to retain the original Lean module name.
  (cd "audit/${source%/*}" && lean -o "$artifact/${source##*/}.olean" "${source##*/}.lean")
done
lean --run audit/ReplayAudits.lean
LEAN_AUDITS
