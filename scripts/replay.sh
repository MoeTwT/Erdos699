#!/usr/bin/env bash
# Optional second pass. Isolate each module because Lean 4.36's all-modules
# leanchecker invocation can crash between modules during name lookup.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lake build
lake env bash -euc '
  count=0
  for source in Erdos699/*.lean; do
    module="${source%.lean}"
    leanchecker -v "${module//\//.}"
    count=$((count + 1))
  done
  echo "Kernel replay finished for $count source modules."
'
