#!/usr/bin/env bash
# Regression tests of the JavaScript algorithms of the interactive examples (docs/assets), see tests/README.md.
# Usage: ./scripts/test-js.sh [SEED] [COUNT]
# Uses Node (>= 18) if available, as in CI; otherwise JavaScriptCore (stock macOS) through tests/run-jsc.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
SEED=${1:-${MWSS_TEST_SEED:-20261206}}
COUNT=${2:-300}
if command -v node >/dev/null 2>&1; then
  exec node tests/run-tests.js --seed "$SEED" --n "$COUNT"
else
  echo "node not found; running the tests with JavaScriptCore" >&2
  exec ./tests/run-jsc.sh "$SEED" "$COUNT"
fi
