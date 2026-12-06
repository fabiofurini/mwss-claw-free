#!/usr/bin/env bash
# JavaScriptCore wrapper of the regression tests (for machines without Node, e.g. a stock macOS).
# Usage: ./tests/run-jsc.sh [SEED] [COUNT]      (defaults: seed 20261206, 300 weightings per example)
# Same engine files, same order and same tests as tests/run-tests.js. Exit code nonzero on any failure.
set -euo pipefail
cd "$(dirname "$0")/.."
JSC=${JSC:-/System/Library/Frameworks/JavaScriptCore.framework/Versions/A/Helpers/jsc}
if [ ! -x "$JSC" ]; then JSC=$(command -v jsc || true); fi
if [ -z "$JSC" ] || [ ! -x "$JSC" ]; then echo "jsc not found (set JSC=/path/to/jsc), or use: node tests/run-tests.js" >&2; exit 2; fi
SEED=${1:-${MWSS_TEST_SEED:-20261206}}
COUNT=${2:-300}
[[ "$SEED" =~ ^[0-9]+$ && "$COUNT" =~ ^[0-9]+$ ]] || { echo "usage: $0 [SEED] [COUNT]" >&2; exit 2; }
ROOT=$(pwd)
# jsc exits with code 0 after quit(n), but nonzero after an uncaught exception: a failure throws.
"$JSC" -e "
var window = this;
load('$ROOT/docs/assets/mwss-algorithms.js');
load('$ROOT/docs/assets/data-example1.js');
load('$ROOT/docs/assets/trie-engine.js');
load('$ROOT/docs/assets/general-engine.js');
load('$ROOT/tests/tests-core.js');
var res = MWSSTests.runAll({MWSS: window.MWSS, TrieEngine: window.TrieEngine, GeneralEngine: window.GeneralEngine},
  {seed: $SEED, n: $COUNT, log: print});
if (res.failed) throw new Error(res.failed + ' check(s) failed');
"
