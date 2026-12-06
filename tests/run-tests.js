#!/usr/bin/env node
// Node (>= 18) wrapper of the regression tests of the JavaScript algorithms of docs/ (see tests/README.md).
// Loads the engine files of docs/assets/ into a sandbox whose global object is also `window`, in the order of the
// pages, then runs tests/tests-core.js. Usage:
//   node tests/run-tests.js [--seed N] [--n COUNT]       (defaults: seed 20261206, 300 weightings per example)
// The seed can also be set with the environment variable MWSS_TEST_SEED. Exit code 1 on any failure.
'use strict';
const fs = require('fs'), path = require('path'), vm = require('vm');

const ROOT = path.resolve(__dirname, '..');
const ENGINE_FILES = ['docs/assets/mwss-algorithms.js', 'docs/assets/data-example1.js', 'docs/assets/trie-engine.js', 'docs/assets/general-engine.js'];

function arg(name) {
  const i = process.argv.indexOf(name);
  return i >= 0 && i + 1 < process.argv.length ? process.argv[i + 1] : undefined;
}
const seed = Number(arg('--seed') ?? process.env.MWSS_TEST_SEED ?? 20261206);
const n = Number(arg('--n') ?? 300);
if (!Number.isInteger(seed) || !Number.isInteger(n) || n < 1) { console.error('usage: node tests/run-tests.js [--seed N] [--n COUNT]'); process.exit(2); }

const sandbox = {};
sandbox.window = sandbox;
vm.createContext(sandbox);
for (const f of ENGINE_FILES) vm.runInContext(fs.readFileSync(path.join(ROOT, f), 'utf8'), sandbox, {filename: f});

const core = require('./tests-core.js');
const res = core.runAll({MWSS: sandbox.MWSS, TrieEngine: sandbox.TrieEngine, GeneralEngine: sandbox.GeneralEngine},
  {seed, n, log: s => console.log(s)});
process.exit(res.failed ? 1 : 0);
