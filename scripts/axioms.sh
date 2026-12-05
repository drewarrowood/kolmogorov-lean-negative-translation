#!/usr/bin/env bash
# Regenerate AXIOMS.md. Prefer `lake exe axioms`; this wrapper is the same check.
set -euo pipefail
cd "$(dirname "$0")/.."
lake exe axioms
