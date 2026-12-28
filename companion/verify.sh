#!/usr/bin/env bash
# Run from a complete project checkout with pinned dependencies available.
set -euo pipefail
cd "$(dirname "$0")/.."
PYTHON="${PYTHON:-python3}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
(
    cd paper
    for base in main geometry
    do
        latexmk -norc -pdf -halt-on-error "$base.tex"
        if grep -E 'Warning:|Warning--|Overfull|Underfull|Missing character' "$base.log" "$base.blg"
        then
            echo "Inspect the TeX or bibliography diagnostics above." >&2
            exit 1
        fi
    done
)
"$PYTHON" -B companion/build.py
(
    cd lean
    lake build
    lake env lean -DautoImplicit=false ../output/finite-orders/Orders.lean
    lake env lean -DautoImplicit=false ../output/geometry/Geometry.lean
    lake env lean Checks/Readers.lean
    lake env lean Checks/Examples.lean
    lake env lean Checks/Duality.lean
    lake env lean Checks/Guide.lean
    lake env lean Checks/Audit.lean
    lake env lean --run Checks/Replay.lean
)
"$PYTHON" -B companion/check.py
"$PYTHON" -B checks/check_hasse.py
"$PYTHON" -B checks/check_binary.py
