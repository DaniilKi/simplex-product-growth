#!/bin/bash
# Replays every Python check of the hardening pass for paper 08 (one script at a time, no Lean).  ~2 minutes in total.
set -e
cd "$(dirname "$0")"
P="python -X utf8"
$P thm1_checks.py | tail -1
$P arb_decimals.py | tail -1
$P sharp_kappa_table.py 330 | tail -1
$P floor_ceil_rule.py 330 | tail -1
$P floor_ceil_proof_steps.py | tail -1
$P thm3prime_precheck.py | tail -1
$P w8_precheck.py | tail -1
$P rebuild_bruteforce.py 56 | tail -1
$P rebuild_knapsack.py 330 | tail -1
# the repository's scripts (rerun, read-only)
S=../scripts
$P $S/check_stability.py | tail -1
$P $S/residue_table.py | tail -1
$P $S/check_simplex_fixed_dimension.py | tail -1
echo "ALL PASS"
