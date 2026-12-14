# Reproducible checks

Use CPython 3.13 and the versions pinned in `requirements.txt`. Run the following commands from this directory.

```bash
python3.13 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python scripts/period_checks.py > period-replay.json
diff -u results/period-checks.json period-replay.json
.venv/bin/python -m unittest discover -s tests -v
.venv/bin/python scripts/extensions.py
.venv/bin/python scripts/affine.py
.venv/bin/python scripts/historical_audit.py
```

The independent implementations enumerate static protocols, apply dynamic programming to reachable tree states with early stopping, enumerate compatible tables of input pairs exactly, and use mixed-integer linear programming (MILP) to solve for the endpoints jointly. The MILP solutions are checked again using exact integer arithmetic, and their optimal values are compared with the exact finite methods on the test instances. The `affine.py` script computes indices separately using Hermite normal form. The experiments use no user data or machine learning components.

The checks cover 32 instances compared across dynamic programming, pair enumeration, and MILP, plus 64 finite-radius inequalities. They include four values of $k$ for the sharpness example, 28 pairs $(t,R)$ for each of two families, an equal-period example, and several edge cases. The result tables report $W_s$ and $W_a$ at the tested radii. The proof establishes the least periods in the general theorem. The `affine.py` script checks index formulas at selected values of $k$ from $1$ to $10^{10}$.
