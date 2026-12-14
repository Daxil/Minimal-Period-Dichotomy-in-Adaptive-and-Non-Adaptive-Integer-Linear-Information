# Standalone formalization (Lean 4.36.0)

The first build requires elan, Git, Python 3, and access to the Mathlib repositories and cache. Run the following commands from this directory.

```bash
lake exe cache get
lake build
lake env lean AxiomAudit.lean > axiom-replay.log
python3 audit_axioms.py AxiomAudit.lean axiom-replay.log
lake env leanchecker -v Audit
lake env leanchecker -v Residue
```

For reproducible builds, use the nine dependency revisions pinned in `lake-manifest.json`, including Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Running `lake update` can change those revisions. The `results/` directory contains the build, axiom audit, and replay logs. The recorded build ran in a separate directory with the pinned packages already cached. A first-time download on a clean external host has yet to be verified.

The files `formal_proofs/Audit.lean` and `formal_proofs/Residue.lean` were copied byte for byte from the saved session dated December 14, 2026. `AxiomAudit.lean` lists 21 declarations by their fully qualified names. `Cube.dichotomy` covers the integer cube, and `Gap.doubling` uses a separate model with two distinct queries. `Residue.lean` establishes the periods of explicit residue functions. See the [declaration links in the root README](../README.md#reproduction).
