# Changelog

Releases are numbered after the manuscript version that they accompany.

## Version 17 (December 2026)

### Added

- `lean/`: a Lean 4 library (Lean 4.37.0, Mathlib v4.37.0; 11 modules, 2,461 lines) with machine-checked proofs of Theorems 1, 2 and 4, Lemmas 2.2 and 2.3, Propositions 3.2, A.1, A.3, D.1 and E.1, Corollaries 3.3, 3.7 and 3.9, and of parts of Proposition 3.10, Theorem 3, Proposition B.1 and Proposition F.1. `Audit.lean` prints the axioms behind 46 theorems; `axioms.txt` archives its output. `lean/README.md` maps the statements of the article to the declarations.
- `MANIFEST_SHA256.json`, which the reproduction driver requires and which was absent from the uploaded repository, and `scripts/update_manifest.py --init` to rebuild it.
- `docs/VALIDATION.md` and `docs/validation_results_v17.json`: checks performed for this release.
- `.github/workflows/ci.yml`: builds the Lean library, runs the axiom audit and runs the archive and core reproduction suites.
- `.gitignore`, `CHANGELOG.md`.
- `tables/reference/tab_lean.tex` and `tab_S1finite.tex`.

### Changed

- `reproducibility/sim1_diagonal_gatekeeper.py`: the coin-flip checker is seeded with `zlib.crc32` of the judged source instead of the built-in `hash`, whose value varies between Python processes. `sim1_adversary_results.csv` and `sim1_benign_benchmark.csv` were regenerated; only the `coin_flip` rows and the wall-clock columns differ from the previous archive.
- `supplementary/S1_protocol.tex` and its PDF: new Table S2 (simple checkable sets on all finite-state models, formerly panel A of Table G.1 of the article); the tables of short programs, sampled programs and Simulation 2 are now S3, S4 and S5; the protocol parameters of the former Appendix G were moved here; the descriptions of Simulations 1, 3 and 5 state the seed of the coin flip, the proxy character of the Collatz-type plan and the scope of the textual certifiers.
- `scripts/export_tables.py`: exports are named `table_S2.csv` to `table_S5.csv`, after the supplementary tables. `tables/generated/` was regenerated.
- `figures/fig2_evidence.tex` and `.pdf`: British spelling of one label ("behaviour"), as in the article.
- `figures/build_fig1_data.py`, `build_fig3_data.py`: raw docstrings, which removes a `SyntaxWarning` under Python 3.12 and later. Header comments of `build_fig4.py`, `fig1_concept.tex` and `fig3_selfreference.tex` no longer name a manuscript version. The code of these five files is unchanged.
- `tables/reference/`: fragments and bibliography regenerated from the version 17 sources.
- Documentation updated: `README.md`, `REPRODUCIBILITY.md`, `CITATION.cff`, `docs/RESULTS_MAP.md`, `docs/DATA_DICTIONARY.md`, `docs/KNOWN_LIMITATIONS.md`, `docs/data_inventory.json`, `PROVENANCE.json`.

### Removed

- `tables/reference/tab_experiments.tex` and the exports `table_G1_A.csv`, `table_G1_B_and_S2.csv`, `table_G1_C_and_S3.csv`: Table G.1 no longer exists in the article.

### Unchanged

- Every other simulation script and every other data file is byte-identical to the version 14 snapshot. `PROVENANCE.json` lists the twelve files of that snapshot that changed, with both checksums and the reason for each change.

## Version 14 (October 2026)

- Initial upload: simulation scripts, archived data, figure sources, Supplementary Document S1, reproduction driver and documentation prepared from `Normative_Closure_Alignment_v14.zip`.
