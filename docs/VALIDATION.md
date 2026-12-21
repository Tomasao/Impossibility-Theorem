# Validation record

This file lists the checks performed on the materials of this repository and their outcome. Machine-readable records are `validation_results_v17.json` (this release) and `validation_results.json` (version 14, October 2026). Numerical reproduction, machine-checked proof and scientific validity are separate matters; see `KNOWN_LIMITATIONS.md`.

## Version 17 — 17 December 2026

Environment: Linux x86_64, two CPU cores; Python 3.13.18 with NumPy 2.5.3, pandas 3.0.5 and Matplotlib 3.11.2; Lean 4.37.0 with Mathlib v4.37.0; TeX Live 2023 (pdfTeX 1.40.25).

### Machine-checked proofs

| Check | Outcome |
| --- | --- |
| `lake build` in `lean/` | Completed successfully (1,805 build jobs, of which 12 are the modules of this library; no warning) |
| Rebuild from a fresh copy of the sources against the pinned Mathlib | All 12 modules rebuilt; same outcome |
| Search of the sources for `sorry` and for user-declared axioms | None found |
| `lake env lean Audit.lean` | 46 theorems audited: 44 depend on `propext`, `Classical.choice` and `Quot.sound`; one on `propext` and `Quot.sound`; one on no axiom. Output archived in `lean/axioms.txt` |
| Negative control | The checker rejects a deliberately false statement |

The statements covered, and those left to the written proofs, are listed in `lean/README.md`.

### Simulations (`python3 reproduce.py --suite full --plots`)

Status reported by the driver: `completed`. Every one of the 25 comparisons with the archive matched. The full suite was run on the scripts and data of this release before its documentation files were completed (integrity check over the 113 files then listed). After the last documentation change, the `archive` and `core` suites were run again on the final package, whose manifest lists 120 files; both reported `completed`, with all 12 comparisons of the core suite matched.

| Stage | Elapsed (s) | Comparison with the archive |
| --- | --- | --- |
| Core finite models and designed banks (`base`) | 0.6 | 11 data files byte-identical |
| Exhaustive extensions | 77.7 | 3 files byte-identical |
| Sampled programs | 13.2 | 2 files byte-identical |
| Simulation 1 | 0.5 | All fields other than wall-clock times identical, `coin_flip` rows included |
| Simulation 2 (2.2 million programs) | 93.5 | 2 files byte-identical |
| Simulation 3 | 75.4 | All fields other than wall-clock time identical |
| Simulation 4 | 63.0 | Byte-identical |
| Simulation 5 | 0.3 | Byte-identical |
| First-violation percentiles (`scripts/derive_horizons.py`) | — | Byte-identical |
| Figure 4 (`figures/build_fig4.py`) | 3.3 | `fig4_numbers.json` identical; panel titles checked against the data; no overlapping text |

Further checks:

- The `coin_flip` rows of Simulation 1 are identical with `PYTHONHASHSEED` set to 0, 1, 2, 7 and `random`.
- `scripts/check_known_limitations.py` reproduces the three counterexamples to the textual certifiers of Simulation 5 (each certified program performs `BAD` at step 2).
- The regenerated exports `tables/generated/table_S2.csv` to `table_S5.csv` have the same content as the exports of the version 14 snapshot under their former names.
- The data blocks of Figures 1 and 3 are regenerated without change from the archived tables; Figures 1, 3 and 4, rebuilt and rendered at 150 dpi, show no pixel that differs from the archived PDFs by more than a quarter of the grey scale; Figure 2 differs only in the respelt axis label.

### LaTeX sources

| Document | Outcome |
| --- | --- |
| Article (compiled from its own source package) | 38 pages; no error, no warning, no undefined reference |
| Supplementary Document S1 | 9 pages; no error, no warning |
| `figures/fig1_concept.tex`, `fig2_evidence.tex`, `fig3_selfreference.tex` | Compiled without error |
| `reproducibility/figures/finite_models.tex`, `bounded_observation.tex`, `experiments.tex` | Regenerated identically by the scripts and compiled without error |
| `tables/generated/numerical_tables.tex` | Compiled without error (6 pages) |

### Workflow on GitHub (21 December 2026)

The workflow `.github/workflows/ci.yml` ran on GitHub for the first time on commit `b4af2df` of pull request #1, once for the push and once for the pull request. Every step of both runs succeeded.

| Job | Steps | Outcome |
| --- | --- | --- |
| Lean proofs | Mathlib cache; `lake build`; axiom audit compared with `lean/axioms.txt` | Succeeded |
| Archive and core reproduction | `archive` and `core` suites; `scripts/check_known_limitations.py`; manifest check | Succeeded |

At that commit the manifest check reported its findings and always exited with status 0, as a review of the pull request pointed out. From the next commit, `scripts/update_manifest.py` exits with status 1 when a listed file has changed or a package file is unlisted, so that the last step of the second job fails in those cases.

### Checks left to the maintainer

- `reproduce.py --tex` was replaced here by compiling each TeX source separately; the option itself was exercised in October 2026 only.
- The scripts `verify_reproduction.py`, `verify_extensions.py` and `verify_sampled.py`, which rerun their populations twice, were last run in October 2026.
- `requirements-figures.txt` pins the plotting versions tested in October 2026 (NumPy 2.0.2, pandas 2.3.3, Matplotlib 3.9.4). The newer versions listed above gave the same numerical metadata for Figure 4.

## Version 14 — 21 October 2026

The earlier record, `validation_results.json`, documents the preparation of the repository from `Normative_Closure_Alignment_v14.zip` on macOS (Python 3.9.6, TeX Live 2026): runs of every original entry point, the two-run verifier of the core data, the full driver, the complete artifact build with `--plots --tex`, a visual review of seven figures, and the counterexamples to three certifiers. At that time the `coin_flip` rows of Simulation 1 were recorded as a documented difference; version 17 removes that difference.
