# Original simulation sources and data

Run `python3 reproduce.py --suite full` **from the repository root** for a complete rerun that preserves these archived files. The driver handles the original scripts' `sim1_out/` and `sim2_out/` paths and derives `sim2_required_horizon.csv`.

The data dictionary is in `../docs/DATA_DICTIONARY.md`. `verification_record.json` is a historical core verification record from the supplied ZIP. Later check records are `../docs/validation_results.json` (October 2026, version 14) and `../docs/validation_results_v17.json` (December 2026); `../docs/VALIDATION.md` describes them.

Read `../docs/KNOWN_LIMITATIONS.md` before treating the newer demonstrations as evidence of global soundness or mathematical equivalence. Changes to these sources are listed in `../CHANGELOG.md`; in version 17 the only change is the seed of the coin-flip checker of Simulation 1 and the two tables regenerated with it.
