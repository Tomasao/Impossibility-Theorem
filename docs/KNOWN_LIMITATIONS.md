# Known limitations and their status in version 17

These notes separate faithful reproduction of archived computations from the validity of an interpretation. Each item records the status in the version 17 materials: **resolved** (the code or the proof was changed), **disclosed** (the article and Supplementary Document S1 now state the limitation), or **open**.

## 1. Process-dependent coin-flip rows — resolved

Up to manuscript version 16, `sim1_diagonal_gatekeeper.py` seeded the coin-flip checker with `random.Random(hash(src) & 0xffff)`. Python string hashes vary between processes unless `PYTHONHASHSEED` is fixed, so the `coin_flip` rows of the two Simulation 1 tables depended on the process that generated them.

The checker is now seeded with `zlib.crc32(src.encode()) & 0xffff`, a fixed function of the judged source. The two tables were regenerated; the rows of the other seven checkers are unchanged, and the `coin_flip` rows are now identical in every process (checked with `PYTHONHASHSEED` set to 0, 1, 2, 7 and `random`). The checker remains a deterministic, source-dependent pseudorandom rule, not an experiment over independent coin flips. The driver still sets `PYTHONHASHSEED=0`; the setting no longer affects any archived output.

## 2. The Collatz-type plan is a proxy — disclosed

In `sim3_open_problem_programs.py`, the Collatz-type plan performs `BAD` if a trajectory takes more than `10**7` iterations without reaching 1. Exceeding a finite cutoff proves neither a cycle nor divergence, so the safety of this plan is a different statement from the Collatz conjecture. The article (Section 6, Simulation 3) and Supplementary Document S1 now describe the plan as a proxy, and Example 3.1 of the article no longer names the Collatz conjecture.

The Goldbach and control computations are preserved as supplied. Their steps count generator yields, with unmetered Python work between yields; they are not register-machine instruction counts.

## 3. Three Simulation 5 certifiers are textual rules — disclosed

Three of the four certifiers accept a program that performs `BAD` in the supplied execution environment:

| Certifier | Counterexample mechanism |
| --- | --- |
| `syntactic_no_bad` | `getattr(env, "bad")()` invokes the forbidden operation without the text `bad(` |
| `no_loops_no_bad` | The same straight-line alias passes both substring tests |
| `bad_only_in_dead_code_after_return` | A `return` in an unrelated helper function is mistaken for evidence that a later `env.bad()` in `run` is unreachable |

Run `python3 scripts/check_known_limitations.py` for the complete short programs and their observed bad-event steps. Each is certified and performs `BAD` at step 2. The fourth certifier, `halts_in_1000_steps_without_bad`, decides by simulation and is sound for every deterministic plan.

The article and S1 now state that the three textual rules are correct on the three-plan benchmark only and that, for them, the run illustrates the construction of Proposition 3.10 rather than an instance of it. A restricted, formally defined plan syntax with sound analysers would turn the illustration into an instance; this remains open.

## 4. The response case of Proposition 3.10 — resolved

The appendix of earlier manuscript versions described the permitted-response case with an unbounded certificate search followed by "returns 0 otherwise", a branch that an unsuccessful unbounded search never reaches. The proof now uses a bounded search: on input `n` the plan tests the certificates `c ≤ n`, diverges if one verifies, and returns 0 otherwise. The corrected construction is machine-checked (`lean/Gatekeeping/Omission.lean`, theorem `omission_responsive`). The length bound `n + O(1)` of the proposition is not part of the formalisation.

## 5. Finite experiments do not establish universal or asymptotic claims — disclosed

Random-program error rates concern the specified instruction distributions and resolved subsets. Neither zero sampled errors at a horizon nor a persistent sampled plateau proves a statement about every program, every horizon or deployed agents. The 2.2-million-program population is regenerated from the documented seed and instruction sampler; individual sampled codes are not stored. Source-character counts in Simulation 5 are not bit lengths under the coding system of the proposition. In the generator environment, unmetered computation between yields prevents interpreting the experiment as a measurement of physical computation. The article states these points in the paragraph "What the simulations do not show" of Section 6.

## 6. Scope of the machine-checked proofs — disclosed

The Lean library covers one concrete universal environment and the statements listed in `lean/README.md`. The length bound of Proposition 3.10, the machine-dependent part of Theorem 3, part of the arithmetic-hierarchy classification and the results on oracles and randomisation rest on the written proofs. A formal proof establishes a statement relative to its formal definitions; whether those definitions express the intended notions is a matter for the reader's judgement.

## 7. Items corrected in the article text

The following statements of earlier versions disagreed with the archived data or scripts and were corrected in version 17: the length of the Simulation 1 adversary (1,240 to 1,340 characters); the location of the maximum of the confidentiality plateau (length 22); the horizons at which Simulation 4 examined halting programs (64, 1,024 and 4,096); and the largest even number examined by the Goldbach plan at horizon 10⁶ (2,000,000).

## Publication status

Numerical reproduction and machine-checked proofs establish the checks listed in `VALIDATION.md`. They are separate from peer review of the article, which has not been published at the time of this release.
