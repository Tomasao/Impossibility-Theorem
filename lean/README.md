# Machine-checked proofs (Lean 4)

This directory contains a Lean 4 formalisation of the core results of

**No finite rulebook can certify every safe program: an impossibility theorem for gatekeeping AI agents**
(Tomás Pérez-Acle), described in Appendix G of the article.

A proof assistant checks every inference of a proof with a small trusted kernel. A statement that passes the check is correct relative to its formal definitions. The definitions are therefore the part to read first: they are in `Gatekeeping/Basic.lean` and `Gatekeeping/Model.lean`.

## Requirements and commands

- Lean `4.37.0` (pinned in `lean-toolchain`) and Mathlib `v4.37.0` (pinned in `lakefile.toml` and `lake-manifest.json`). The [elan](https://github.com/leanprover/elan) installer selects the toolchain automatically.
- An internet connection for the first build, which downloads Mathlib.

```bash
cd lean
lake exe cache get        # optional: download prebuilt Mathlib files instead of compiling them
lake build                # checks every proof of the library
lake env lean Audit.lean  # prints the axioms on which each main theorem depends
```

`lake build` ends with `Build completed successfully`. The output of the audit is archived in `axioms.txt`; a fresh run should reproduce it line for line. Every audited theorem depends on at most the three standard axioms of classical reasoning in Mathlib: `propext` (propositional extensionality), `Classical.choice` (the axiom of choice) and `Quot.sound` (quotient soundness). The identifier `sorryAx` would reveal an unfinished proof; the audit shows none, and the sources contain no `sorry`.

Without the Mathlib cache the first build compiles the part of Mathlib that the library imports (about 1,800 modules), which takes from several minutes to more than an hour depending on the machine. With the cache, the twelve modules of this library compile in well under a minute.

## The formal environment

The article assumes a universal programming environment (Section 2). The formalisation instantiates it with Mathlib's codes of partial recursive functions (`Nat.Partrec.Code`), an acceptable programming system in which the s-m-n property and Kleene's recursion theorem are theorems.

- A **plan** is a code `p`.
- The **run** of `p` on input `n` produces the events `e₀, e₁, …`, where `eᵢ` is the value of `p` on the pair `(n, i)`. The run falls silent at the first index at which this value is undefined, and it ends after a return event.
- **Events** are natural numbers: `bad = 0` (the forbidden operation), `pub a = 2a + 2` (publication of `a`) and `ret v = 2v + 1` (termination with the answer `v`).
- `Emits p n i e` states that the `i`-th event of the run of `p` on `n` is `e`. The sequence `Obs(p, n)` of Definition 3.4 is this partial function of `i`.
- The bounded predicates `B p t` and `A p n t` of Section 2.2 use step-bounded evaluation and are primitive recursive. The norms are `Safe`, `Confidential` and `Responsive`, defined as in equations (1)–(3).
- **Confirmable** sets are Mathlib's recursively enumerable predicates (`REPred`); **decidable** sets are its computable predicates (`ComputablePred`).
- A **finite observation pattern** is a finite list of entries "on input `n`, the `i`-th event is `e`"; a plan extends a pattern when it exhibits every listed event.

## Correspondence with the article

| Statement of the article | File | Declarations | Extent |
| --- | --- | --- | --- |
| Definition 2.1, Lemma 2.2 | `Basic.lean` | `Checkable`, `checkable_iff_re` | Complete |
| Lemma 2.3 | `Halting.lean` | `halts_re`, `halts_not_computable`, `not_halts_not_re` | Complete (from Mathlib) |
| Theorem 1 | `Asymmetry.lean`, `Infinitude.lean` | `asymmetry_of_confirmation`, `categories_infinite`, `safety_rulebooks`, `confidentiality_response_rulebooks` | Complete |
| Proposition 3.2 | `Rulebooks.lean` | `exactClosure_iff_computable` | Complete |
| Corollary 3.3 | `Rulebooks.lean` | `sound_pair_incomplete`, `sound_permissive_incomplete` | Complete |
| Definitions 3.4, 3.5 | `Model.lean`, `Characterization.lean` | `ObsEq`, `ObsLe`, `ObsInvariant`, `Pattern`, `Extends`, `FinObs` | Definitions |
| Lemma 3.6 | `Characterization.lean`, `Halting.lean` | `exists_realize`, `partrec_obsFn`, `exists_computable_code` | In the form used by the proofs |
| Theorem 2 | `Characterization.lean` | `confirmable_iff_patterns`, `upward_closed`, `exists_finite_below`, `checkable_iff_patterns` | Complete |
| Corollary 3.7 | `Asymmetry.lean` | `silent_side_not_re`, `obsInvariant_not_computable` | Complete |
| Corollary 3.8 | `Asymmetry.lean` | covered by `asymmetry_of_confirmation` | Statement only |
| Corollary 3.9 | `Basic.lean` | `infinite_omissions` | Complete |
| Proposition 3.10 | `Omission.lean` | `omission_safe`, `omission_confidential`, `omission_leaky`, `omission_responsive`, `omission_unresponsive` | Existence and membership of `q`; the length bound `n + O(1)` is excluded |
| Theorem 3(a) | `Budget.lean` | `safeWithin_computable`, `responsiveWithin_computable` | Safety and response |
| Theorem 3(b) | `Budget.lean` | `budget_diagonal` | Inference from the behaviour of `d_T` to the bound (7) |
| Theorem 4 | `Rulebooks.lean` | `total_admission_iff`, `partial_admission_iff`, `total_admission_all_iff`, `partial_admission_all_iff` | Complete |
| Proposition A.1 | `Definability.lean` | `complement_transfer`, `complement_transfer_both` | Complete |
| Proposition A.3 | `Definability.lean` | `abstract_existence` | Complete |
| Proposition B.1 | `Hierarchy.lean` | `unsafe_sigma1_complete`, `safe_pi1_hard`, `responsive_pi2_complete`, `confidential_pi2_hard`, `responsive_reduces_to_confidential` | Safety and response; hardness for confidentiality |
| Proposition D.1 | `Rulebooks.lean` | `exists_preimage_iff_homogeneous`, `computable_of_abstraction`, `re_of_abstraction` | Complete |
| Proposition E.1 | `Rulebooks.lean` | `tagged_inseparable` | Complete |
| Proposition F.1 | `Budget.lean` | `no_sound_horizon`, `no_sound_input_set` | First and third claims, in the formal environment |

Three points of contact between the written and the formal proofs deserve mention.

1. The replay constructions of Lemma 3.6(ii) are realised by a single partial recursive function, `obsFn`, which returns the `i`-th event of a given plan on a given input. Replaying, truncating or switching a plan amounts to composing this function with a test on a simulated machine.
2. In the response case of Proposition 3.10 the plan tests the certificates `c ≤ n` on input `n`. The bounded search always terminates, which the unbounded search of earlier manuscript versions did not guarantee.
3. The hardness of confidentiality in Proposition B.1 is proved directly for an arbitrary Π⁰₂ set (`pi2_reduces_to_confidential`); the reduction `p ↦ c_p` of the article is the special case of the response norm.

## Outside the formalisation

The following statements rest on the written proofs of the article alone:

- the length bound `n + O(1)` of Proposition 3.10, which concerns code size;
- the existence of the plans `d_T` of Theorem 3(b), its consequence (c), and Corollaries 4.1 and 4.2, which depend on a cost model for a concrete machine;
- bounded confidentiality in Theorem 3(a);
- Proposition 5.1 and Proposition A.2;
- the Π⁰₂ upper bound for confidentiality in Proposition B.1;
- Proposition B.2 and Lemma B.3 (oracles);
- Propositions E.2 and E.3 (randomisation);
- the second claim of Proposition F.1.

The formal results concern the environment described above. Their transfer to another universal environment follows the written proofs, which use only the three assumptions of Section 2 of the article.

## Files

| File | Lines | Content |
| --- | --- | --- |
| `Gatekeeping/Basic.lean` | 188 | Confirmable sets, checkable rulebooks, closure properties |
| `Gatekeeping/Rulebooks.lean` | 173 | Exact closure, admission separators, tagged domains, abstraction |
| `Gatekeeping/Definability.lean` | 112 | Two-language definability (Appendix A) |
| `Gatekeeping/Model.lean` | 414 | Plans, events, observation order, the three norms |
| `Gatekeeping/Halting.lean` | 75 | Halting problem, s-m-n templates, reductions |
| `Gatekeeping/Asymmetry.lean` | 400 | Theorem 1 and Corollary 3.7 |
| `Gatekeeping/Omission.lean` | 220 | Proposition 3.10 |
| `Gatekeeping/Characterization.lean` | 358 | Theorem 2 |
| `Gatekeeping/Budget.lean` | 148 | Theorem 3 (parts) and Proposition F.1 (parts) |
| `Gatekeeping/Infinitude.lean` | 118 | Infinitude of the six categories |
| `Gatekeeping/Hierarchy.lean` | 255 | Proposition B.1 (parts) |
| `Gatekeeping.lean` | 23 | Root module |
| `Audit.lean` | 62 | Axiom audit of 46 theorems |
| `axioms.txt` | 46 | Archived output of the audit |

## Provenance

The Lean sources were drafted with the assistance of an AI system (Anthropic Claude, model Claude Fable 5.2) in December 2026 and are released under the licence of this repository. Their correctness is established by the Lean kernel and is independent of how the proofs were found. What the kernel cannot establish is that the formal definitions express the intended notions; readers are invited to compare `Basic.lean` and `Model.lean` with Section 2 of the article.
