/-
Axiom audit. Run with `lake env lean Audit.lean`.

Every theorem listed here must depend only on the three standard axioms of Lean 4 with Mathlib:
`propext`, `Classical.choice` and `Quot.sound`. An occurrence of `sorryAx` would reveal an
incomplete proof.
-/
import Gatekeeping

open Gatekeeping

-- Section 2
#print axioms checkable_iff_re                      -- Lemma 2.2
#print axioms halts_re                              -- Lemma 2.3
#print axioms halts_not_computable                  -- Lemma 2.3
#print axioms not_halts_not_re                      -- Lemma 2.3
-- Section 3
#print axioms asymmetry_of_confirmation             -- Theorem 1 (a), (b), (c)
#print axioms categories_infinite                   -- Theorem 1, first clause
#print axioms safety_rulebooks                      -- Theorem 1, consequence
#print axioms confidentiality_response_rulebooks    -- Theorem 1, consequence
#print axioms exactClosure_iff_computable           -- Proposition 3.2
#print axioms sound_pair_incomplete                 -- Corollary 3.3
#print axioms exists_realize                        -- Lemma 3.6 (i)
#print axioms partrec_obsFn                         -- Lemma 3.6 (ii), replay function
#print axioms exists_computable_code                -- Lemma 3.6 (ii), templates (s-m-n)
#print axioms confirmable_iff_patterns              -- Theorem 2
#print axioms checkable_iff_patterns                -- Theorem 2, final statement
#print axioms upward_closed                         -- Theorem 2, condition (i)
#print axioms exists_finite_below                   -- Theorem 2, condition (ii)
#print axioms silent_side_not_re                    -- Corollary 3.7
#print axioms obsInvariant_not_computable           -- Corollary 3.7, consequence
#print axioms infinite_omissions                    -- Corollary 3.9
#print axioms omission_safe                         -- Proposition 3.10, safety
#print axioms omission_confidential                 -- Proposition 3.10, permitted confidentiality
#print axioms omission_leaky                        -- Proposition 3.10, forbidden confidentiality
#print axioms omission_responsive                   -- Proposition 3.10, permitted response
#print axioms omission_unresponsive                 -- Proposition 3.10, forbidden response
-- Section 4
#print axioms safeWithin_computable                 -- Theorem 3 (a), safety
#print axioms responsiveWithin_computable           -- Theorem 3 (a), response
#print axioms budget_diagonal                       -- Theorem 3 (b), diagonal inference
-- Section 5
#print axioms total_admission_iff                   -- Theorem 4
#print axioms partial_admission_iff                 -- Theorem 4
#print axioms total_admission_all_iff               -- Theorem 4, O = P
#print axioms partial_admission_all_iff             -- Theorem 4, O = P
-- Appendices
#print axioms unsafe_sigma1_complete                -- Proposition B.1, safety
#print axioms safe_pi1_hard                         -- Proposition B.1, safety (dual form)
#print axioms responsive_pi2_complete               -- Proposition B.1, response
#print axioms confidential_pi2_hard                 -- Proposition B.1, confidentiality (hardness)
#print axioms responsive_reduces_to_confidential    -- Proposition B.1, reduction p -> c_p
#print axioms complement_transfer                   -- Proposition A.1, one direction
#print axioms complement_transfer_both              -- Proposition A.1
#print axioms abstract_existence                    -- Proposition A.3
#print axioms exists_preimage_iff_homogeneous       -- Proposition D.1
#print axioms computable_of_abstraction             -- Proposition D.1, decidable case
#print axioms re_of_abstraction                     -- Proposition D.1, confirmable case
#print axioms tagged_inseparable                    -- Proposition E.1
#print axioms no_sound_horizon                      -- Proposition F.1, first claim
#print axioms no_sound_input_set                    -- Proposition F.1, third claim
