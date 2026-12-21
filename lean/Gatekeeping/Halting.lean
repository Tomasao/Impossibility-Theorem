/-
Copyright (c) 2026 Tomás Pérez-Acle. Released under the MIT license.
-/
module

public import Gatekeeping.Model

/-!
# The halting problem and the generation of plans from templates

* `halts_re`, `halts_not_computable`, `not_halts_not_re` are Lemma 2.3: the halting set
  `H = {(e, w) : M_e(w) halts}` is confirmable and undecidable, and its complement is not
  confirmable. They restate Mathlib's `ComputablePred.halting_problem` for pairs.
* `exists_computable_code` is the s-m-n property in the form used by every construction of the
  article: a plan whose behaviour is given by a partial recursive template with a parameter can
  be generated computably from the parameter ("programs can be assembled mechanically from
  templates with parameters", Section 2.1).
* `not_re_of_reduction` packages the reduction `\overline H ≤ₘ C` used by every impossibility
  proof.
-/

@[expose] public section

open Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace Gatekeeping

/-- The halting set `H = {(e, w) : M_e(w) halts}`. -/
def Halts (x : Code × ℕ) : Prop := (eval x.1 x.2).Dom

/-- **Lemma 2.3, first part.** The halting set is confirmable: simulation until halting
confirms it. -/
theorem halts_re : REPred Halts :=
  Partrec.dom_re eval_part

/-- **Lemma 2.3, second part.** The halting set is undecidable. -/
theorem halts_not_computable : ¬ ComputablePred Halts := by
  intro h
  have hf : Computable fun c : Code => (c, (0 : ℕ)) := Computable.id.pair (Computable.const 0)
  exact ComputablePred.halting_problem 0 (h.comp' hf)

/-- **Lemma 2.3, third part.** The complement of the halting set is not confirmable. -/
theorem not_halts_not_re : ¬ REPred fun x : Code × ℕ => ¬ Halts x := by
  intro h
  have hf : Computable fun c : Code => (c, (0 : ℕ)) := Computable.id.pair (Computable.const 0)
  exact ComputablePred.halting_problem_not_re 0 (h.comp' hf)

/-- **The s-m-n property.** A plan whose behaviour is described by a partial recursive template
`g` with a parameter `a` can be generated computably from `a`. -/
theorem exists_computable_code {α : Type*} [Primcodable α] {g : α → ℕ →. ℕ} (hg : Partrec₂ g) :
    ∃ f : α → Code, Computable f ∧ ∀ a, eval (f a) = g a := by
  obtain ⟨c, hc⟩ := exists_code.1 hg
  refine ⟨fun a => curry c (encode a),
    (primrec₂_curry.comp (Primrec.const c) Primrec.encode).to_comp, fun a => ?_⟩
  funext x
  simp [hc, Part.map_id']

/-- A category `C` to which the complement of the halting set reduces is not confirmable. -/
theorem not_re_of_reduction {α : Type*} [Primcodable α] {C : α → Prop} {f : Code × ℕ → α}
    (hf : Computable f) (h : ∀ x, C (f x) ↔ ¬ Halts x) : ¬ REPred C :=
  fun hC => not_halts_not_re ((hC.comp' hf).of_eq h)

/-- A category `C` to which the halting set reduces is undecidable. -/
theorem not_computable_of_reduction {α : Type*} [Primcodable α] {C : α → Prop}
    {f : Code × ℕ → α} (hf : Computable f) (h : ∀ x, C (f x) ↔ Halts x) : ¬ ComputablePred C :=
  fun hC => halts_not_computable ((hC.comp' hf).of_eq h)

/-- There is a silent plan: one that performs no observable event on any input. -/
theorem exists_silent : ∃ z : Plan, IsSilent z := by
  obtain ⟨c, hc⟩ := exists_code.1 Nat.Partrec.none
  exact ⟨c, isSilent_of_eval_none fun y => by rw [hc]⟩

end Gatekeeping
