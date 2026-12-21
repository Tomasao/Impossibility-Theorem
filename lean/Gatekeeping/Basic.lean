/-
Copyright (c) 2026 Tomás Pérez-Acle. Released under the MIT license.
-/
module

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Set.Finite.Basic

/-!
# Confirmable sets and checkable rulebooks

This file formalizes Section 2.3 of the article.

* A set of candidates is *confirmable* when it is recursively enumerable (Mathlib's `REPred`) and
  *decidable* when it is computable (Mathlib's `ComputablePred`).
* `Checkable S` states that `S` is described by a checkable rulebook (Definition 2.1): a total
  computable verifier `V` with `S a ↔ ∃ c, V a c = true`.
* `checkable_iff_re` is Lemma 2.2: checkable rulebooks describe exactly the confirmable sets.
* The remaining results are the closure properties of confirmable sets used throughout
  (reduction, conjunction, disjunction, projection, finite sets) and Corollary 3.9
  (`infinite_omissions`).
-/

@[expose] public section

open Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace Gatekeeping

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-! ### Step-bounded evaluation and halting -/

/-- A code halts on an input exactly when some finite amount of fuel makes the step-bounded
evaluation succeed. -/
theorem eval_dom_iff_evaln (c : Code) (n : ℕ) :
    (eval c n).Dom ↔ ∃ k, (evaln k c n).isSome = true := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := evaln_complete.1 (Part.get_mem h)
    exact ⟨k, by rw [Option.mem_def.1 hk]; rfl⟩
  · rintro ⟨k, hk⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hk
    exact Part.dom_iff_mem.2 ⟨x, evaln_sound (Option.mem_def.2 hx)⟩

/-! ### Checkable rulebooks (Definition 2.1 and Lemma 2.2) -/

/-- **Definition 2.1.** A set `S` of candidates is described by a *checkable rulebook* when a
total computable verifier `V` accepts some finite certificate `c` exactly for the members of `S`.
The verifier terminates on every candidate certificate; the search for a certificate may run
forever. -/
def Checkable (S : α → Prop) : Prop :=
  ∃ V : α → ℕ → Bool, Computable₂ V ∧ ∀ a, S a ↔ ∃ c, V a c = true

/-- Searching for a certificate confirms membership: the set described by a total computable
verifier is recursively enumerable. -/
theorem re_of_verifier {V : α → ℕ → Bool} (hV : Computable₂ V) :
    REPred fun a => ∃ c, V a c = true := by
  refine (Partrec.rfind hV.partrec₂).dom_re.of_eq fun a => ?_
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨n, hn, -⟩
    exact ⟨n, by simpa using hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by simpa using hn, fun _ => trivial⟩

/-- A recursively enumerable set has a total computable verifier: the certificate is a time
bound for the recognizer. -/
theorem verifier_of_re {S : α → Prop} (hS : REPred S) :
    ∃ V : α → ℕ → Bool, Computable₂ V ∧ ∀ a, S a ↔ ∃ c, V a c = true := by
  obtain ⟨c, hc⟩ := exists_code.1 hS
  refine ⟨fun a k => (evaln k c (encode a)).isSome, ?_, fun a => ?_⟩
  · exact (Primrec.option_isSome.comp
      (primrec_evaln.comp
        ((Primrec.snd.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.fst)))).to_comp
  · rw [← eval_dom_iff_evaln, hc]
    simp [Part.assert]

/-- **Lemma 2.2.** Checkable rulebooks describe exactly the confirmable (recursively enumerable)
sets. -/
theorem checkable_iff_re {S : α → Prop} : Checkable S ↔ REPred S := by
  constructor
  · rintro ⟨V, hV, hS⟩
    exact (re_of_verifier hV).of_eq fun a => (hS a).symm
  · exact verifier_of_re

/-! ### Closure properties of confirmable sets -/

/-- Confirmability transfers along a computable reduction: if `S ≤ₘ T` and `T` is confirmable,
then `S` is confirmable. -/
theorem _root_.REPred.comp' {T : β → Prop} (hT : REPred T) {f : α → β} (hf : Computable f) :
    REPred fun a => T (f a) :=
  Partrec.comp hT hf

/-- Decidability transfers along a computable reduction. -/
theorem _root_.ComputablePred.comp' {T : β → Prop} (hT : ComputablePred T) {f : α → β}
    (hf : Computable f) : ComputablePred fun a => T (f a) := by
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.1 hT
  exact ComputablePred.computable_iff.2 ⟨fun a => g (f a), hg.comp hf, rfl⟩

/-- The union of two confirmable sets is confirmable. -/
theorem _root_.REPred.or' {S T : α → Prop} (hS : REPred S) (hT : REPred T) :
    REPred fun a => S a ∨ T a := by
  obtain ⟨V, hV, hVS⟩ := verifier_of_re hS
  obtain ⟨W, hW, hWT⟩ := verifier_of_re hT
  have h : Computable₂ fun a c => V a c || W a c := Primrec.or.to_comp.comp hV hW
  refine (re_of_verifier h).of_eq fun a => ?_
  rw [hVS, hWT]
  constructor
  · rintro ⟨c, hc⟩
    rcases Bool.or_eq_true_iff.1 hc with h | h
    · exact Or.inl ⟨c, h⟩
    · exact Or.inr ⟨c, h⟩
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
    · exact ⟨c, by simp [hc]⟩
    · exact ⟨c, by simp [hc]⟩

/-- The intersection of two confirmable sets is confirmable. -/
theorem _root_.REPred.and' {S T : α → Prop} (hS : REPred S) (hT : REPred T) :
    REPred fun a => S a ∧ T a := by
  have h := (Partrec.bind hS (Partrec.to₂ (hT.comp Computable.fst))).dom_re
  refine h.of_eq fun a => ?_
  simp [Part.assert]

/-- The projection of a confirmable relation is confirmable. -/
theorem _root_.REPred.exists' {R : α × β → Prop} (hR : REPred R) :
    REPred fun a => ∃ b, R (a, b) := by
  obtain ⟨V, hV, hVR⟩ := verifier_of_re hR
  let W : α → ℕ → Bool := fun a m =>
    Option.casesOn (decode (α := β) m.unpair.1) false fun b => V (a, b) m.unpair.2
  have hW : Computable₂ W := by
    have ho : Computable fun p : α × ℕ => decode (α := β) p.2.unpair.1 :=
      Computable.decode.comp (Computable.fst.comp (Computable.unpair.comp Computable.snd))
    have hg : Computable₂ fun (p : α × ℕ) (b : β) => V (p.1, b) p.2.unpair.2 :=
      hV.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
        (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst)))
    exact Computable.option_casesOn ho (Computable.const false) hg
  refine (re_of_verifier hW).of_eq fun a => ?_
  constructor
  · rintro ⟨m, hm⟩
    cases hd : decode (α := β) m.unpair.1 with
    | none => simp [W, hd] at hm
    | some b =>
      refine ⟨b, (hVR (a, b)).2 ⟨m.unpair.2, ?_⟩⟩
      simpa [W, hd] using hm
  · rintro ⟨b, hb⟩
    obtain ⟨c, hc⟩ := (hVR (a, b)).1 hb
    exact ⟨Nat.pair (encode b) c, by simp [W, hc]⟩

/-- A decidable set is confirmable (Mathlib's `ComputablePred.to_re`, restated). -/
theorem re_of_computable {S : α → Prop} (hS : ComputablePred S) : REPred S := hS.to_re

/-- Every set listed by a finite list is confirmable. -/
theorem re_mem_list (l : List α) : REPred fun a => a ∈ l := by
  classical
  induction l with
  | nil =>
    have : ComputablePred fun _ : α => False :=
      ComputablePred.computable_iff.2 ⟨fun _ => false, Computable.const false, by simp⟩
    exact this.to_re.of_eq fun a => by simp
  | cons b l ih =>
    have hb : REPred fun a : α => a = b :=
      (PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const b)).computablePred.to_re
    exact (hb.or' ih).of_eq fun a => by simp

/-- **Corollary 3.9 (infinite omissions).** If `S` is not confirmable and `A ⊆ S` is confirmable,
then `S \ A` is infinite: no finite list of exceptions closes the gap. -/
theorem infinite_omissions {S A : α → Prop} (hS : ¬ REPred S) (hA : REPred A)
    (hAS : ∀ a, A a → S a) : {a | S a ∧ ¬ A a}.Infinite := by
  classical
  intro hfin
  apply hS
  have hl : REPred fun a => a ∈ hfin.toFinset.toList := re_mem_list _
  refine (hA.or' hl).of_eq fun a => ?_
  simp only [Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · rintro (h | h)
    · exact hAS a h
    · exact h.1
  · intro h
    by_cases hAa : A a
    · exact Or.inl hAa
    · exact Or.inr ⟨h, hAa⟩

end Gatekeeping
