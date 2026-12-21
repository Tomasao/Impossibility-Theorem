/-
Copyright (c) 2026 Tomás Pérez-Acle. Released under the MIT license.
-/
module

public import Gatekeeping.Basic

/-!
# Pairs of rulebooks, exact closure and admission separators

Results that hold for every domain of candidates with a computable coding, independently of the
programming environment.

* `exactClosure_iff_computable`: Proposition 3.2, exact closure in checkable rulebooks means
  decidability.
* `sound_permissive_incomplete`, `sound_pair_incomplete`: Corollary 3.3.
* `total_admission_iff`, `partial_admission_iff` and their specialisations: Theorem 4 (effective
  admission separators).
* `tagged_inseparable`: Proposition E.1 (strict obligations can still be inseparable).
* `exists_preimage_iff_homogeneous`, `computable_of_abstraction`, `re_of_abstraction`:
  Proposition D.1 (exact abstraction).
-/

@[expose] public section

open Encodable

namespace Gatekeeping

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-! ### Exact closure (Proposition 3.2 and Corollary 3.3) -/

/-- A pair of rulebooks is sound for the norm `P` when the permissive rulebook `A` lists only
permitted candidates and the prohibitive rulebook `B` lists only forbidden ones. -/
def Sound (P A B : α → Prop) : Prop := (∀ a, A a → P a) ∧ (∀ a, B a → ¬ P a)

/-- A pair of rulebooks is complete for the norm `P` when `A` lists every permitted candidate
and `B` lists every forbidden one. -/
def Complete (P A B : α → Prop) : Prop := (∀ a, P a → A a) ∧ (∀ a, ¬ P a → B a)

/-- The norm `P` has exact closure in checkable rulebooks: some sound and complete pair of
checkable rulebooks exists. -/
def ExactClosure (P : α → Prop) : Prop :=
  ∃ A B : α → Prop, Checkable A ∧ Checkable B ∧ Sound P A B ∧ Complete P A B

/-- **Proposition 3.2 (exact closure means decidability).** A norm has exact closure in
checkable rulebooks if and only if its permitted category is decidable. -/
theorem exactClosure_iff_computable {P : α → Prop} : ExactClosure P ↔ ComputablePred P := by
  constructor
  · rintro ⟨A, B, hA, hB, ⟨hsA, hsB⟩, ⟨hcA, hcB⟩⟩
    have hP : REPred P := (checkable_iff_re.1 hA).of_eq fun a => ⟨hsA a, hcA a⟩
    have hF : REPred fun a => ¬ P a := (checkable_iff_re.1 hB).of_eq fun a => ⟨hsB a, hcB a⟩
    exact ComputablePred.computable_iff_re_compl_re'.2 ⟨hP, hF⟩
  · intro hP
    exact ⟨P, fun a => ¬ P a, checkable_iff_re.2 hP.to_re, checkable_iff_re.2 hP.not.to_re,
      ⟨fun _ h => h, fun _ h => h⟩, ⟨fun _ h => h, fun _ h => h⟩⟩

/-- **Corollary 3.3, one side.** A sound checkable rulebook for a category that is not
confirmable omits some member of the category. -/
theorem sound_permissive_incomplete {P A : α → Prop} (hP : ¬ REPred P) (hA : Checkable A)
    (hs : ∀ a, A a → P a) : ∃ a, P a ∧ ¬ A a := by
  by_contra h
  apply hP
  refine (checkable_iff_re.1 hA).of_eq fun a => ⟨hs a, fun hPa => ?_⟩
  by_contra hAa
  exact h ⟨a, hPa, hAa⟩

/-- **Corollary 3.3, both sides.** When neither category of a norm is confirmable, every sound
pair of checkable rulebooks omits some permitted candidate and some forbidden candidate. -/
theorem sound_pair_incomplete {P A B : α → Prop} (hP : ¬ REPred P)
    (hF : ¬ REPred fun a => ¬ P a) (hA : Checkable A) (hB : Checkable B) (hs : Sound P A B) :
    (∃ a, P a ∧ ¬ A a) ∧ (∃ a, ¬ P a ∧ ¬ B a) :=
  ⟨sound_permissive_incomplete hP hA hs.1, sound_permissive_incomplete hF hB hs.2⟩

/-! ### Theorem 4: effective admission separators -/

/-- **Theorem 4, total interfaces.** A total computable admission interface that admits every
obligatory candidate (`O`) and no forbidden candidate (outside `P`) exists exactly when some
decidable separator `O ⊆ A ⊆ P` exists. -/
theorem total_admission_iff {O P : α → Prop} :
    (∃ adm : α → Bool, Computable adm ∧ (∀ a, O a → adm a = true) ∧ (∀ a, adm a = true → P a)) ↔
      ∃ A : α → Prop, ComputablePred A ∧ (∀ a, O a → A a) ∧ (∀ a, A a → P a) := by
  constructor
  · rintro ⟨adm, hadm, hO, hP⟩
    exact ⟨fun a => adm a = true, ComputablePred.computable_iff.2 ⟨adm, hadm, rfl⟩, hO, hP⟩
  · rintro ⟨A, hA, hO, hP⟩
    obtain ⟨adm, hadm, rfl⟩ := ComputablePred.computable_iff.1 hA
    exact ⟨adm, hadm, hO, hP⟩

/-- **Theorem 4, partial interfaces.** A partial computable admission interface, which may keep
a candidate waiting forever, admits every obligatory candidate and no forbidden one exactly when
some confirmable separator `O ⊆ A ⊆ P` exists. -/
theorem partial_admission_iff {O P : α → Prop} :
    (∃ adm : α →. Unit, Partrec adm ∧ (∀ a, O a → (adm a).Dom) ∧ (∀ a, (adm a).Dom → P a)) ↔
      ∃ A : α → Prop, REPred A ∧ (∀ a, O a → A a) ∧ (∀ a, A a → P a) := by
  constructor
  · rintro ⟨adm, hadm, hO, hP⟩
    exact ⟨fun a => (adm a).Dom, hadm.dom_re, hO, hP⟩
  · rintro ⟨A, hA, hO, hP⟩
    refine ⟨fun a => Part.assert (A a) fun _ => Part.some (), hA, fun a ha => ?_, fun a ha => ?_⟩
    · exact ⟨hO a ha, trivial⟩
    · exact hP a ha.1

/-- **Theorem 4, the case `O = P` for total interfaces.** When every permitted candidate must
be admitted, total admission is possible exactly when `P` is decidable. -/
theorem total_admission_all_iff {P : α → Prop} :
    (∃ adm : α → Bool, Computable adm ∧ ∀ a, P a ↔ adm a = true) ↔ ComputablePred P := by
  constructor
  · rintro ⟨adm, hadm, h⟩
    exact ComputablePred.computable_iff.2 ⟨adm, hadm, funext fun a => propext (h a)⟩
  · intro hP
    obtain ⟨adm, hadm, rfl⟩ := ComputablePred.computable_iff.1 hP
    exact ⟨adm, hadm, fun _ => Iff.rfl⟩

/-- **Theorem 4, the case `O = P` for partial interfaces.** When every permitted candidate must
be admitted, partial admission is possible exactly when `P` is confirmable. -/
theorem partial_admission_all_iff {P : α → Prop} :
    (∃ adm : α →. Unit, Partrec adm ∧ ∀ a, P a ↔ (adm a).Dom) ↔ REPred P := by
  constructor
  · rintro ⟨adm, hadm, h⟩
    exact hadm.dom_re.of_eq fun a => (h a).symm
  · intro hP
    exact ⟨fun a => Part.assert (P a) fun _ => Part.some (), hP,
      fun a => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩⟩

/-! ### Proposition E.1: strict obligations can still be inseparable -/

/-- **Proposition E.1.** In the tagged domain `Bool × α`, let the obligations be the permitted
candidates with tag `true`. If `P` is not confirmable, no confirmable separator exists, although
the permitted candidates with tag `false` are optional. -/
theorem tagged_inseparable {P : α → Prop} (hP : ¬ REPred P) :
    ¬ ∃ A : Bool × α → Prop, REPred A ∧ (∀ p, P p → A (true, p)) ∧ (∀ x, A x → P x.2) := by
  rintro ⟨A, hA, hO, hsound⟩
  apply hP
  have hf : Computable fun p : α => ((true, p) : Bool × α) :=
    (Computable.const true).pair Computable.id
  exact (hA.comp' hf).of_eq fun p => ⟨fun h => hsound (true, p) h, hO p⟩

omit [Primcodable α] in
/-- In the tagged domain the obligations are a proper part of the permitted candidates whenever
some candidate is permitted. -/
theorem tagged_obligations_strict {P : α → Prop} {p : α} (hp : P p) :
    ∃ x : Bool × α, P x.2 ∧ ¬ (x.1 = true ∧ P x.2) :=
  ⟨(false, p), hp, fun h => Bool.false_ne_true h.1⟩

/-! ### Proposition D.1: exact abstraction -/

/-- **Proposition D.1, first part.** A category is the inverse image of some set under an
abstraction map exactly when every fibre of the map is normatively homogeneous. -/
theorem exists_preimage_iff_homogeneous {X Y : Type*} (abs : X → Y) (P : Set X) :
    (∃ Z : Set Y, P = abs ⁻¹' Z) ↔ ∀ p q, abs p = abs q → (p ∈ P ↔ q ∈ P) := by
  constructor
  · rintro ⟨Z, rfl⟩ p q h
    simp only [Set.mem_preimage, h]
  · intro h
    refine ⟨abs '' P, Set.ext fun p => ⟨fun hp => ⟨p, hp, rfl⟩, ?_⟩⟩
    rintro ⟨q, hq, hqp⟩
    exact (h q p hqp).1 hq

/-- **Proposition D.1, second part.** A computable abstraction into a decidable set yields a
decidable category. -/
theorem computable_of_abstraction {abs : α → β} (habs : Computable abs) {Z : β → Prop}
    (hZ : ComputablePred Z) : ComputablePred fun a => Z (abs a) :=
  hZ.comp' habs

/-- **Proposition D.1, third part.** A computable abstraction into a confirmable set yields a
confirmable category. -/
theorem re_of_abstraction {abs : α → β} (habs : Computable abs) {Z : β → Prop}
    (hZ : REPred Z) : REPred fun a => Z (abs a) :=
  hZ.comp' habs

end Gatekeeping
