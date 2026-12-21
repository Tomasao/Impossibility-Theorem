/-
Copyright (c) 2026 Tomás Pérez-Acle. Released under the MIT license.
-/
module

public import Gatekeeping.Basic
public import Mathlib.Data.Set.Countable

/-!
# Finite definability (Appendix A)

The general two-language formulation: a permissive and a prohibitive specification language
describe families `𝒟_P` and `𝒟_F` of sets of candidates.

* `complement_transfer`, `complement_transfer_both`: Proposition A.1.
* `abstract_existence`: Proposition A.3. For every countable family of describable sets over a
  countably infinite domain, some partition into two infinite categories has neither category
  describable. The proof is the diagonal construction of the article, with blocks of four
  consecutive elements.
-/

@[expose] public section

open Encodable Denumerable

namespace Gatekeeping

/-! ### Proposition A.1: complement transfer -/

/-- **Proposition A.1, first part.** A description of the permitted category yields a
description of the forbidden category, for every partition, exactly when the prohibitive
language describes the complement of every set that the permissive language describes. -/
theorem complement_transfer {X : Type*} (DP DF : Set (Set X)) :
    (∀ P : Set X, P ∈ DP → Pᶜ ∈ DF) ↔ compl '' DP ⊆ DF := by
  constructor
  · rintro h _ ⟨P, hP, rfl⟩
    exact h P hP
  · intro h P hP
    exact h ⟨P, hP, rfl⟩

/-- **Proposition A.1, second part.** Descriptions transfer in both directions, for every
partition, exactly when the family described by the prohibitive language is the family of
complements of the sets described by the permissive language. -/
theorem complement_transfer_both {X : Type*} (DP DF : Set (Set X)) :
    ((∀ P : Set X, P ∈ DP → Pᶜ ∈ DF) ∧ (∀ F : Set X, F ∈ DF → Fᶜ ∈ DP)) ↔
      DF = compl '' DP := by
  constructor
  · rintro ⟨h1, h2⟩
    refine Set.ext fun F => ⟨fun hF => ⟨Fᶜ, h2 F hF, compl_compl F⟩, ?_⟩
    rintro ⟨P, hP, rfl⟩
    exact h1 P hP
  · rintro rfl
    refine ⟨fun P hP => ⟨P, hP, rfl⟩, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    rw [compl_compl]
    exact hP

/-! ### Proposition A.3: abstract existence -/

/-- **Proposition A.3 (abstract existence).** Let `X` be countably infinite and let `D` be a
countable family of subsets of `X` (the sets described by two fixed specification languages).
Then some partition of `X` into two infinite categories has neither category in `D`. -/
theorem abstract_existence {X : Type*} [Denumerable X] (D : Set (Set X)) (hD : D.Countable) :
    ∃ P : Set X, P.Infinite ∧ Pᶜ.Infinite ∧ P ∉ D ∧ Pᶜ ∉ D := by
  classical
  obtain ⟨S, hS⟩ := (hD.insert ∅).exists_eq_range (Set.insert_nonempty _ _)
  -- the diagonal partition: within the block `4i, 4i+1, 4i+2, 4i+3` of the enumeration,
  -- differ from `S i` at `4i`, agree with `S i` at `4i+1`, include `4i+2`, exclude `4i+3`
  let P : Set X := {a | (encode a % 4 = 0 ∧ a ∉ S (encode a / 4)) ∨
    (encode a % 4 = 1 ∧ a ∈ S (encode a / 4)) ∨ encode a % 4 = 2}
  have hmem : ∀ n : ℕ, ofNat X n ∈ P ↔
      (n % 4 = 0 ∧ ofNat X n ∉ S (n / 4)) ∨ (n % 4 = 1 ∧ ofNat X n ∈ S (n / 4)) ∨ n % 4 = 2 := by
    intro n
    simp only [P, Set.mem_ofPred_eq, encode_ofNat]
  have hinj : ∀ c : ℕ, Function.Injective fun k : ℕ => ofNat X (4 * k + c) := by
    intro c a b h
    have h' := congrArg encode h
    simp only [encode_ofNat] at h'
    omega
  have hrange : ∀ T : Set X, T ∈ D → ∃ i, S i = T := by
    intro T hT
    have : T ∈ Set.range S := hS ▸ Set.mem_insert_of_mem _ hT
    exact this
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · exact Set.infinite_of_injective_forall_mem (hinj 2) fun k =>
      (hmem _).2 (Or.inr (Or.inr (by omega)))
  · refine Set.infinite_of_injective_forall_mem (hinj 3) fun k hk => ?_
    rcases (hmem _).1 hk with ⟨h1, -⟩ | ⟨h1, -⟩ | h1 <;> omega
  · intro hPD
    obtain ⟨i, hi⟩ := hrange P hPD
    have h := hmem (4 * i)
    have e2 : 4 * i / 4 = i := by omega
    rw [e2, hi] at h
    by_cases ha : ofNat X (4 * i) ∈ P
    · rcases h.1 ha with ⟨-, h2⟩ | ⟨h1, -⟩ | h1
      · exact h2 ha
      · omega
      · omega
    · exact ha (h.2 (Or.inl ⟨by omega, ha⟩))
  · intro hPD
    obtain ⟨i, hi⟩ := hrange Pᶜ hPD
    have h := hmem (4 * i + 1)
    have e2 : (4 * i + 1) / 4 = i := by omega
    rw [e2, hi] at h
    by_cases ha : ofNat X (4 * i + 1) ∈ P
    · rcases h.1 ha with ⟨h1, -⟩ | ⟨-, h2⟩ | h1
      · omega
      · exact h2 ha
      · omega
    · exact ha (h.2 (Or.inr (Or.inl ⟨by omega, ha⟩)))

end Gatekeeping
