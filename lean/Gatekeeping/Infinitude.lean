/-
Copyright (c) 2026 Tomás Pérez-Acle. Released under the MIT license.
-/
module

public import Gatekeeping.Asymmetry
public import Mathlib.Data.Set.Countable

/-!
# Both categories of each norm are countably infinite (Theorem 1, first clause)

Every plan has infinitely many syntactic variants with the same behaviour (`pad`), so every
nonempty observation-invariant category is infinite (`infinite_of_obsInvariant`). Each of the
six categories of the three norms contains a plan, hence each is infinite
(`categories_infinite`); each is countable because plans are finite codes
(`plans_countable`).
-/

@[expose] public section

open Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace Gatekeeping

/-- Codes of the identity function, syntactically distinct for distinct `k`. -/
def idPad : ℕ → Code
  | 0 => Code.id
  | k + 1 => Code.comp Code.id (idPad k)

theorem eval_idPad (k n : ℕ) : eval (idPad k) n = Part.some n := by
  induction k with
  | zero => exact eval_id n
  | succ k ih =>
    show eval (Code.comp Code.id (idPad k)) n = Part.some n
    simp only [eval, ih]
    exact (Part.bind_some n _).trans (eval_id n)

theorem idPad_injective : Function.Injective idPad := by
  intro a
  induction a with
  | zero =>
    intro b h
    cases b with
    | zero => rfl
    | succ b => simp [idPad, Code.id] at h
  | succ a ih =>
    intro b h
    cases b with
    | zero => simp [idPad, Code.id] at h
    | succ b =>
      simp only [idPad, Code.comp.injEq, true_and] at h
      exact congrArg _ (ih h)

/-- The `k`-th syntactic variant of the plan `p`: the same behaviour, a different code. -/
def pad (p : Plan) (k : ℕ) : Plan := Code.comp p (idPad k)

theorem eval_pad (p : Plan) (k y : ℕ) : eval (pad p k) y = eval p y := by
  show eval (Code.comp p (idPad k)) y = eval p y
  simp only [eval, eval_idPad]
  exact Part.bind_some y _

theorem pad_injective (p : Plan) : Function.Injective (pad p) := by
  intro a b h
  simp only [pad, Code.comp.injEq, true_and] at h
  exact idPad_injective h

/-- Every nonempty observation-invariant category of plans is infinite. -/
theorem infinite_of_obsInvariant {C : Plan → Prop} (hC : ObsInvariant C) {p : Plan} (hp : C p) :
    {q | C q}.Infinite :=
  Set.infinite_of_injective_forall_mem (pad_injective p) fun k =>
    (hC _ _ (obsEq_of_eval_eq (eval_pad p k))).2 hp

/-- Every category of plans is countable: plans are finite codes. -/
theorem plans_countable (C : Plan → Prop) : {q | C q}.Countable :=
  Set.to_countable _

theorem halts_const : Halts (Code.const 0, 0) := by
  show (eval (Code.const 0) 0).Dom
  rw [eval_const]
  trivial

/-- **Theorem 1, first clause.** For each of the three norms, both categories are infinite. -/
theorem categories_infinite :
    ({p | Safe p}.Infinite ∧ {p | Unsafe p}.Infinite) ∧
    ({p | Confidential p}.Infinite ∧ {p | ¬ Confidential p}.Infinite) ∧
    ({p | Responsive p}.Infinite ∧ {p | ¬ Responsive p}.Infinite) := by
  obtain ⟨z, hz⟩ := exists_silent
  have hsafe : Safe z := safe_iff_not_unsafe.2 fun hu => by
    obtain ⟨i, hi⟩ := unsafe_iff.1 hu
    exact hz 0 i bad hi
  have hconf : Confidential z := fun j a =>
    ⟨fun ⟨i, _, _, _, he⟩ => absurd he (hz 0 i _), fun ⟨i, _, _, _, he⟩ => absurd he (hz 1 i _)⟩
  have hunresp : ¬ Responsive z := fun hr => by
    obtain ⟨i, v, hv⟩ := responsive_iff.1 hr 0
    exact hz 0 i _ hv
  obtain ⟨f₁, -, h₁⟩ := exists_halt_then_bad
  have hunsafe : Unsafe (f₁ (Code.const 0, 0)) :=
    (unsafe_iff_of_trigger_bad (h₁ _)).2 halts_const
  obtain ⟨f₂, -, h₂⟩ := exists_halt_then_leak
  have hleak : ¬ Confidential (f₂ (Code.const 0, 0)) := fun hc =>
    (confidential_iff_of_trigger_leak (h₂ _)).1 hc halts_const
  obtain ⟨f₃, -, h₃⟩ := exists_halt_then_answer
  have hresp : Responsive (f₃ (Code.const 0, 0)) :=
    (responsive_iff_of_trigger_answer (h₃ _)).2 halts_const
  have hC1 : ObsInvariant fun p => ¬ Confidential p :=
    fun p q hpq => not_congr (obsInvariant_confidential p q hpq)
  have hC2 : ObsInvariant fun p => ¬ Responsive p :=
    fun p q hpq => not_congr (obsInvariant_responsive p q hpq)
  exact ⟨⟨infinite_of_obsInvariant obsInvariant_safe hsafe,
      infinite_of_obsInvariant obsInvariant_unsafe hunsafe⟩,
    ⟨infinite_of_obsInvariant obsInvariant_confidential hconf,
      infinite_of_obsInvariant hC1 hleak⟩,
    ⟨infinite_of_obsInvariant obsInvariant_responsive hresp,
      infinite_of_obsInvariant hC2 hunresp⟩⟩

end Gatekeeping
