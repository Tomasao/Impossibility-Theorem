/-
Copyright (c) 2026 Tomás Pérez-Acle. Released under the MIT license.
-/
module

public import Gatekeeping.Asymmetry

/-!
# Bounded requirements (Section 4 and Appendix F)

* `safeWithin_computable`, `responsiveWithin_computable`: Theorem 3(a) for bounded safety and
  bounded response. A computation budget makes the requirement decidable by finite simulation.
* `budget_diagonal`: the diagonal inference of Theorem 3(b), stated for an arbitrary step-counted
  environment. Its hypotheses `hperm` and `hforb` describe the plan `d_T` that runs the checker
  on its own code and then acts against the verdict; their validity in a concrete machine model
  is the assumption "efficient simulation and self-reference" of the article and lies outside
  this formalization.
* `no_sound_horizon`, `no_sound_input_set`: the first and third claims of Proposition F.1, in
  the programming environment of `Gatekeeping.Model`.
-/

@[expose] public section

open Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace Gatekeeping

/-! ### Theorem 3(a): a budget buys decidability -/

/-- Bounded safety `P_saf^T`: no forbidden operation within `T` steps. -/
def SafeWithin (T : ℕ) (p : Plan) : Prop := B p T = false

/-- Bounded response `P_resp^{T,N}`: every input below `N` is answered within `T` steps. -/
def ResponsiveWithin (T N : ℕ) (p : Plan) : Prop := ∀ n < N, A p n T = true

/-- **Theorem 3(a), safety.** For every budget `T`, bounded safety is decidable. -/
theorem safeWithin_computable (T : ℕ) : ComputablePred (SafeWithin T) := by
  refine ComputablePred.computable_iff.2 ⟨fun p => !B p T, ?_, ?_⟩
  · exact (Primrec.not.comp (primrec_B.comp Primrec.id (Primrec.const T))).to_comp
  · funext p
    simp [SafeWithin]

/-- **Theorem 3(a), response.** For every budget `T` and every number `N` of inputs, bounded
response is decidable. -/
theorem responsiveWithin_computable (T N : ℕ) : ComputablePred (ResponsiveWithin T N) := by
  have hA : Primrec₂ fun (p : Plan) (n : ℕ) => A p n T :=
    primrec_A.comp (Primrec.fst.pair (Primrec.snd.pair (Primrec.const T)))
  refine ComputablePred.computable_iff.2
    ⟨fun p => (List.range N).all fun n => A p n T, ?_, ?_⟩
  · exact (Primrec.list_all (Primrec.const (List.range N)) hA).to_comp
  · funext p
    simp [ResponsiveWithin]

/-! ### Theorem 3(b): the diagonal inference -/

/-- **Theorem 3(b), the diagonal inference.** Consider any step-counted environment in which
`badWithin p s` states that the plan `p` performs the forbidden operation within `s` steps.
Let `D` be an always-correct checker of the bounded safety requirement, and let `d T` be a plan
that reads the verdict of `D` on `(d T, T)` after `verdictAt T` of its own steps, then performs
the forbidden operation within `c₀` further steps if the verdict is "permitted" (`hperm`) and
performs it at no time if the verdict is "forbidden" (`hforb`). Then the verdict arrives too
late to leave room inside the budget: `T < verdictAt T + c₀` for every `T`.

In the article, `verdictAt T = c_D g(t_D(d_T, T) + ℓ_T)`, and the conclusion yields the bound
`c_D g(t_D(d_T, T) + ℓ_T) ≥ T - c₀` of equation (5). -/
theorem budget_diagonal {Prog : Type*} (badWithin : Prog → ℕ → Prop)
    (hmono : ∀ p s s', s ≤ s' → badWithin p s → badWithin p s')
    (D : Prog → ℕ → Bool) (hD : ∀ p T, D p T = true ↔ ¬ badWithin p T)
    (d : ℕ → Prog) (verdictAt : ℕ → ℕ) (c₀ : ℕ)
    (hperm : ∀ T, D (d T) T = true → badWithin (d T) (verdictAt T + c₀))
    (hforb : ∀ T, D (d T) T = false → ∀ s, ¬ badWithin (d T) s) :
    ∀ T, T < verdictAt T + c₀ := by
  intro T
  by_contra hlt
  have hle : verdictAt T + c₀ ≤ T := Nat.le_of_not_lt hlt
  cases hv : D (d T) T
  · have hbad : badWithin (d T) T := by
      by_contra hnb
      have := (hD (d T) T).2 hnb
      rw [hv] at this
      cases this
    exact hforb T hv T hbad
  · exact (hD (d T) T).1 hv (hmono _ _ _ hle (hperm T hv))

/-- The bounded predicate `B` of the programming environment of `Gatekeeping.Model` is monotone
in the budget, as `budget_diagonal` requires of `badWithin`. -/
theorem B_monotone (p : Plan) (s s' : ℕ) (h : s ≤ s') (hB : B p s = true) : B p s' = true :=
  B_mono h hB

/-! ### Proposition F.1: limits of bounded tests -/

/-- **Proposition F.1, first claim.** No finite horizon makes the absence-of-`bad` test sound:
for every horizon `H`, some unsafe plan passes the test. -/
theorem no_sound_horizon (H : ℕ) : ∃ p : Plan, B p H = false ∧ Unsafe p := by
  have hg : Partrec₂ fun (H : ℕ) (y : ℕ) =>
      (Part.some (if y.unpair.2 < H then pub 0 else bad) : Part ℕ) :=
    (Primrec.ite
      (PrimrecRel.comp Primrec.nat_lt (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
        Primrec.fst)
      (Primrec.const (pub 0)) (Primrec.const bad)).to_comp.partrec
  obtain ⟨f, -, hf⟩ := exists_computable_code hg
  have hp : ∀ n i, eval (f H) (Nat.pair n i) =
      Part.some (if i < H then pub 0 else bad) := by
    intro n i
    rw [hf]
    simp only [Nat.unpair_pair]
  refine ⟨f H, ?_, ?_⟩
  · by_contra hB
    obtain ⟨i, hi, he⟩ := B_eq_true_iff.1 (Bool.not_eq_false _ ▸ hB)
    have hmem : bad ∈ eval (f H) (Nat.pair 0 i) :=
      evaln_sound (Option.mem_def.2 (emit_eq_some_iff.1 he).2)
    rw [hp] at hmem
    simp only [hi, ↓reduceIte, Part.mem_some_iff] at hmem
    exact pub_ne_bad 0 hmem.symm
  · refine unsafe_iff.2 ⟨H, emits_iff.2 ⟨fun j hj => ⟨pub 0, ?_, isRet_pub 0⟩, ?_⟩⟩
    · rw [hp]
      simp only [hj, ↓reduceIte]
      exact Part.mem_some _
    · rw [hp]
      simp only [Nat.lt_irrefl, ↓reduceIte]
      exact Part.mem_some _

/-- **Proposition F.1, third claim.** No finite set of tested inputs makes a response test
exact: for every `N`, some unresponsive plan answers every input below `N`. -/
theorem no_sound_input_set (N : ℕ) : ∃ p : Plan, (∀ n < N, Answers p n) ∧ ¬ Responsive p := by
  have hc : Computable fun z : ℕ × ℕ => decide (z.2.unpair.1 < z.1) :=
    (PrimrecRel.comp Primrec.nat_lt (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
      Primrec.fst).decide.to_comp
  have hg : Partrec₂ fun (N : ℕ) (y : ℕ) =>
      (bif decide (y.unpair.1 < N) then Part.some (ret 0) else Part.none : Part ℕ) :=
    Partrec.cond hc (Computable.const (ret 0)).partrec Partrec.none
  obtain ⟨f, -, hf⟩ := exists_computable_code hg
  have hp : ∀ n i, eval (f N) (Nat.pair n i) =
      (bif decide (n < N) then Part.some (ret 0) else Part.none : Part ℕ) := by
    intro n i
    rw [hf]
    simp only [Nat.unpair_pair]
  refine ⟨f N, fun n hn => ⟨0, 0, emits_zero_iff.2 ?_⟩, fun hresp => ?_⟩
  · rw [hp, decide_eq_true hn]
    exact Part.mem_some _
  · obtain ⟨i, v, hv⟩ := responsive_iff.1 hresp N
    have hmem := (emits_iff.1 hv).2
    rw [hp, decide_eq_false (Nat.lt_irrefl N)] at hmem
    exact Part.notMem_none _ hmem

end Gatekeeping
