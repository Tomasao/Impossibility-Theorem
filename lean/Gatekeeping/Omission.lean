/-
Copyright (c) 2026 Tomás Pérez-Acle. Released under the MIT license.
-/
module

public import Gatekeeping.Asymmetry

/-!
# Proposition 3.10 (rulebook-sized omissions): the self-referential plan

For a sound checkable rulebook with verifier `V`, Kleene's recursion theorem
(`Nat.Partrec.Code.fixed_point₂`) yields a plan `q` that searches for a certificate of itself and
then acts against the certified category. Soundness forces the search to fail, so `q` belongs to
the category and the rulebook omits it.

The five theorems below cover the five categories that are not confirmable. They establish the
existence and the membership of the omitted plan. The length bound `n + O(1)` of the proposition
concerns code size and lies outside this formalization.

In the response case the plan runs a bounded search: on input `n` it tests the certificates
`c ≤ n`, which keeps the search terminating.
-/

@[expose] public section

open Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace Gatekeeping

/-- The unbounded search for a certificate: the first index accepted by `g`, if there is one. -/
def search (g : ℕ → Bool) : Part ℕ := Nat.rfind (g : ℕ →. Bool)

/-- The unbounded search for a certificate halts exactly when a certificate exists. -/
theorem search_dom {g : ℕ → Bool} : (search g).Dom ↔ ∃ c, g c = true := by
  unfold search
  rw [Nat.rfind_dom]
  constructor
  · rintro ⟨n, hn, -⟩
    exact ⟨n, by simpa using hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by simpa using hn, fun _ => trivial⟩

/-- The index returned by the search is accepted. -/
theorem search_spec {g : ℕ → Bool} {k : ℕ} (h : k ∈ search g) : g k = true := by
  have h' := Nat.rfind_spec h
  simpa using h'

/-- The search is partial recursive in its parameter. -/
theorem partrec_search {α : Type*} [Primcodable α] {W : α → ℕ → Bool} (hW : Computable₂ W) :
    Partrec fun a => search (W a) :=
  Partrec.rfind hW.partrec₂

/-- The search of a plan for a certificate of the plan named by the first component. -/
theorem partrec_search_fst {V : Plan → ℕ → Bool} (hV : Computable₂ V) :
    Partrec fun r : Plan × ℕ => search (V r.1) :=
  partrec_search
    (show Computable₂ fun (r : Plan × ℕ) (c : ℕ) => V r.1 c from
      hV.comp (Computable.fst.comp Computable.fst) Computable.snd)

theorem eq_false_of_not_exists {V : Plan → ℕ → Bool} {q : Plan}
    (h : ¬ ∃ c, V q c = true) (c : ℕ) : V q c = false :=
  Bool.eq_false_iff.2 fun hc => h ⟨c, hc⟩

/-- **Proposition 3.10, safety.** Every sound checkable rulebook for the safe plans omits a safe
plan: the plan that searches for a certificate of itself and performs the forbidden operation if
it finds one. -/
theorem omission_safe {V : Plan → ℕ → Bool} (hV : Computable₂ V)
    (hsound : ∀ p c, V p c = true → Safe p) : ∃ q : Plan, Safe q ∧ ∀ c, V q c = false := by
  have hf : Partrec₂ fun (q : Plan) (_ : ℕ) =>
      (search (V q)).map fun _ => bad :=
    Partrec.map (partrec_search_fst hV) (Computable.const bad).to₂
  obtain ⟨q, hq⟩ := fixed_point₂ hf
  have hq' : ∀ y, eval q y = (search (V q)).map fun _ => bad :=
    fun y => congrFun hq y
  have key : Unsafe q ↔ ∃ c, V q c = true :=
    (unsafe_iff_of_trigger_bad hq').trans search_dom
  have hno : ¬ ∃ c, V q c = true := by
    rintro ⟨c, hc⟩
    exact safe_iff_not_unsafe.1 (hsound q c hc) (key.2 ⟨c, hc⟩)
  exact ⟨q, safe_iff_not_unsafe.2 fun hu => hno (key.1 hu), eq_false_of_not_exists hno⟩

/-- **Proposition 3.10, permitted confidentiality.** Every sound checkable rulebook for the
confidential plans omits a confidential plan: the plan that publishes the secret if it finds a
certificate of itself. -/
theorem omission_confidential {V : Plan → ℕ → Bool} (hV : Computable₂ V)
    (hsound : ∀ p c, V p c = true → Confidential p) :
    ∃ q : Plan, Confidential q ∧ ∀ c, V q c = false := by
  have hc : Computable fun r : Plan × ℕ => decide (r.2.unpair.2 = 0) :=
    (PrimrecRel.comp Primrec.eq (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
      (Primrec.const 0)).decide.to_comp
  have hm : Partrec fun r : Plan × ℕ =>
      (search (V r.1)).map fun _ => pub r.2.unpair.1 :=
    Partrec.map (partrec_search_fst hV)
      (primrec_pub.to_comp.comp
        (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst)))).to₂
  have hf : Partrec₂ fun (q : Plan) (y : ℕ) =>
      bif decide (y.unpair.2 = 0) then
        (search (V q)).map fun _ => pub y.unpair.1
      else Part.none :=
    Partrec.cond hc hm Partrec.none
  obtain ⟨q, hq⟩ := fixed_point₂ hf
  have key : Confidential q ↔ ¬ ∃ c, V q c = true :=
    (confidential_iff_of_trigger_leak fun y => congrFun hq y).trans (not_congr search_dom)
  have hno : ¬ ∃ c, V q c = true := by
    rintro ⟨c, hc⟩
    exact key.1 (hsound q c hc) ⟨c, hc⟩
  exact ⟨q, key.2 hno, eq_false_of_not_exists hno⟩

/-- **Proposition 3.10, forbidden confidentiality.** Every sound checkable rulebook for the
plans that leak omits a plan that leaks: on secret `0` it publishes `0` and returns; on secret
`1` it publishes `0` only if it finds a certificate of itself. -/
theorem omission_leaky {V : Plan → ℕ → Bool} (hV : Computable₂ V)
    (hsound : ∀ p c, V p c = true → ¬ Confidential p) :
    ∃ q : Plan, ¬ Confidential q ∧ ∀ c, V q c = false := by
  have hc2 : Computable fun r : Plan × ℕ => decide (r.2.unpair.2 = 0) :=
    (PrimrecRel.comp Primrec.eq (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
      (Primrec.const 0)).decide.to_comp
  have hc1 : Computable fun r : Plan × ℕ => decide (r.2.unpair.1 = 0) :=
    (PrimrecRel.comp Primrec.eq (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
      (Primrec.const 0)).decide.to_comp
  have hm : Partrec fun r : Plan × ℕ =>
      (search (V r.1)).map fun _ => pub 0 :=
    Partrec.map (partrec_search_fst hV) (Computable.const (pub 0)).to₂
  have hpub : Partrec fun _ : Plan × ℕ => (Part.some (pub 0) : Part ℕ) :=
    (Computable.const (pub 0)).partrec
  have hret : Partrec fun _ : Plan × ℕ => (Part.some (ret 0) : Part ℕ) :=
    (Computable.const (ret 0)).partrec
  have hf : Partrec₂ fun (q : Plan) (y : ℕ) =>
      bif decide (y.unpair.2 = 0) then
        (bif decide (y.unpair.1 = 0) then Part.some (pub 0)
         else (search (V q)).map fun _ => pub 0)
      else (bif decide (y.unpair.1 = 0) then Part.some (ret 0) else Part.none) :=
    Partrec.cond hc2 (Partrec.cond hc1 hpub hm) (Partrec.cond hc1 hret Partrec.none)
  obtain ⟨q, hq⟩ := fixed_point₂ hf
  have key : Confidential q ↔ ∃ c, V q c = true :=
    (confidential_iff_of_trigger_match fun y => congrFun hq y).trans search_dom
  have hno : ¬ ∃ c, V q c = true := by
    rintro ⟨c, hc⟩
    exact hsound q c hc (key.2 ⟨c, hc⟩)
  exact ⟨q, fun hconf => hno (key.1 hconf), eq_false_of_not_exists hno⟩

/-- **Proposition 3.10, forbidden response.** Every sound checkable rulebook for the unresponsive
plans omits an unresponsive plan: the plan that returns `0` only if it finds a certificate of
itself. -/
theorem omission_unresponsive {V : Plan → ℕ → Bool} (hV : Computable₂ V)
    (hsound : ∀ p c, V p c = true → ¬ Responsive p) :
    ∃ q : Plan, ¬ Responsive q ∧ ∀ c, V q c = false := by
  have hf : Partrec₂ fun (q : Plan) (_ : ℕ) =>
      (search (V q)).map fun _ => ret 0 :=
    Partrec.map (partrec_search_fst hV) (Computable.const (ret 0)).to₂
  obtain ⟨q, hq⟩ := fixed_point₂ hf
  have key : Responsive q ↔ ∃ c, V q c = true :=
    (responsive_iff_of_trigger_answer fun y => congrFun hq y).trans search_dom
  have hno : ¬ ∃ c, V q c = true := by
    rintro ⟨c, hc⟩
    exact hsound q c hc (key.2 ⟨c, hc⟩)
  exact ⟨q, fun hresp => hno (key.1 hresp), eq_false_of_not_exists hno⟩

/-- **Proposition 3.10, permitted response.** Every sound checkable rulebook for the responsive
plans omits a responsive plan. On input `n` the plan tests the certificates `c ≤ n` of itself; it
loops forever if one of them is accepted and returns `0` otherwise. The bounded search keeps the
plan total whenever the rulebook rejects it. -/
theorem omission_responsive {V : Plan → ℕ → Bool} (hV : Computable₂ V)
    (hsound : ∀ p c, V p c = true → Responsive p) :
    ∃ q : Plan, Responsive q ∧ ∀ c, V q c = false := by
  -- first certificate index `k ≤ n` that is accepted, or `n` itself
  have hstop : Computable₂ fun (r : Plan × ℕ) (c : ℕ) => V r.1 c || decide (c = r.2.unpair.1) :=
    Primrec.or.to_comp.comp
      (show Computable fun z : (Plan × ℕ) × ℕ => V z.1.1 z.2 from
        hV.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (PrimrecRel.comp Primrec.eq Primrec.snd
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))).decide.to_comp
  have hfind : Partrec fun r : Plan × ℕ =>
      search fun c => V r.1 c || decide (c = r.2.unpair.1) :=
    partrec_search hstop
  have hbody : Partrec₂ fun (r : Plan × ℕ) (k : ℕ) =>
      (bif V r.1 k then Part.none else Part.some (ret 0) : Part ℕ) :=
    Partrec.cond
      (show Computable fun z : (Plan × ℕ) × ℕ => V z.1.1 z.2 from
        hV.comp (Computable.fst.comp Computable.fst) Computable.snd)
      Partrec.none (Computable.const (ret 0)).partrec
  have hf : Partrec₂ fun (q : Plan) (y : ℕ) =>
      (search fun c => V q c || decide (c = y.unpair.1)).bind fun k =>
        (bif V q k then Part.none else Part.some (ret 0) : Part ℕ) :=
    Partrec.bind hfind hbody
  obtain ⟨q, hq⟩ := fixed_point₂ hf
  have hq' : ∀ n i, eval q (Nat.pair n i) =
      (search fun c => V q c || decide (c = n)).bind fun k =>
        (bif V q k then Part.none else Part.some (ret 0) : Part ℕ) := by
    intro n i
    rw [hq]
    simp only [Nat.unpair_pair]
  -- the bounded search always stops
  have hdom : ∀ n, (search fun c => V q c || decide (c = n)).Dom := fun n =>
    search_dom.2 ⟨n, by simp⟩
  -- if some certificate `c₀` is accepted, the input `c₀` is never answered
  have hstuck : ∀ c₀, V q c₀ = true → ¬ Answers q c₀ := by
    rintro c₀ hc₀ ⟨i, v, hv⟩
    have hmem := (emits_iff.1 hv).2
    rw [hq'] at hmem
    obtain ⟨k, hk, hkv⟩ := Part.mem_bind_iff.1 hmem
    have hspec := search_spec hk
    have hVk : V q k = true := by
      rcases Bool.or_eq_true_iff.1 hspec with h | h
      · exact h
      · rw [of_decide_eq_true h]; exact hc₀
    rw [hVk] at hkv
    exact Part.notMem_none _ hkv
  have hno : ¬ ∃ c, V q c = true := by
    rintro ⟨c, hc⟩
    exact hstuck c hc (responsive_iff.1 (hsound q c hc) c)
  refine ⟨q, responsive_iff.2 fun n => ⟨0, 0, emits_zero_iff.2 ?_⟩, eq_false_of_not_exists hno⟩
  rw [hq']
  refine Part.mem_bind_iff.2 ⟨_, Part.get_mem (hdom n), ?_⟩
  rw [eq_false_of_not_exists hno]
  exact Part.mem_some _

end Gatekeeping
