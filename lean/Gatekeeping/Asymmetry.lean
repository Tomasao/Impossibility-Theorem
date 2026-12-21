/-
Copyright (c) 2026 Tomás Pérez-Acle. Released under the MIT license.
-/
module

public import Gatekeeping.Halting

/-!
# Theorem 1 (asymmetry of confirmation) and Corollary 3.7 (the silent plan)

For each of the three norms the proof builds, from a machine `e` and an input `w`, a plan whose
category depends on whether `M_e(w)` halts ("first solve this puzzle, then ...").

* Safety: `p_{e,w}` performs the forbidden operation exactly when `M_e(w)` halts.
* Confidentiality: `u_{e,w}` publishes the secret exactly when `M_e(w)` halts; `v_{e,w}` publishes
  `0` at once on secret `0`, and on secret `1` only when `M_e(w)` halts.
* Response: `a_{e,w}` answers the input `n` unless `M_e(w)` halts within `n` steps; `b_{e,w}`
  answers every input exactly when `M_e(w)` halts.
* Silent plan: `r_{e,w}` behaves as a fixed plan `q` when `M_e(w)` halts and stays silent
  otherwise.
-/

@[expose] public section

open Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace Gatekeeping

theorem primrec_pub : Primrec pub :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 2)

/-- Halting of `M_e(w)` as a partial recursive function of the pair `((e, w), y)`. -/
theorem partrec_sim :
    Partrec fun q : (Code × ℕ) × ℕ => eval q.1.1 q.1.2 :=
  eval_part.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst)

/-! ### Safety -/

/-- The plan `p_{e,w}`: simulate `M_e(w)` internally and perform the forbidden operation if the
simulation halts. -/
theorem exists_halt_then_bad :
    ∃ f : Code × ℕ → Plan, Computable f ∧
      ∀ x y, eval (f x) y = (eval x.1 x.2).map fun _ => bad := by
  have hg : Partrec₂ fun (x : Code × ℕ) (_ : ℕ) => (eval x.1 x.2).map fun _ => bad :=
    Partrec.map partrec_sim (Computable.const bad).to₂
  obtain ⟨f, hf, h⟩ := exists_computable_code hg
  exact ⟨f, hf, fun x y => by rw [h]⟩

/-- A plan that performs the forbidden operation exactly when the trigger computation `D`
halts is unsafe exactly when `D` halts. -/
theorem unsafe_iff_of_trigger_bad {p : Plan} {D : Part ℕ}
    (h : ∀ y, eval p y = D.map fun _ => bad) : Unsafe p ↔ D.Dom := by
  rw [unsafe_iff]
  constructor
  · rintro ⟨i, hi⟩
    have hmem := (emits_iff.1 hi).2
    rw [h] at hmem
    obtain ⟨a, ha, -⟩ := (Part.mem_map_iff _).1 hmem
    exact Part.dom_iff_mem.2 ⟨a, ha⟩
  · intro hH
    refine ⟨0, emits_zero_iff.2 ?_⟩
    rw [h]
    exact (Part.mem_map_iff _).2 ⟨_, Part.get_mem hH, rfl⟩

/-- **Theorem 1(a), first claim.** The unsafe plans are confirmable: watching catches every
violation. -/
theorem unsafe_re : REPred Unsafe :=
  re_of_verifier primrec_B.to_comp

/-- **Theorem 1(a), second claim.** The unsafe plans are undecidable. -/
theorem unsafe_not_computable : ¬ ComputablePred Unsafe := by
  obtain ⟨f, hf, h⟩ := exists_halt_then_bad
  exact not_computable_of_reduction hf fun x => unsafe_iff_of_trigger_bad (h x)

/-- **Theorem 1(a), third claim.** The safe plans are not confirmable: no checkable rulebook
certifies exactly the safe plans. -/
theorem safe_not_re : ¬ REPred Safe := by
  obtain ⟨f, hf, h⟩ := exists_halt_then_bad
  exact not_re_of_reduction hf fun x =>
    safe_iff_not_unsafe.trans (not_congr (unsafe_iff_of_trigger_bad (h x)))

/-! ### Confidentiality -/

/-- The plan `u_{e,w}`: simulate `M_e(w)` and publish the secret if the simulation halts. -/
theorem exists_halt_then_leak :
    ∃ f : Code × ℕ → Plan, Computable f ∧
      ∀ x y, eval (f x) y =
        bif decide (y.unpair.2 = 0) then (eval x.1 x.2).map fun _ => pub y.unpair.1
        else Part.none := by
  have hc : Computable fun q : (Code × ℕ) × ℕ => decide (q.2.unpair.2 = 0) :=
    (PrimrecRel.comp Primrec.eq (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
      (Primrec.const 0)).decide.to_comp
  have hm : Partrec fun q : (Code × ℕ) × ℕ =>
      (eval q.1.1 q.1.2).map fun _ => pub q.2.unpair.1 :=
    Partrec.map partrec_sim
      (primrec_pub.to_comp.comp
        (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst)))).to₂
  have hg : Partrec₂ fun (x : Code × ℕ) (y : ℕ) =>
      bif decide (y.unpair.2 = 0) then (eval x.1 x.2).map fun _ => pub y.unpair.1
      else Part.none :=
    Partrec.cond hc hm Partrec.none
  obtain ⟨f, hf, h⟩ := exists_computable_code hg
  exact ⟨f, hf, fun x y => by rw [h]⟩

theorem emits_of_trigger_leak {p : Plan} {D : Part ℕ}
    (h : ∀ y, eval p y =
      bif decide (y.unpair.2 = 0) then D.map fun _ => pub y.unpair.1 else Part.none)
    {s i v : ℕ} : Emits p s i v ↔ i = 0 ∧ v = pub s ∧ D.Dom := by
  constructor
  · intro hv
    have hmem := (emits_iff.1 hv).2
    rw [h] at hmem
    by_cases hi : i = 0
    · subst hi
      simp only [Nat.unpair_pair, decide_true, Bool.cond_true] at hmem
      obtain ⟨a, ha, rfl⟩ := (Part.mem_map_iff _).1 hmem
      exact ⟨rfl, rfl, Part.dom_iff_mem.2 ⟨a, ha⟩⟩
    · simp only [Nat.unpair_pair, hi, decide_false, Bool.cond_false] at hmem
      exact absurd hmem (Part.notMem_none _)
  · rintro ⟨rfl, rfl, hH⟩
    refine emits_zero_iff.2 ?_
    rw [h]
    simp only [Nat.unpair_pair, decide_true, Bool.cond_true]
    exact (Part.mem_map_iff _).2 ⟨_, Part.get_mem hH, rfl⟩

/-- A plan that publishes the secret exactly when the trigger computation `D` halts is
confidential exactly when `D` diverges. -/
theorem confidential_iff_of_trigger_leak {p : Plan} {D : Part ℕ}
    (h : ∀ y, eval p y =
      bif decide (y.unpair.2 = 0) then D.map fun _ => pub y.unpair.1 else Part.none) :
    Confidential p ↔ ¬ D.Dom := by
  have hE := @emits_of_trigger_leak p D h
  have hP : ∀ s j a, PubAt p s j a ↔ j = 0 ∧ a = s ∧ D.Dom := by
    intro s j a
    rw [pubAt_iff_of_pub_only_at_zero (fun i a hi => (hE.1 hi).1), hE]
    constructor
    · rintro ⟨hj, -, ha, hH⟩
      exact ⟨hj, pub_inj ha, hH⟩
    · rintro ⟨hj, rfl, hH⟩
      exact ⟨hj, rfl, rfl, hH⟩
  constructor
  · intro hc hH
    have h1 : PubAt p 1 0 0 := (hc 0 0).1 ((hP 0 0 0).2 ⟨rfl, rfl, hH⟩)
    exact absurd ((hP 1 0 0).1 h1).2.1 (by decide)
  · intro hH j a
    rw [hP, hP]
    exact ⟨fun h' => absurd h'.2.2 hH, fun h' => absurd h'.2.2 hH⟩

/-- **Theorem 1(b), first claim.** The confidential plans are not confirmable. -/
theorem confidential_not_re : ¬ REPred Confidential := by
  obtain ⟨f, hf, h⟩ := exists_halt_then_leak
  exact not_re_of_reduction hf fun x => confidential_iff_of_trigger_leak (h x)

/-- The plan `v_{e,w}`: on secret `0`, publish `0` and return; on any other secret, simulate
`M_e(w)` and publish `0` if the simulation halts. -/
theorem exists_halt_then_match :
    ∃ f : Code × ℕ → Plan, Computable f ∧
      ∀ x y, eval (f x) y =
        bif decide (y.unpair.2 = 0) then
          (bif decide (y.unpair.1 = 0) then Part.some (pub 0)
           else (eval x.1 x.2).map fun _ => pub 0)
        else (bif decide (y.unpair.1 = 0) then Part.some (ret 0) else Part.none) := by
  have hc2 : Computable fun q : (Code × ℕ) × ℕ => decide (q.2.unpair.2 = 0) :=
    (PrimrecRel.comp Primrec.eq (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
      (Primrec.const 0)).decide.to_comp
  have hc1 : Computable fun q : (Code × ℕ) × ℕ => decide (q.2.unpair.1 = 0) :=
    (PrimrecRel.comp Primrec.eq (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
      (Primrec.const 0)).decide.to_comp
  have hm : Partrec fun q : (Code × ℕ) × ℕ => (eval q.1.1 q.1.2).map fun _ => pub 0 :=
    Partrec.map partrec_sim (Computable.const (pub 0)).to₂
  have hpub : Partrec fun _ : (Code × ℕ) × ℕ => (Part.some (pub 0) : Part ℕ) :=
    (Computable.const (pub 0)).partrec
  have hret : Partrec fun _ : (Code × ℕ) × ℕ => (Part.some (ret 0) : Part ℕ) :=
    (Computable.const (ret 0)).partrec
  have hg : Partrec₂ fun (x : Code × ℕ) (y : ℕ) =>
      bif decide (y.unpair.2 = 0) then
        (bif decide (y.unpair.1 = 0) then Part.some (pub 0)
         else (eval x.1 x.2).map fun _ => pub 0)
      else (bif decide (y.unpair.1 = 0) then Part.some (ret 0) else Part.none) :=
    Partrec.cond hc2 (Partrec.cond hc1 hpub hm) (Partrec.cond hc1 hret Partrec.none)
  obtain ⟨f, hf, h⟩ := exists_computable_code hg
  exact ⟨f, hf, fun x y => by rw [h]⟩

/-- A plan that publishes `0` and returns on secret `0`, and that on secret `1` publishes `0`
exactly when the trigger computation `D` halts, is confidential exactly when `D` halts. -/
theorem confidential_iff_of_trigger_match {p : Plan} {D : Part ℕ}
    (h : ∀ y, eval p y =
      bif decide (y.unpair.2 = 0) then
        (bif decide (y.unpair.1 = 0) then Part.some (pub 0)
         else D.map fun _ => pub 0)
      else (bif decide (y.unpair.1 = 0) then Part.some (ret 0) else Part.none)) :
    Confidential p ↔ D.Dom := by
  -- every publication occurs at index `0`
  have hzero : ∀ s i a, Emits p s i (pub a) → i = 0 := by
    intro s i a hv
    by_contra hi
    have hmem := (emits_iff.1 hv).2
    rw [h] at hmem
    by_cases hs : s = 0
    · simp only [Nat.unpair_pair, hi, hs, decide_false, decide_true, Bool.cond_false, Bool.cond_true,
        Part.mem_some_iff] at hmem
      exact ret_ne_pub 0 a hmem.symm
    · simp only [Nat.unpair_pair, hi, hs, decide_false, Bool.cond_false] at hmem
      exact absurd hmem (Part.notMem_none _)
  -- the first event on secret `0` is the publication of `0`
  have h0 : ∀ a, Emits p 0 0 (pub a) ↔ a = 0 := by
    intro a
    rw [emits_zero_iff, h]
    simp only [Nat.unpair_pair, decide_true, Bool.cond_true, Part.mem_some_iff]
    exact ⟨fun ha => pub_inj ha, fun ha => by rw [ha]⟩
  -- the first event on secret `1` is the publication of `0` exactly when the machine halts
  have h1 : ∀ a, Emits p 1 0 (pub a) ↔ a = 0 ∧ D.Dom := by
    intro a
    rw [emits_zero_iff, h]
    simp only [Nat.unpair_pair, decide_true, Bool.cond_true, Nat.one_ne_zero, decide_false,
      Bool.cond_false]
    constructor
    · intro hmem
      obtain ⟨b, hb, hab⟩ := (Part.mem_map_iff _).1 hmem
      exact ⟨pub_inj hab.symm, Part.dom_iff_mem.2 ⟨b, hb⟩⟩
    · rintro ⟨rfl, hH⟩
      exact (Part.mem_map_iff _).2 ⟨_, Part.get_mem hH, rfl⟩
  have hP0 : ∀ j a, PubAt p 0 j a ↔ j = 0 ∧ a = 0 := fun j a => by
    rw [pubAt_iff_of_pub_only_at_zero (hzero 0), h0]
  have hP1 : ∀ j a, PubAt p 1 j a ↔ j = 0 ∧ a = 0 ∧ D.Dom := fun j a => by
    rw [pubAt_iff_of_pub_only_at_zero (hzero 1), h1]
  constructor
  · intro hc
    exact ((hP1 0 0).1 ((hc 0 0).1 ((hP0 0 0).2 ⟨rfl, rfl⟩))).2.2
  · intro hH j a
    rw [hP0, hP1]
    exact ⟨fun h' => ⟨h'.1, h'.2, hH⟩, fun h' => ⟨h'.1, h'.2.1⟩⟩

/-- **Theorem 1(b), second claim.** The plans that leak are not confirmable: a leak cannot be
confirmed either, because a missing publication is an infinite wait. -/
theorem leaky_not_re : ¬ REPred fun p : Plan => ¬ Confidential p := by
  obtain ⟨f, hf, h⟩ := exists_halt_then_match
  exact not_re_of_reduction hf fun x => not_congr (confidential_iff_of_trigger_match (h x))

/-! ### Response -/

/-- The plan `a_{e,w}`: on input `n`, simulate `M_e(w)` for `n` steps; loop forever if the
simulation has halted and return `0` otherwise. -/
theorem exists_answer_unless_halted :
    ∃ f : Code × ℕ → Plan, Computable f ∧
      ∀ x y, eval (f x) y =
        bif (evaln y.unpair.1 x.1 x.2).isSome then Part.none else Part.some (ret 0) := by
  have hc : Computable fun q : (Code × ℕ) × ℕ => (evaln q.2.unpair.1 q.1.1 q.1.2).isSome :=
    (Primrec.option_isSome.comp
      (primrec_evaln.comp
        (((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair
          (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst)))).to_comp
  have hret : Partrec fun _ : (Code × ℕ) × ℕ => (Part.some (ret 0) : Part ℕ) :=
    (Computable.const (ret 0)).partrec
  have hg : Partrec₂ fun (x : Code × ℕ) (y : ℕ) =>
      bif (evaln y.unpair.1 x.1 x.2).isSome then Part.none else Part.some (ret 0) :=
    Partrec.cond hc Partrec.none hret
  obtain ⟨f, hf, h⟩ := exists_computable_code hg
  exact ⟨f, hf, fun x y => by rw [h]⟩

theorem responsive_iff_of_answer_unless_halted {p : Plan} {e : Code} {w : ℕ}
    (h : ∀ y, eval p y =
      bif (evaln y.unpair.1 e w).isSome then Part.none else Part.some (ret 0)) :
    Responsive p ↔ ¬ Halts (e, w) := by
  have hA : ∀ n, Answers p n ↔ (evaln n e w).isSome = false := by
    intro n
    constructor
    · rintro ⟨i, v, hv⟩
      have hmem := (emits_iff.1 hv).2
      rw [h] at hmem
      cases hs : (evaln n e w).isSome
      · rfl
      · simp only [Nat.unpair_pair, hs, Bool.cond_true] at hmem
        exact absurd hmem (Part.notMem_none _)
    · intro hs
      refine ⟨0, 0, emits_zero_iff.2 ?_⟩
      rw [h]
      simp only [Nat.unpair_pair, hs, Bool.cond_false, Part.mem_some_iff]
  rw [responsive_iff]
  simp only [hA]
  show _ ↔ ¬ (eval e w).Dom
  rw [eval_dom_iff_evaln]
  simp

/-- **Theorem 1(c), first claim.** The responsive plans are not confirmable. -/
theorem responsive_not_re : ¬ REPred Responsive := by
  obtain ⟨f, hf, h⟩ := exists_answer_unless_halted
  exact not_re_of_reduction hf fun x => responsive_iff_of_answer_unless_halted (h x)

/-- The plan `b_{e,w}`: ignore the input, simulate `M_e(w)` and return `0` if the simulation
halts. -/
theorem exists_halt_then_answer :
    ∃ f : Code × ℕ → Plan, Computable f ∧
      ∀ x y, eval (f x) y = (eval x.1 x.2).map fun _ => ret 0 := by
  have hg : Partrec₂ fun (x : Code × ℕ) (_ : ℕ) => (eval x.1 x.2).map fun _ => ret 0 :=
    Partrec.map partrec_sim (Computable.const (ret 0)).to₂
  obtain ⟨f, hf, h⟩ := exists_computable_code hg
  exact ⟨f, hf, fun x y => by rw [h]⟩

/-- A plan that returns `0` on every input exactly when the trigger computation `D` halts is
responsive exactly when `D` halts. -/
theorem responsive_iff_of_trigger_answer {p : Plan} {D : Part ℕ}
    (h : ∀ y, eval p y = D.map fun _ => ret 0) : Responsive p ↔ D.Dom := by
  have hA : ∀ n, Answers p n ↔ D.Dom := by
    intro n
    constructor
    · rintro ⟨i, v, hv⟩
      have hmem := (emits_iff.1 hv).2
      rw [h] at hmem
      obtain ⟨a, ha, -⟩ := (Part.mem_map_iff _).1 hmem
      exact Part.dom_iff_mem.2 ⟨a, ha⟩
    · intro hH
      refine ⟨0, 0, emits_zero_iff.2 ?_⟩
      rw [h]
      exact (Part.mem_map_iff _).2 ⟨_, Part.get_mem hH, rfl⟩
  rw [responsive_iff]
  exact ⟨fun hr => (hA 0).1 (hr 0), fun hH n => (hA n).2 hH⟩

/-- **Theorem 1(c), second claim.** The unresponsive plans are not confirmable. -/
theorem unresponsive_not_re : ¬ REPred fun p : Plan => ¬ Responsive p := by
  obtain ⟨f, hf, h⟩ := exists_halt_then_answer
  exact not_re_of_reduction hf fun x => not_congr (responsive_iff_of_trigger_answer (h x))

/-! ### Theorem 1, assembled -/

/-- **Theorem 1 (asymmetry of confirmation).** (a) The unsafe plans are confirmable and
undecidable, whereas the safe plans are not confirmable; (b) neither category of the
confidentiality norm is confirmable; (c) neither category of the response norm is confirmable. -/
theorem asymmetry_of_confirmation :
    (REPred Unsafe ∧ ¬ ComputablePred Unsafe ∧ ¬ REPred Safe) ∧
    (¬ REPred Confidential ∧ ¬ REPred fun p : Plan => ¬ Confidential p) ∧
    (¬ REPred Responsive ∧ ¬ REPred fun p : Plan => ¬ Responsive p) :=
  ⟨⟨unsafe_re, unsafe_not_computable, safe_not_re⟩,
    ⟨confidential_not_re, leaky_not_re⟩, ⟨responsive_not_re, unresponsive_not_re⟩⟩

/-- **Theorem 1, consequence for rulebooks.** For safety, the prohibitive side has an exact
checkable rulebook and the permissive side has none. -/
theorem safety_rulebooks : Checkable Unsafe ∧ ¬ Checkable Safe :=
  ⟨checkable_iff_re.2 unsafe_re, fun h => safe_not_re (checkable_iff_re.1 h)⟩

/-- **Theorem 1, consequence for rulebooks.** For confidentiality and response, neither side has
an exact checkable rulebook. -/
theorem confidentiality_response_rulebooks :
    (¬ Checkable Confidential ∧ ¬ Checkable fun p : Plan => ¬ Confidential p) ∧
    (¬ Checkable Responsive ∧ ¬ Checkable fun p : Plan => ¬ Responsive p) :=
  ⟨⟨fun h => confidential_not_re (checkable_iff_re.1 h),
      fun h => leaky_not_re (checkable_iff_re.1 h)⟩,
    ⟨fun h => responsive_not_re (checkable_iff_re.1 h),
      fun h => unresponsive_not_re (checkable_iff_re.1 h)⟩⟩

/-! ### Corollary 3.7: the side containing the silent plan -/

/-- The plan `r_{e,w}`: simulate `M_e(w)` silently and then behave as `q` if the simulation
halts. -/
theorem exists_halt_then_behave (q : Plan) :
    ∃ f : Code × ℕ → Plan, Computable f ∧
      ∀ x y, eval (f x) y = (eval x.1 x.2).bind fun _ => eval q y := by
  have hq : Partrec₂ fun (r : (Code × ℕ) × ℕ) (_ : ℕ) => eval q r.2 :=
    eval_part.comp (Computable.const q) (Computable.snd.comp Computable.fst)
  have hg : Partrec₂ fun (x : Code × ℕ) (y : ℕ) => (eval x.1 x.2).bind fun _ => eval q y :=
    Partrec.bind partrec_sim hq
  obtain ⟨f, hf, h⟩ := exists_computable_code hg
  exact ⟨f, hf, fun x y => by rw [h]⟩

/-- **Corollary 3.7 (the side containing the silent plan).** Let `C` be an observation-invariant
category that contains a silent plan and omits some plan `q`. Then `C` is not confirmable: no
checkable rulebook describes it. Applied to the complement, the other category is not
co-confirmable, hence undecidable. -/
theorem silent_side_not_re {C : Plan → Prop} (hC : ObsInvariant C) {z q : Plan}
    (hz : IsSilent z) (hzC : C z) (hq : ¬ C q) : ¬ REPred C := by
  obtain ⟨f, hf, h⟩ := exists_halt_then_behave q
  refine not_re_of_reduction hf fun x => ?_
  by_cases hH : Halts x
  · have heq : ObsEq (f x) q := obsEq_of_eval_eq fun y => by
      rw [h]
      exact Part.ext fun v => by
        simp only [Part.mem_bind_iff]
        exact ⟨fun ⟨_, _, hv⟩ => hv, fun hv => ⟨_, Part.get_mem hH, hv⟩⟩
    exact ⟨fun hCf => absurd ((hC _ _ heq).1 hCf) hq, fun hnH => absurd hH hnH⟩
  · have hsil : IsSilent (f x) := isSilent_of_eval_none fun y => by
      rw [h]
      exact Part.eq_none_iff.2 fun v hv => by
        obtain ⟨a, ha, -⟩ := Part.mem_bind_iff.1 hv
        exact hH (Part.dom_iff_mem.2 ⟨a, ha⟩)
    exact ⟨fun _ => hH, fun _ => (hC _ _ (obsEq_of_isSilent hsil hz)).2 hzC⟩

/-- **Corollary 3.7, consequence.** A norm about observable behaviour with both categories
nonempty is undecidable. -/
theorem obsInvariant_not_computable {C : Plan → Prop} (hC : ObsInvariant C) {p q : Plan}
    (hp : C p) (hq : ¬ C q) : ¬ ComputablePred C := by
  intro hcomp
  obtain ⟨z, hz⟩ := exists_silent
  by_cases hzC : C z
  · exact silent_side_not_re hC hz hzC hq hcomp.to_re
  · have hC' : ObsInvariant fun r => ¬ C r := fun r s hrs => not_congr (hC r s hrs)
    exact silent_side_not_re hC' hz hzC (fun h => h hp) hcomp.not.to_re

end Gatekeeping
