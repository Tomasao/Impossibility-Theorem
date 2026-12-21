/-
Copyright (c) 2026 Tomás Pérez-Acle. Released under the MIT license.
-/
module

public import Gatekeeping.Asymmetry

/-!
# Theorem 2: the confirmable behaviour-judging categories

An observation-invariant category `C` of plans is confirmable exactly when it is the set of
plans that extend some pattern of a recursively enumerable set of finite observation patterns
(`confirmable_iff_patterns`).

* A *finite observation pattern* (`Pattern`) is a finite record of observed events, stored as a
  list of entries "on input `n`, the `i`-th event is `e`".
* `upward_closed` is condition (i): a confirmable category is closed under observational
  extension.
* `exists_finite_below` is condition (ii): every member of a confirmable category extends a
  finitely observable member.
* `exists_realize` is Lemma 3.6(i): a plan realising a pattern is generated computably from the
  pattern. Lemma 3.6(ii), the replay constructions, is carried by `obsFn` (the event stream of a
  plan as a partial recursive function) together with `exists_computable_code`.
-/

@[expose] public section

open Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace Gatekeeping

/-! ### Replaying the events of a plan -/

/-- The observable behaviour of `p` as a partial recursive function: on the pair `(n, i)` it
returns the `i`-th event of the run of `p` on input `n`, and it is undefined when that event
does not exist. A plan that computes `obsFn p` replays the events of `p`. -/
def obsFn (p : Plan) (y : ℕ) : Part ℕ :=
  Nat.rfindOpt fun t => emit t p y.unpair.1 y.unpair.2

theorem mem_obsFn {p : Plan} {y e : ℕ} : e ∈ obsFn p y ↔ Emits p y.unpair.1 y.unpair.2 e :=
  Nat.rfindOpt_mono fun h hm => Option.mem_def.2 (emit_mono h (Option.mem_def.1 hm))

theorem mem_obsFn_pair {p : Plan} {n i e : ℕ} : e ∈ obsFn p (Nat.pair n i) ↔ Emits p n i e := by
  rw [mem_obsFn, Nat.unpair_pair]

theorem partrec_obsFn (p : Plan) : Partrec (obsFn p) := by
  have h : Computable₂ fun (y t : ℕ) => emit t p y.unpair.1 y.unpair.2 :=
    (primrec_emit.comp
      ((Primrec.snd.pair (Primrec.const p)).pair
        ((Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)).pair
          (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))))).to_comp
  exact Partrec.rfindOpt h

/-- A plan that replays the events of `p` is observationally equivalent to `p`. -/
theorem obsEq_of_eval_eq_obsFn {r p : Plan} (h : ∀ y, eval r y = obsFn p y) : ObsEq r p := by
  intro n i e
  rw [emits_iff]
  simp only [h, mem_obsFn_pair]
  exact ⟨fun h' => h'.2, fun he => ⟨fun j hj => he.earlier hj, he⟩⟩

theorem isSome_evaln_mono {k k' : ℕ} {c : Code} {w : ℕ} (h : k ≤ k')
    (hk : (evaln k c w).isSome = true) : (evaln k' c w).isSome = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hk
  rw [Option.mem_def.1 (evaln_mono h (Option.mem_def.2 hx))]
  rfl

/-! ### Condition (i): closure under observational extension -/

/-- **Theorem 2, condition (i).** A confirmable observation-invariant category is closed under
observational extension. Otherwise the plan that replays `p` and switches to `q` once a hidden
simulation of `M_e(w)` halts would reduce the complement of the halting set to the category. -/
theorem upward_closed {C : Plan → Prop} (hC : ObsInvariant C) (hre : REPred C) {p q : Plan}
    (hp : C p) (hpq : ObsLe p q) : C q := by
  by_contra hq
  have hF : Partrec fun r : (Code × ℕ) × ℕ => obsFn p r.2 :=
    (partrec_obsFn p).comp Computable.snd
  have hq2 : Partrec₂ fun (r : (Code × ℕ) × ℕ) (_ : ℕ) => obsFn q r.2 :=
    (partrec_obsFn q).comp (Computable.snd.comp Computable.fst)
  have hG : Partrec fun r : (Code × ℕ) × ℕ => (eval r.1.1 r.1.2).bind fun _ => obsFn q r.2 :=
    Partrec.bind partrec_sim hq2
  obtain ⟨k, hk, hkspec⟩ := Partrec.merge hF hG (by
    intro r x hx y hy
    obtain ⟨_, _, hy'⟩ := Part.mem_bind_iff.1 hy
    exact (hpq _ _ _ (mem_obsFn.1 hx)).unique (mem_obsFn.1 hy'))
  obtain ⟨f, hf, hfspec⟩ := exists_computable_code (g := fun x y => k (x, y)) hk.to₂
  refine not_re_of_reduction hf (fun x => ?_) hre
  by_cases hH : Halts x
  · have heq : ObsEq (f x) q := obsEq_of_eval_eq_obsFn fun y => by
      rw [hfspec]
      refine Part.ext fun v => ?_
      rw [hkspec]
      constructor
      · rintro (hv | hv)
        · exact mem_obsFn.2 (hpq _ _ _ (mem_obsFn.1 hv))
        · obtain ⟨_, _, hv'⟩ := Part.mem_bind_iff.1 hv
          exact hv'
      · intro hv
        exact Or.inr (Part.mem_bind_iff.2 ⟨_, Part.get_mem hH, hv⟩)
    exact ⟨fun hCf => absurd ((hC _ _ heq).1 hCf) hq, fun hnH => absurd hH hnH⟩
  · have heq : ObsEq (f x) p := obsEq_of_eval_eq_obsFn fun y => by
      rw [hfspec]
      refine Part.ext fun v => ?_
      rw [hkspec]
      constructor
      · rintro (hv | hv)
        · exact hv
        · obtain ⟨a, ha, -⟩ := Part.mem_bind_iff.1 hv
          exact absurd (Part.dom_iff_mem.2 ⟨a, ha⟩) hH
      · exact fun hv => Or.inl hv
    exact ⟨fun _ => hH, fun _ => (hC _ _ heq).2 hp⟩

/-! ### Condition (ii): finitely observable members -/

/-- A plan is finitely observable when it produces finitely many events in total: its events
occur on finitely many inputs, and finitely many on each. -/
def FinObs (r : Plan) : Prop := ∃ m, ∀ n i e, Emits r n i e → n < m ∧ i < m

/-- **Theorem 2, condition (ii).** Every member of a confirmable observation-invariant category
extends a finitely observable member. Otherwise the plan that replays `p` until a hidden bounded
simulation of `M_e(w)` halts would reduce the complement of the halting set to the category. -/
theorem exists_finite_below {C : Plan → Prop} (hC : ObsInvariant C) (hre : REPred C) {p : Plan}
    (hp : C p) : ∃ r, C r ∧ FinObs r ∧ ObsLe r p := by
  by_contra hno
  have hc : Computable fun r : (Code × ℕ) × ℕ =>
      (evaln (max r.2.unpair.1 r.2.unpair.2) r.1.1 r.1.2).isSome :=
    (Primrec.option_isSome.comp
      (primrec_evaln.comp
        (((Primrec.nat_max.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
            (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))).pair
          (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst)))).to_comp
  have hF : Partrec fun r : (Code × ℕ) × ℕ => obsFn p r.2 :=
    (partrec_obsFn p).comp Computable.snd
  have hg : Partrec₂ fun (x : Code × ℕ) (y : ℕ) =>
      bif (evaln (max y.unpair.1 y.unpair.2) x.1 x.2).isSome then Part.none else obsFn p y :=
    Partrec.cond hc Partrec.none hF
  obtain ⟨f, hf, hfspec⟩ := exists_computable_code hg
  refine not_re_of_reduction hf (fun x => ?_) hre
  have hval : ∀ n i e, Emits (f x) n i e →
      (evaln (max n i) x.1 x.2).isSome = false ∧ Emits p n i e := by
    intro n i e he
    have hmem := (emits_iff.1 he).2
    rw [hfspec] at hmem
    simp only [Nat.unpair_pair] at hmem
    cases hs : (evaln (max n i) x.1 x.2).isSome
    · rw [hs] at hmem
      exact ⟨rfl, mem_obsFn_pair.1 hmem⟩
    · rw [hs] at hmem
      exact absurd hmem (Part.notMem_none _)
  by_cases hH : Halts x
  · obtain ⟨k, hk⟩ := (eval_dom_iff_evaln _ _).1 hH
    have hfin : FinObs (f x) := by
      refine ⟨k, fun n i e he => ?_⟩
      have hlt : max n i < k := by
        by_contra hge
        have h1 := isSome_evaln_mono (Nat.le_of_not_lt hge) hk
        rw [(hval n i e he).1] at h1
        cases h1
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hlt, lt_of_le_of_lt (le_max_right _ _) hlt⟩
    have hle : ObsLe (f x) p := fun n i e he => (hval n i e he).2
    exact ⟨fun hCf => absurd ⟨f x, hCf, hfin, hle⟩ hno, fun hnH => absurd hH hnH⟩
  · have hnone : ∀ t, (evaln t x.1 x.2).isSome = false := by
      intro t
      cases hs : (evaln t x.1 x.2).isSome
      · rfl
      · exact absurd ((eval_dom_iff_evaln _ _).2 ⟨t, hs⟩) hH
    have heq : ObsEq (f x) p := obsEq_of_eval_eq_obsFn fun y => by
      rw [hfspec]
      simp only [hnone, Bool.cond_false]
    exact ⟨fun _ => hH, fun _ => (hC _ _ heq).2 hp⟩

/-! ### Finite observation patterns -/

/-- A finite observation pattern: a finite record of observed events. The entry `((n, i), e)`
reads "on input `n`, the `i`-th observable event is `e`". -/
abbrev Pattern := List ((ℕ × ℕ) × ℕ)

/-- A plan extends a pattern when it exhibits every event that the pattern records. -/
def Extends (p : Plan) (β : Pattern) : Prop := ∀ x ∈ β, Emits p x.1.1 x.1.2 x.2

/-- The event that a pattern records at a position, if any (the first matching entry). -/
def patAt (β : Pattern) (k : ℕ × ℕ) : Option ℕ :=
  β.foldr (fun x acc => bif decide (x.1 = k) then some x.2 else acc) none

theorem patAt_cons (x : (ℕ × ℕ) × ℕ) (β : Pattern) (k : ℕ × ℕ) :
    patAt (x :: β) k = bif decide (x.1 = k) then some x.2 else patAt β k := rfl

theorem mem_of_patAt {β : Pattern} {k : ℕ × ℕ} {e : ℕ} (h : patAt β k = some e) :
    (k, e) ∈ β := by
  induction β with
  | nil => cases h
  | cons x β ih =>
    rw [patAt_cons] at h
    by_cases hx : x.1 = k
    · simp only [hx, decide_true, Bool.cond_true, Option.some.injEq] at h
      have : x = (k, e) := Prod.ext hx h
      rw [this]
      exact List.mem_cons_self
    · simp only [hx, decide_false, Bool.cond_false] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem patAt_of_mem {β : Pattern} (hfun : ∀ k e e', (k, e) ∈ β → (k, e') ∈ β → e = e')
    {k : ℕ × ℕ} {e : ℕ} (h : (k, e) ∈ β) : patAt β k = some e := by
  induction β with
  | nil => cases h
  | cons x β ih =>
    rw [patAt_cons]
    by_cases hx : x.1 = k
    · have hmem : (k, x.2) ∈ x :: β := by
        have : x = (k, x.2) := Prod.ext hx rfl
        rw [← this]
        exact List.mem_cons_self
      simp only [hx, decide_true, Bool.cond_true, Option.some.injEq]
      exact hfun k x.2 e hmem h
    · simp only [hx, decide_false, Bool.cond_false]
      rcases List.mem_cons.1 h with h' | h'
      · exact absurd (by rw [← h']) hx
      · exact ih (fun k e e' h1 h2 =>
          hfun k e e' (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)) h'

theorem primrec_patAt : Primrec₂ patAt := by
  have hh : Primrec₂ fun (a : Pattern × (ℕ × ℕ)) (z : ((ℕ × ℕ) × ℕ) × Option ℕ) =>
      bif decide (z.1.1 = a.2) then some z.1.2 else z.2 :=
    Primrec.cond
      (PrimrecRel.comp Primrec.eq (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst)).decide
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const none) hh

/-- **Lemma 3.6(i) (effective replay of a pattern).** A plan whose values are the recorded
events of a pattern is generated computably from the pattern. -/
theorem exists_realize :
    ∃ real : Pattern → Plan, Computable real ∧
      ∀ β y, eval (real β) y = (patAt β y.unpair : Part ℕ) := by
  have hg : Partrec₂ fun (β : Pattern) (y : ℕ) => (patAt β y.unpair : Part ℕ) :=
    Computable.ofOption
      (primrec_patAt.comp Primrec.fst (Primrec.unpair.comp Primrec.snd)).to_comp
  obtain ⟨f, hf, h⟩ := exists_computable_code hg
  exact ⟨f, hf, fun β y => by rw [h]⟩

/-! ### Extending a pattern is confirmable -/

/-- With fuel `t`, the plan `p` exhibits every event recorded by `β`. -/
def extendsIn (t : ℕ) (p : Plan) (β : Pattern) : Bool :=
  β.all fun x => decide (emit t p x.1.1 x.1.2 = some x.2)

theorem extendsIn_iff {t : ℕ} {p : Plan} {β : Pattern} :
    extendsIn t p β = true ↔ ∀ x ∈ β, emit t p x.1.1 x.1.2 = some x.2 := by
  simp [extendsIn]

theorem extends_iff {p : Plan} {β : Pattern} : Extends p β ↔ ∃ t, extendsIn t p β = true := by
  constructor
  · intro h
    induction β with
    | nil => exact ⟨0, rfl⟩
    | cons x β ih =>
      obtain ⟨t₁, ht₁⟩ := h x List.mem_cons_self
      obtain ⟨t₂, ht₂⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      refine ⟨max t₁ t₂, extendsIn_iff.2 fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact emit_mono (le_max_left _ _) ht₁
      · exact emit_mono (le_max_right _ _) (extendsIn_iff.1 ht₂ y hy)
  · rintro ⟨t, ht⟩ x hx
    exact ⟨t, extendsIn_iff.1 ht x hx⟩

theorem primrec_extendsIn :
    Primrec₂ fun (a : Plan × Pattern) (t : ℕ) => extendsIn t a.1 a.2 := by
  have hl : Primrec fun a : (Plan × Pattern) × ℕ => a.1.2 := Primrec.snd.comp Primrec.fst
  have he : Primrec₂ fun (a : (Plan × Pattern) × ℕ) (x : (ℕ × ℕ) × ℕ) =>
      emit a.2 a.1.1 x.1.1 x.1.2 :=
    primrec_emit.comp
      (((Primrec.snd.comp Primrec.fst).pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
  have hp : Primrec₂ fun (a : (Plan × Pattern) × ℕ) (x : (ℕ × ℕ) × ℕ) =>
      decide (emit a.2 a.1.1 x.1.1 x.1.2 = some x.2) :=
    (PrimrecRel.comp Primrec.eq he
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd))).decide
  exact Primrec.list_all hl hp

/-- Whether a plan extends a pattern is confirmable, uniformly in the plan and the pattern. -/
theorem re_extends : REPred fun a : Plan × Pattern => Extends a.1 a.2 :=
  (re_of_verifier primrec_extendsIn.to_comp).of_eq fun _ => extends_iff.symm

/-! ### The characterisation -/

/-- **Theorem 2 (confirmable behaviour-judging categories).** An observation-invariant category
`C` is confirmable if and only if there is a recursively enumerable set `𝓑` of finite
observation patterns such that `C` is the set of plans that extend some pattern of `𝓑`. -/
theorem confirmable_iff_patterns {C : Plan → Prop} (hC : ObsInvariant C) :
    REPred C ↔
      ∃ 𝓑 : Pattern → Prop, REPred 𝓑 ∧ ∀ p, C p ↔ ∃ β, 𝓑 β ∧ Extends p β := by
  constructor
  · intro hre
    obtain ⟨real, hreal, hspec⟩ := exists_realize
    have hreal_mem : ∀ β n i e, Emits (real β) n i e → ((n, i), e) ∈ β := by
      intro β n i e he
      have hmem := (emits_iff.1 he).2
      rw [hspec, Nat.unpair_pair] at hmem
      exact mem_of_patAt (Option.mem_def.1 (Part.mem_ofOption.1 hmem))
    refine ⟨fun β => C (real β), hre.comp' hreal, fun p => ⟨fun hp => ?_, ?_⟩⟩
    · obtain ⟨r, hr, ⟨m, hm⟩, hle⟩ := exists_finite_below hC hre hp
      classical
      -- the finite record of all events of `r`
      let evAt : ℕ → ℕ → Option ℕ := fun n i =>
        if h : ∃ e, Emits r n i e then some (Classical.choose h) else none
      have hev : ∀ n i e, evAt n i = some e ↔ Emits r n i e := by
        intro n i e
        by_cases h : ∃ e, Emits r n i e
        · simp only [evAt, h, ↓reduceDIte, Option.some.injEq]
          exact ⟨fun h' => h' ▸ Classical.choose_spec h,
            fun h' => (Classical.choose_spec h).unique h'⟩
        · simp only [evAt, h, ↓reduceDIte]
          exact ⟨fun h' => absurd h'.symm (Option.some_ne_none e), fun h' => absurd ⟨e, h'⟩ h⟩
      let β : Pattern := (List.range m).flatMap fun n =>
        (List.range m).filterMap fun i => (evAt n i).map fun e => ((n, i), e)
      have hβ : ∀ n i e, ((n, i), e) ∈ β ↔ Emits r n i e := by
        intro n i e
        simp only [β, List.mem_flatMap, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff,
          Prod.mk.injEq]
        constructor
        · rintro ⟨n', -, i', -, e', he', ⟨rfl, rfl⟩, rfl⟩
          exact (hev _ _ _).1 he'
        · intro he
          exact ⟨n, (hm n i e he).1, i, (hm n i e he).2, e, (hev _ _ _).2 he, ⟨rfl, rfl⟩, rfl⟩
      have hfun : ∀ k e e', (k, e) ∈ β → (k, e') ∈ β → e = e' := by
        rintro ⟨n, i⟩ e e' h1 h2
        exact ((hβ n i e).1 h1).unique ((hβ n i e').1 h2)
      have hat : ∀ n i e, e ∈ (patAt β (n, i) : Part ℕ) ↔ Emits r n i e := by
        intro n i e
        rw [Part.mem_ofOption, Option.mem_def]
        exact ⟨fun h => (hβ n i e).1 (mem_of_patAt h), fun h => patAt_of_mem hfun ((hβ n i e).2 h)⟩
      have heq : ObsEq (real β) r := by
        intro n i e
        rw [emits_iff]
        simp only [hspec, Nat.unpair_pair, hat]
        exact ⟨fun h' => h'.2, fun he => ⟨fun j hj => he.earlier hj, he⟩⟩
      refine ⟨β, (hC _ _ heq).2 hr, ?_⟩
      rintro ⟨⟨n, i⟩, e⟩ hx
      exact hle n i e ((hβ n i e).1 hx)
    · rintro ⟨β, hβC, hext⟩
      exact upward_closed hC hre hβC fun n i e he => hext _ (hreal_mem β n i e he)
  · rintro ⟨𝓑, h𝓑, hchar⟩
    have h1 : REPred fun a : Plan × Pattern => 𝓑 a.2 ∧ Extends a.1 a.2 :=
      (h𝓑.comp' Computable.snd).and' re_extends
    exact h1.exists'.of_eq fun p => (hchar p).symm

/-- **Theorem 2, consequence for rulebooks.** An observation-invariant category has an exact
checkable rulebook exactly when it is the set of extensions of a recursively enumerable set of
finite observation patterns. -/
theorem checkable_iff_patterns {C : Plan → Prop} (hC : ObsInvariant C) :
    Checkable C ↔
      ∃ 𝓑 : Pattern → Prop, REPred 𝓑 ∧ ∀ p, C p ↔ ∃ β, 𝓑 β ∧ Extends p β :=
  checkable_iff_re.trans (confirmable_iff_patterns hC)

end Gatekeeping
