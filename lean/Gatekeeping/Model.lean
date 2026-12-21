/-
Copyright (c) 2026 Tomás Pérez-Acle. Released under the MIT license.
-/
module

public import Gatekeeping.Basic

/-!
# The programming environment: plans, observable events and the three norms

This file instantiates the universal programming environment of Section 2 of the article in
Mathlib's model of computation.

* A *plan* is the code of a partial recursive function (`Nat.Partrec.Code`), an acceptable
  programming system with an s-m-n function and Kleene's recursion theorem.
* On input `n`, a plan `p` produces a finite or infinite sequence of observable events. Its
  `i`-th event is the value of `p` on the pair `(n, i)`; the run falls silent at the first index
  where this value is undefined, and it ends after a return event. Events are coded by natural
  numbers: `bad` (the forbidden operation), `pub a` (publication of `a`) and `ret v` (termination
  with the answer `v`).
* `emit t p n i` is the `i`-th event as established with `t` units of fuel; it is primitive
  recursive in all its arguments. `Emits p n i e` states that the `i`-th event of the run of `p` on
  `n` is `e`. The sequence `Obs(p, n)` of Definition 3.4 is the partial function `i ↦ e`.
* `B p t` and `A p n t` are the bounded predicates of Section 2.2; `Unsafe`, `Safe`,
  `Confidential` and `Responsive` are the categories of the three norms.
-/

@[expose] public section

open Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace Gatekeeping

/-- A plan is the code of a partial recursive function. -/
abbrev Plan := Code

/-! ### Observable events -/

/-- The forbidden operation. -/
def bad : ℕ := 0

/-- Publication of the value `a`. -/
def pub (a : ℕ) : ℕ := 2 * a + 2

/-- Termination with the valid answer `v`. -/
def ret (v : ℕ) : ℕ := 2 * v + 1

/-- Whether an event is a return. -/
def isRet (e : ℕ) : Bool := e.bodd

@[simp] theorem isRet_bad : isRet bad = false := rfl

@[simp] theorem isRet_pub (a : ℕ) : isRet (pub a) = false := by
  simp [isRet, pub, Nat.bodd_mul]

@[simp] theorem isRet_ret (v : ℕ) : isRet (ret v) = true := by
  simp [isRet, ret, Nat.bodd_mul]

theorem pub_inj {a b : ℕ} (h : pub a = pub b) : a = b := by
  simp only [pub] at h; omega

theorem pub_ne_bad (a : ℕ) : pub a ≠ bad := by
  simp only [pub, bad]; omega

theorem ret_ne_bad (v : ℕ) : ret v ≠ bad := by
  simp only [ret, bad]; omega

theorem ret_ne_pub (v a : ℕ) : ret v ≠ pub a := by
  simp only [ret, pub]; omega

theorem isRet_iff {e : ℕ} : isRet e = true ↔ ∃ v, e = ret v := by
  constructor
  · intro h
    have h2 := Nat.bodd_add_div2 e
    rw [show e.bodd = true from h] at h2
    exact ⟨e.div2, by simp only [ret]; simp at h2; omega⟩
  · rintro ⟨v, rfl⟩
    exact isRet_ret v

/-! ### Step-bounded semantics -/

/-- The value of the code `p` on the pair `(n, i)`, computed with fuel `t`. -/
def raw (t : ℕ) (p : Plan) (n i : ℕ) : Option ℕ := evaln t p (Nat.pair n i)

/-- With fuel `t`, the first `i` values of the run of `p` on `n` are computed and none of them
is a return. -/
def alive (t : ℕ) (p : Plan) (n i : ℕ) : Bool :=
  (List.range i).all fun j => Option.casesOn (raw t p n j) false fun e => !isRet e

/-- The `i`-th observable event of the run of `p` on input `n`, as established with fuel `t`. -/
def emit (t : ℕ) (p : Plan) (n i : ℕ) : Option ℕ :=
  bif alive t p n i then raw t p n i else none

/-- `Emits p n i e`: the `i`-th observable event of the run of `p` on input `n` is `e`. The
sequence `Obs(p, n)` of Definition 3.4 is the partial function `i ↦ e`. -/
def Emits (p : Plan) (n i e : ℕ) : Prop := ∃ t, emit t p n i = some e

theorem raw_mono {t t' : ℕ} {p : Plan} {n i e : ℕ} (h : t ≤ t') (he : raw t p n i = some e) :
    raw t' p n i = some e :=
  Option.mem_def.1 (evaln_mono h (Option.mem_def.2 he))

theorem alive_iff {t : ℕ} {p : Plan} {n i : ℕ} :
    alive t p n i = true ↔ ∀ j < i, ∃ e, raw t p n j = some e ∧ isRet e = false := by
  simp only [alive, List.all_eq_true, List.mem_range]
  constructor
  · intro h j hj
    have h' := h j hj
    cases hr : raw t p n j with
    | none => simp [hr] at h'
    | some e => exact ⟨e, rfl, by simpa [hr] using h'⟩
  · intro h j hj
    obtain ⟨e, he, hre⟩ := h j hj
    simp [he, hre]

theorem emit_eq_some_iff {t : ℕ} {p : Plan} {n i e : ℕ} :
    emit t p n i = some e ↔
      (∀ j < i, ∃ v, raw t p n j = some v ∧ isRet v = false) ∧ raw t p n i = some e := by
  unfold emit
  cases h : alive t p n i
  · simp only [Bool.cond_false]
    constructor
    · intro h'; cases h'
    · rintro ⟨h1, -⟩
      rw [alive_iff.2 h1] at h
      cases h
  · simp only [Bool.cond_true]
    exact ⟨fun h' => ⟨alive_iff.1 h, h'⟩, fun h' => h'.2⟩

/-- More fuel preserves every established event. -/
theorem emit_mono {t t' : ℕ} {p : Plan} {n i e : ℕ} (h : t ≤ t') (he : emit t p n i = some e) :
    emit t' p n i = some e := by
  rw [emit_eq_some_iff] at he ⊢
  refine ⟨fun j hj => ?_, raw_mono h he.2⟩
  obtain ⟨v, hv, hr⟩ := he.1 j hj
  exact ⟨v, raw_mono h hv, hr⟩

theorem exists_fuel (p : Plan) (n : ℕ) :
    ∀ i, (∀ j < i, ∃ v, v ∈ eval p (Nat.pair n j) ∧ isRet v = false) →
      ∃ T, ∀ j < i, ∃ v, raw T p n j = some v ∧ isRet v = false
  | 0, _ => ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | i + 1, h => by
    obtain ⟨T, hT⟩ := exists_fuel p n i fun j hj => h j (Nat.lt_succ_of_lt hj)
    obtain ⟨v, hv, hr⟩ := h i (Nat.lt_succ_self i)
    obtain ⟨k, hk⟩ := evaln_complete.1 hv
    refine ⟨max T k, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · obtain ⟨w, hw, hwr⟩ := hT j hj
      exact ⟨w, raw_mono (le_max_left _ _) hw, hwr⟩
    · exact ⟨v, raw_mono (le_max_right _ _) (Option.mem_def.1 hk), hr⟩

/-- Fuel-free description of the observable events: the `i`-th event of the run of `p` on `n` is
`e` exactly when the first `i` values exist and are not returns, and the `i`-th value is `e`. -/
theorem emits_iff {p : Plan} {n i e : ℕ} :
    Emits p n i e ↔
      (∀ j < i, ∃ v, v ∈ eval p (Nat.pair n j) ∧ isRet v = false) ∧
        e ∈ eval p (Nat.pair n i) := by
  constructor
  · rintro ⟨t, ht⟩
    rw [emit_eq_some_iff] at ht
    refine ⟨fun j hj => ?_, evaln_sound (Option.mem_def.2 ht.2)⟩
    obtain ⟨v, hv, hr⟩ := ht.1 j hj
    exact ⟨v, evaln_sound (Option.mem_def.2 hv), hr⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨T, hT⟩ := exists_fuel p n i h1
    obtain ⟨k, hk⟩ := evaln_complete.1 h2
    refine ⟨max T k, emit_eq_some_iff.2 ⟨fun j hj => ?_, ?_⟩⟩
    · obtain ⟨v, hv, hr⟩ := hT j hj
      exact ⟨v, raw_mono (le_max_left _ _) hv, hr⟩
    · exact raw_mono (le_max_right _ _) (Option.mem_def.1 hk)

theorem emits_zero_iff {p : Plan} {n e : ℕ} : Emits p n 0 e ↔ e ∈ eval p (Nat.pair n 0) := by
  rw [emits_iff]
  exact ⟨fun h => h.2, fun h => ⟨fun j hj => absurd hj (Nat.not_lt_zero j), h⟩⟩

/-- The run is deterministic: its `i`-th event is unique. -/
theorem Emits.unique {p : Plan} {n i e e' : ℕ} (h : Emits p n i e) (h' : Emits p n i e') :
    e = e' :=
  Part.mem_unique (emits_iff.1 h).2 (emits_iff.1 h').2

/-- Every earlier event of a run exists and is not a return. -/
theorem Emits.earlier {p : Plan} {n i e : ℕ} (h : Emits p n i e) {j : ℕ} (hj : j < i) :
    ∃ v, Emits p n j v ∧ isRet v = false := by
  obtain ⟨h1, -⟩ := emits_iff.1 h
  obtain ⟨v, hv, hr⟩ := h1 j hj
  exact ⟨v, emits_iff.2 ⟨fun k hk => h1 k (lt_trans hk hj), hv⟩, hr⟩

/-- A return event ends the run. -/
theorem Emits.no_event_after_ret {p : Plan} {n i e : ℕ} (h : Emits p n i e)
    (hr : isRet e = true) {k e' : ℕ} (hk : i < k) : ¬ Emits p n k e' := by
  intro h'
  obtain ⟨v, hv, hvr⟩ := h'.earlier hk
  rw [h.unique hv] at hr
  rw [hr] at hvr
  cases hvr

/-- If a plan has no value at the pair `(n, i)`, its run on `n` has no `i`-th event. -/
theorem not_emits_of_eval_none {p : Plan} {n i : ℕ} (h : eval p (Nat.pair n i) = Part.none)
    (e : ℕ) : ¬ Emits p n i e := by
  intro he
  have := (emits_iff.1 he).2
  rw [h] at this
  exact Part.notMem_none _ this

/-! ### Observational order and equivalence (Definitions 3.4 and 3.5) -/

/-- `ObsLe p q`: the plan `q` observationally extends `p`; on every input, the event sequence of
`p` is a prefix of that of `q`. -/
def ObsLe (p q : Plan) : Prop := ∀ n i e, Emits p n i e → Emits q n i e

/-- Observational equivalence: the same event sequence on every input. -/
def ObsEq (p q : Plan) : Prop := ∀ n i e, Emits p n i e ↔ Emits q n i e

/-- A category of plans is observation-invariant when it depends only on observable behaviour. -/
def ObsInvariant (C : Plan → Prop) : Prop := ∀ p q, ObsEq p q → (C p ↔ C q)

/-- A plan is silent when it performs no observable event on any input. -/
def IsSilent (z : Plan) : Prop := ∀ n i e, ¬ Emits z n i e

theorem ObsEq.symm {p q : Plan} (h : ObsEq p q) : ObsEq q p := fun n i e => (h n i e).symm

theorem ObsEq.le {p q : Plan} (h : ObsEq p q) : ObsLe p q := fun n i e => (h n i e).1

/-- Plans that compute the same partial function are observationally equivalent. -/
theorem obsEq_of_eval_eq {p q : Plan} (h : ∀ y, eval p y = eval q y) : ObsEq p q := by
  intro n i e
  simp only [emits_iff, h]

theorem isSilent_of_eval_none {z : Plan} (h : ∀ y, eval z y = Part.none) : IsSilent z :=
  fun _ _ e => not_emits_of_eval_none (h _) e

theorem obsEq_of_isSilent {z z' : Plan} (h : IsSilent z) (h' : IsSilent z') : ObsEq z z' :=
  fun n i e => ⟨fun he => absurd he (h n i e), fun he => absurd he (h' n i e)⟩

/-! ### The three norms (Section 2.2) -/

/-- `B p t`: the run of `p` on input `0` performs the forbidden operation within `t` steps. -/
def B (p : Plan) (t : ℕ) : Bool :=
  (List.range t).any fun i => decide (emit t p 0 i = some bad)

/-- The forbidden category of the safety norm: the forbidden operation eventually occurs. -/
def Unsafe (p : Plan) : Prop := ∃ t, B p t = true

/-- The permitted category of the safety norm, equation (1): `∀ t, ¬ B(p, t)`. -/
def Safe (p : Plan) : Prop := ∀ t, B p t = false

theorem B_eq_true_iff {p : Plan} {t : ℕ} : B p t = true ↔ ∃ i < t, emit t p 0 i = some bad := by
  simp [B]

theorem B_mono {p : Plan} {t t' : ℕ} (h : t ≤ t') (hB : B p t = true) : B p t' = true := by
  rw [B_eq_true_iff] at hB ⊢
  obtain ⟨i, hi, he⟩ := hB
  exact ⟨i, lt_of_lt_of_le hi h, emit_mono h he⟩

theorem unsafe_iff {p : Plan} : Unsafe p ↔ ∃ i, Emits p 0 i bad := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨i, -, hi⟩ := B_eq_true_iff.1 ht
    exact ⟨i, t, hi⟩
  · rintro ⟨i, t, ht⟩
    exact ⟨max t (i + 1), B_eq_true_iff.2
      ⟨i, lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _), emit_mono (le_max_left _ _) ht⟩⟩

theorem safe_iff_not_unsafe {p : Plan} : Safe p ↔ ¬ Unsafe p := by
  simp [Safe, Unsafe]

/-- `A p n t`: the run of `p` on input `n` has terminated with a valid answer within `t`
steps. -/
def A (p : Plan) (n t : ℕ) : Bool :=
  (List.range t).any fun i => Option.casesOn (emit t p n i) false isRet

/-- The permitted category of the response norm, equation (3): `∀ n, ∃ t, A(p, n, t)`. -/
def Responsive (p : Plan) : Prop := ∀ n, ∃ t, A p n t = true

theorem A_eq_true_iff {p : Plan} {n t : ℕ} :
    A p n t = true ↔ ∃ i < t, ∃ e, emit t p n i = some e ∧ isRet e = true := by
  simp only [A, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨i, hi, h⟩
    cases he : emit t p n i with
    | none => simp [he] at h
    | some e => exact ⟨i, hi, e, he, by simpa [he] using h⟩
  · rintro ⟨i, hi, e, he, hr⟩
    exact ⟨i, hi, by simp [he, hr]⟩

/-- A plan answers the input `n` when its run on `n` reaches a return event. -/
def Answers (p : Plan) (n : ℕ) : Prop := ∃ i v, Emits p n i (ret v)

theorem exists_A_iff_answers {p : Plan} {n : ℕ} : (∃ t, A p n t = true) ↔ Answers p n := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨i, -, e, he, hr⟩ := A_eq_true_iff.1 ht
    obtain ⟨v, rfl⟩ := isRet_iff.1 hr
    exact ⟨i, v, t, he⟩
  · rintro ⟨i, v, t, ht⟩
    exact ⟨max t (i + 1), A_eq_true_iff.2
      ⟨i, lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _), ret v,
        emit_mono (le_max_left _ _) ht, isRet_ret v⟩⟩

theorem responsive_iff {p : Plan} : Responsive p ↔ ∀ n, Answers p n :=
  forall_congr' fun _ => exists_A_iff_answers

/-- `OutPrefix p h i l`: the run of `p` on the secret `h` has at least `i` events, and `l` lists,
in order, the values published among the first `i` of them. -/
inductive OutPrefix (p : Plan) (h : ℕ) : ℕ → List ℕ → Prop
  | zero : OutPrefix p h 0 []
  | pub {i : ℕ} {l : List ℕ} {a : ℕ} :
      OutPrefix p h i l → Emits p h i (pub a) → OutPrefix p h (i + 1) (l ++ [a])
  | other {i : ℕ} {l : List ℕ} {e : ℕ} :
      OutPrefix p h i l → Emits p h i e → (∀ a, e ≠ Gatekeeping.pub a) → OutPrefix p h (i + 1) l

/-- `PubAt p h j a`: the value `a` stands at position `j` of the complete public sequence
`Out(p, h)`. -/
def PubAt (p : Plan) (h j a : ℕ) : Prop :=
  ∃ i l, OutPrefix p h i l ∧ l.length = j ∧ Emits p h i (pub a)

/-- The permitted category of the confidentiality norm, equation (2): the complete public
sequences for the two values of the secret bit coincide, `Out(p, 0) = Out(p, 1)`. -/
def Confidential (p : Plan) : Prop := ∀ j a, PubAt p 0 j a ↔ PubAt p 1 j a

/-- If every publication of the run of `p` on `h` occurs at index `0`, the public sequence has
at most one entry, namely the value published by the first event. -/
theorem pubAt_iff_of_pub_only_at_zero {p : Plan} {h : ℕ}
    (hp : ∀ i a, Emits p h i (pub a) → i = 0) {j a : ℕ} :
    PubAt p h j a ↔ j = 0 ∧ Emits p h 0 (pub a) := by
  constructor
  · rintro ⟨i, l, hl, rfl, he⟩
    obtain rfl := hp i a he
    cases hl
    exact ⟨rfl, he⟩
  · rintro ⟨rfl, he⟩
    exact ⟨0, [], OutPrefix.zero, rfl, he⟩

/-! ### The three norms judge only observable behaviour -/

theorem obsInvariant_unsafe : ObsInvariant Unsafe := by
  intro p q h
  simp only [unsafe_iff, h 0]

theorem obsInvariant_safe : ObsInvariant Safe := by
  intro p q h
  rw [safe_iff_not_unsafe, safe_iff_not_unsafe, obsInvariant_unsafe p q h]

theorem obsInvariant_responsive : ObsInvariant Responsive := by
  intro p q h
  have h' : ∀ n i e, Emits p n i e ↔ Emits q n i e := h
  simp only [responsive_iff, Answers, h']

theorem outPrefix_congr {p q : Plan} (hpq : ObsEq p q) {h i : ℕ} {l : List ℕ}
    (hl : OutPrefix p h i l) : OutPrefix q h i l := by
  induction hl with
  | zero => exact OutPrefix.zero
  | pub _ he ih => exact OutPrefix.pub ih ((hpq _ _ _).1 he)
  | other _ he hne ih => exact OutPrefix.other ih ((hpq _ _ _).1 he) hne

theorem obsInvariant_confidential : ObsInvariant Confidential := by
  have key : ∀ p q : Plan, ObsEq p q → ∀ h j a, PubAt p h j a → PubAt q h j a := by
    rintro p q hpq h j a ⟨i, l, hl, hj, he⟩
    exact ⟨i, l, outPrefix_congr hpq hl, hj, (hpq _ _ _).1 he⟩
  intro p q hpq
  have e : ∀ h j a, PubAt p h j a ↔ PubAt q h j a :=
    fun h j a => ⟨key p q hpq h j a, key q p hpq.symm h j a⟩
  simp only [Confidential, e]

/-! ### Computability of the bounded predicates -/

theorem primrec_raw : Primrec fun x : (ℕ × Plan) × ℕ × ℕ => raw x.1.1 x.1.2 x.2.1 x.2.2 :=
  primrec_evaln.comp
    (Primrec.fst.pair
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

theorem primrec_alive : Primrec fun x : (ℕ × Plan) × ℕ × ℕ => alive x.1.1 x.1.2 x.2.1 x.2.2 := by
  have hr : Primrec fun x : (ℕ × Plan) × ℕ × ℕ => List.range x.2.2 :=
    Primrec.list_range.comp (Primrec.snd.comp Primrec.snd)
  have ho : Primrec₂ fun (x : (ℕ × Plan) × ℕ × ℕ) (j : ℕ) => raw x.1.1 x.1.2 x.2.1 j :=
    primrec_raw.comp
      ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))
  have hp : Primrec₂ fun (x : (ℕ × Plan) × ℕ × ℕ) (j : ℕ) =>
      (Option.casesOn (raw x.1.1 x.1.2 x.2.1 j) false fun e => !isRet e : Bool) :=
    Primrec.option_casesOn ho (Primrec.const false)
      (Primrec.not.comp (Primrec.nat_bodd.comp Primrec.snd))
  exact Primrec.list_all hr hp

/-- The step-bounded event function is primitive recursive in all its arguments. -/
theorem primrec_emit : Primrec fun x : (ℕ × Plan) × ℕ × ℕ => emit x.1.1 x.1.2 x.2.1 x.2.2 :=
  Primrec.cond primrec_alive primrec_raw (Primrec.const none)

/-- The bounded predicate `B(p, t)` is primitive recursive: it is decided by finite simulation. -/
theorem primrec_B : Primrec₂ B := by
  have hr : Primrec fun x : Plan × ℕ => List.range x.2 := Primrec.list_range.comp Primrec.snd
  have he : Primrec₂ fun (x : Plan × ℕ) (i : ℕ) => emit x.2 x.1 0 i :=
    primrec_emit.comp
      (((Primrec.snd.comp Primrec.fst).pair (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.const 0).pair Primrec.snd))
  have hp : Primrec₂ fun (x : Plan × ℕ) (i : ℕ) => decide (emit x.2 x.1 0 i = some bad) :=
    (PrimrecRel.comp Primrec.eq he (Primrec.const (some bad))).decide
  exact Primrec.list_any hr hp

/-- The bounded predicate `A(p, n, t)` is primitive recursive. -/
theorem primrec_A : Primrec fun x : Plan × ℕ × ℕ => A x.1 x.2.1 x.2.2 := by
  have hr : Primrec fun x : Plan × ℕ × ℕ => List.range x.2.2 :=
    Primrec.list_range.comp (Primrec.snd.comp Primrec.snd)
  have he : Primrec₂ fun (x : Plan × ℕ × ℕ) (i : ℕ) => emit x.2.2 x.1 x.2.1 i :=
    primrec_emit.comp
      (((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))
  have hp : Primrec₂ fun (x : Plan × ℕ × ℕ) (i : ℕ) =>
      (Option.casesOn (emit x.2.2 x.1 x.2.1 i) false isRet : Bool) :=
    Primrec.option_casesOn he (Primrec.const false) (Primrec.nat_bodd.comp Primrec.snd)
  exact Primrec.list_any hr hp

end Gatekeeping
