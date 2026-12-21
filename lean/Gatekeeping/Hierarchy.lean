/-
Copyright (c) 2026 Tomás Pérez-Acle. Released under the MIT license.
-/
module

public import Gatekeeping.Omission

/-!
# The level of each norm in the arithmetic hierarchy (Proposition B.1, in part)

* `Sigma1`-level: a set is `Σ⁰₁` exactly when it is recursively enumerable (Lemma 2.2).
  `unsafe_sigma1_complete` shows that the unsafe plans are `Σ⁰₁`-complete: they are confirmable,
  and every confirmable set reduces to them. Consequently every co-confirmable set reduces to
  the safe plans (`safe_pi1_hard`).
* `IsPi2 S`: membership in `S` has the form `∀ n, ∃ m, Q a n m` for a computable `Q`.
  `responsive_pi2_complete` shows that the responsive plans are `Π⁰₂`-complete, and
  `confidential_pi2_hard` shows that every `Π⁰₂` set reduces to the confidential plans.

The `Π⁰₂` upper bound for confidentiality (formula (B.1) of the article) and the results on
oracles (Proposition B.2 and Lemma B.3) lie outside this formalization.
-/

@[expose] public section

open Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code

namespace Gatekeeping

variable {α : Type*} [Primcodable α]

/-! ### Safety: the first level -/

/-- Every confirmable set reduces to the unsafe plans: the plan searches for a certificate of
membership and performs the forbidden operation when it finds one. -/
theorem re_reduces_to_unsafe {S : α → Prop} (hS : REPred S) :
    ∃ f : α → Plan, Computable f ∧ ∀ a, S a ↔ Unsafe (f a) := by
  obtain ⟨V, hV, hVS⟩ := verifier_of_re hS
  have hsearch : Partrec fun r : α × ℕ => search (V r.1) :=
    partrec_search
      (show Computable₂ fun (r : α × ℕ) (c : ℕ) => V r.1 c from
        hV.comp (Computable.fst.comp Computable.fst) Computable.snd)
  have hg : Partrec₂ fun (a : α) (_ : ℕ) => (search (V a)).map fun _ => bad :=
    Partrec.map hsearch (Computable.const bad).to₂
  obtain ⟨f, hf, h⟩ := exists_computable_code hg
  refine ⟨f, hf, fun a => ?_⟩
  rw [hVS, ← search_dom]
  exact (unsafe_iff_of_trigger_bad fun y => congrFun (h a) y).symm

/-- **Proposition B.1, safety.** The unsafe plans are `Σ⁰₁`-complete: they are confirmable, and
every confirmable set reduces to them. -/
theorem unsafe_sigma1_complete :
    REPred Unsafe ∧
      ∀ {β : Type} [Primcodable β] (S : β → Prop), REPred S →
        ∃ f : β → Plan, Computable f ∧ ∀ b, S b ↔ Unsafe (f b) :=
  ⟨unsafe_re, fun _ hS => re_reduces_to_unsafe hS⟩

/-- **Proposition B.1, safety, dual form.** Every co-confirmable set reduces to the safe
plans. -/
theorem safe_pi1_hard {S : α → Prop} (hS : REPred fun a => ¬ S a) :
    ∃ f : α → Plan, Computable f ∧ ∀ a, S a ↔ Safe (f a) := by
  obtain ⟨f, hf, h⟩ := re_reduces_to_unsafe hS
  refine ⟨f, hf, fun a => ?_⟩
  rw [safe_iff_not_unsafe, ← h a]
  exact not_not.symm

/-! ### Response: the second level -/

/-- A set is `Π⁰₂` when membership has the form `∀ n, ∃ m, Q a n m` with `Q` computable. -/
def IsPi2 (S : α → Prop) : Prop :=
  ∃ Q : α → ℕ → ℕ → Bool, Computable (fun x : α × ℕ × ℕ => Q x.1 x.2.1 x.2.2) ∧
    ∀ a, S a ↔ ∀ n, ∃ m, Q a n m = true

/-- The responsive plans are `Π⁰₂`: equation (3) of the article. -/
theorem responsive_isPi2 : IsPi2 Responsive :=
  ⟨fun p n t => A p n t, primrec_A.to_comp, fun _ => Iff.rfl⟩

/-- A plan whose run on input `n` returns `0` exactly when the trigger computation `D n` halts
answers `n` exactly when `D n` halts. -/
theorem answers_iff_of_trigger {p : Plan} {D : ℕ → Part ℕ}
    (h : ∀ n i, eval p (Nat.pair n i) = (D n).map fun _ => ret 0) (n : ℕ) :
    Answers p n ↔ (D n).Dom := by
  constructor
  · rintro ⟨i, v, hv⟩
    have hmem := (emits_iff.1 hv).2
    rw [h] at hmem
    obtain ⟨a, ha, -⟩ := (Part.mem_map_iff _).1 hmem
    exact Part.dom_iff_mem.2 ⟨a, ha⟩
  · intro hD
    refine ⟨0, 0, emits_zero_iff.2 ?_⟩
    rw [h]
    exact (Part.mem_map_iff _).2 ⟨_, Part.get_mem hD, rfl⟩

/-- The search for a witness `m` of `Q a n m`, as a function of the pair `(a, y)` with
`n = y.unpair.1`. -/
theorem partrec_witness_search {Q : α → ℕ → ℕ → Bool}
    (hQ : Computable fun x : α × ℕ × ℕ => Q x.1 x.2.1 x.2.2) (sel : ℕ → ℕ)
    (hsel : Computable sel) :
    Partrec fun r : α × ℕ => search (Q r.1 (sel r.2)) :=
  partrec_search
    (show Computable₂ fun (r : α × ℕ) (m : ℕ) => Q r.1 (sel r.2) m from
      hQ.comp ((Computable.fst.comp Computable.fst).pair
        ((hsel.comp (Computable.snd.comp Computable.fst)).pair Computable.snd)))

/-- Every `Π⁰₂` set reduces to the responsive plans: on input `n`, the plan searches for a
witness `m` of `Q a n m` and returns `0` when it finds one. -/
theorem pi2_reduces_to_responsive {S : α → Prop} (hS : IsPi2 S) :
    ∃ f : α → Plan, Computable f ∧ ∀ a, S a ↔ Responsive (f a) := by
  obtain ⟨Q, hQ, hQS⟩ := hS
  have hsearch := partrec_witness_search hQ (fun y => y.unpair.1)
    (Computable.fst.comp Computable.unpair)
  have hg : Partrec₂ fun (a : α) (y : ℕ) => (search (Q a y.unpair.1)).map fun _ => ret 0 :=
    Partrec.map hsearch (Computable.const (ret 0)).to₂
  obtain ⟨f, hf, h⟩ := exists_computable_code hg
  refine ⟨f, hf, fun a => ?_⟩
  have hp : ∀ n i, eval (f a) (Nat.pair n i) = (search (Q a n)).map fun _ => ret 0 := by
    intro n i
    rw [h]
    simp only [Nat.unpair_pair]
  rw [hQS, responsive_iff]
  exact forall_congr' fun n => ((answers_iff_of_trigger hp n).trans search_dom).symm

/-- **Proposition B.1, response.** The responsive plans are `Π⁰₂`-complete. -/
theorem responsive_pi2_complete :
    IsPi2 Responsive ∧
      ∀ {β : Type} [Primcodable β] (S : β → Prop), IsPi2 S →
        ∃ f : β → Plan, Computable f ∧ ∀ b, S b ↔ Responsive (f b) :=
  ⟨responsive_isPi2, fun _ hS => pi2_reduces_to_responsive hS⟩

/-! ### Confidentiality: hardness at the second level -/

/-- If every event of the run of `p` on the secret `h` is a publication, then the public
sequence is the event sequence: position `j` holds the value published by the `j`-th event. -/
theorem pubAt_iff_of_all_pub {p : Plan} {h : ℕ}
    (hp : ∀ i e, Emits p h i e → ∃ b, e = pub b) {j a : ℕ} :
    PubAt p h j a ↔ Emits p h j (pub a) := by
  have hlen : ∀ i l, OutPrefix p h i l → l.length = i := by
    intro i l hl
    induction hl with
    | zero => rfl
    | pub _ _ ih => simp [ih]
    | other _ he hne _ =>
      obtain ⟨b, rfl⟩ := hp _ _ he
      exact absurd rfl (hne b)
  have hex : ∀ i, (∃ e, Emits p h i e) → ∃ l, OutPrefix p h i l ∧ l.length = i := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨[], OutPrefix.zero, rfl⟩
    | succ i ih =>
      rintro ⟨e, he⟩
      obtain ⟨v, hv, -⟩ := he.earlier (Nat.lt_succ_self i)
      obtain ⟨l, hl, hll⟩ := ih ⟨v, hv⟩
      obtain ⟨b, rfl⟩ := hp _ _ hv
      exact ⟨l ++ [b], OutPrefix.pub hl hv, by simp [hll]⟩
  constructor
  · rintro ⟨i, l, hl, rfl, he⟩
    rw [hlen i l hl]
    exact he
  · intro he
    obtain ⟨l, hl, hll⟩ := hex j ⟨_, he⟩
    exact ⟨j, l, hl, hll, he⟩

/-- Every `Π⁰₂` set reduces to the confidential plans. On secret `0` the plan publishes `0`
forever. On secret `1` it publishes its `i`-th `0` once it has found a witness `m` of
`Q a i m`; the two public sequences coincide exactly when every `i` has a witness. -/
theorem pi2_reduces_to_confidential {S : α → Prop} (hS : IsPi2 S) :
    ∃ f : α → Plan, Computable f ∧ ∀ a, S a ↔ Confidential (f a) := by
  obtain ⟨Q, hQ, hQS⟩ := hS
  have hc : Computable fun r : α × ℕ => decide (r.2.unpair.1 = 0) :=
    (PrimrecRel.comp Primrec.eq (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
      (Primrec.const 0)).decide.to_comp
  have hsearch := partrec_witness_search hQ (fun y => y.unpair.2)
    (Computable.snd.comp Computable.unpair)
  have hm : Partrec fun r : α × ℕ => (search (Q r.1 r.2.unpair.2)).map fun _ => pub 0 :=
    Partrec.map hsearch (Computable.const (pub 0)).to₂
  have hpub : Partrec fun _ : α × ℕ => (Part.some (pub 0) : Part ℕ) :=
    (Computable.const (pub 0)).partrec
  have hg : Partrec₂ fun (a : α) (y : ℕ) =>
      bif decide (y.unpair.1 = 0) then Part.some (pub 0)
      else (search (Q a y.unpair.2)).map fun _ => pub 0 :=
    Partrec.cond hc hpub hm
  obtain ⟨f, hf, h⟩ := exists_computable_code hg
  refine ⟨f, hf, fun a => ?_⟩
  -- the values of the plan on the two secrets
  have h0 : ∀ i, eval (f a) (Nat.pair 0 i) = Part.some (pub 0) := by
    intro i
    rw [h]
    simp only [Nat.unpair_pair, decide_true, Bool.cond_true]
  have h1 : ∀ i, eval (f a) (Nat.pair 1 i) = (search (Q a i)).map fun _ => pub 0 := by
    intro i
    rw [h]
    simp only [Nat.unpair_pair, Nat.one_ne_zero, decide_false, Bool.cond_false]
  -- events on secret `0`: the publication of `0` at every index
  have e0 : ∀ i e, Emits (f a) 0 i e ↔ e = pub 0 := by
    intro i e
    rw [emits_iff]
    constructor
    · rintro ⟨-, hmem⟩
      rw [h0] at hmem
      exact Part.mem_some_iff.1 hmem
    · rintro rfl
      refine ⟨fun j _ => ⟨pub 0, ?_, isRet_pub 0⟩, ?_⟩ <;>
        · rw [h0]
          exact Part.mem_some _
  -- events on secret `1`: the publication of `0` at index `i` when all `j ≤ i` have witnesses
  have e1 : ∀ i e, Emits (f a) 1 i e ↔ e = pub 0 ∧ ∀ j ≤ i, ∃ m, Q a j m = true := by
    intro i e
    rw [emits_iff]
    constructor
    · rintro ⟨hpre, hmem⟩
      rw [h1] at hmem
      obtain ⟨c, hc', rfl⟩ := (Part.mem_map_iff _).1 hmem
      refine ⟨rfl, fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · obtain ⟨v, hv, -⟩ := hpre j hlt
        rw [h1] at hv
        obtain ⟨c', hc'', -⟩ := (Part.mem_map_iff _).1 hv
        exact search_dom.1 (Part.dom_iff_mem.2 ⟨c', hc''⟩)
      · exact search_dom.1 (Part.dom_iff_mem.2 ⟨c, hc'⟩)
    · rintro ⟨rfl, hw⟩
      have hval : ∀ j ≤ i, pub 0 ∈ eval (f a) (Nat.pair 1 j) := by
        intro j hj
        rw [h1]
        exact (Part.mem_map_iff _).2 ⟨_, Part.get_mem (search_dom.2 (hw j hj)), rfl⟩
      exact ⟨fun j hj => ⟨pub 0, hval j (Nat.le_of_lt hj), isRet_pub 0⟩, hval i le_rfl⟩
  have hP0 : ∀ j b, PubAt (f a) 0 j b ↔ b = 0 := by
    intro j b
    rw [pubAt_iff_of_all_pub (fun i e he => ⟨0, (e0 i e).1 he⟩), e0]
    exact ⟨fun hb => pub_inj hb, fun hb => by rw [hb]⟩
  have hP1 : ∀ j b, PubAt (f a) 1 j b ↔ b = 0 ∧ ∀ i ≤ j, ∃ m, Q a i m = true := by
    intro j b
    rw [pubAt_iff_of_all_pub (fun i e he => ⟨0, ((e1 i e).1 he).1⟩), e1]
    exact ⟨fun hb => ⟨pub_inj hb.1, hb.2⟩, fun hb => ⟨by rw [hb.1], hb.2⟩⟩
  rw [hQS]
  constructor
  · intro hall j b
    rw [hP0, hP1]
    exact ⟨fun hb => ⟨hb, fun i _ => hall i⟩, fun hb => hb.1⟩
  · intro hconf n
    exact ((hP1 n 0).1 ((hconf n 0).1 ((hP0 n 0).2 rfl))).2 n le_rfl

/-- **Proposition B.1, confidentiality (hardness).** Every `Π⁰₂` set reduces to the confidential
plans; in particular the responsive plans do. -/
theorem confidential_pi2_hard :
    ∀ {β : Type} [Primcodable β] (S : β → Prop), IsPi2 S →
      ∃ f : β → Plan, Computable f ∧ ∀ b, S b ↔ Confidential (f b) :=
  fun _ hS => pi2_reduces_to_confidential hS

/-- The reduction of the article from response to confidentiality (`p ↦ c_p`). -/
theorem responsive_reduces_to_confidential :
    ∃ f : Plan → Plan, Computable f ∧ ∀ p, Responsive p ↔ Confidential (f p) :=
  pi2_reduces_to_confidential responsive_isPi2

end Gatekeeping
