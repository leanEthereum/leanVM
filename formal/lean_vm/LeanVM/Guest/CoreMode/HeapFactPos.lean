/-
  LeanVM.Guest.CoreMode.HeapFactPos

  The heap check's facts at positions: what a path has written before each statement it runs.
-/

module

import LeanVM.Guest.CoreMode.HeapFactWit
public import LeanVM.Guest.Local.Pos
public import LeanVM.Guest.CoreMode.HeapFact
import LeanVM.Guest.CoreMode.HeapCStmt
import VCVio.EvalDist.ProbabilityNotation

/-!
# Facts at positions

A lean heap check certifies each fact once, at a statement's position (`Guest/Local/Pos.lean`, pre-order), live over
an interval of later positions, and checks each read against facts live at the read's position. Its soundness needs
what a path has written before each position it runs. Here:

* `walkP σ p ss`: `walk σ ss` with each event at the position of the statement making it (`walkP_erase`); its events
  are in order of position (`walkP_srt`), each made by a run statement in its own place (`walkP_mem`, `EvAt`), and
  every run statement makes its own events (`mem_walkP`).
* `Before σ p ss q`: the path's events at positions before `q`, and `WAt … q` (`WrittenC` of them): what is written
  when the path reaches `q`. It grows with `q` (`wAt_mono`), and a statement's own events are in it from `q + 1`
  (`wAt_after`).
* `readsOkP_of_pos`: the needs of every event of a path (`ReadsOkP`, `HeapCSpec`'s) written, from each run
  statement's needs written at its position; `wAt_ret`: what is written at a `ret`'s position is written by the path's
  events (its guarantees, `PostOkC`).
* `HFact.holds_dom` (**dominance**): a fact established by a top-level statement at `q'` (holding at `q' + 1` when
  `q'` runs) holds at every later position `q` of its block a path runs: a checker's scope `[q' + 1, e)` is enough.
* Branches: `HFact.cond_zero`, `cond_nonzero`, `cond_arm` (a branch's condition on its positions, `runs_zero`,
  `runs_sel`), `eq_of_zero` (`zeroEq`'s equation); joins: `HFact.holds_join_ite`, `holds_join_match` (a fact each
  falling arm establishes by its end holds after the branch), `holds_arm_end` (an arm's top-level fact at its end).
* At a `ret` (`retC1_ok`'s parts): `HFact.post_at_ret`, `postR_at_ret`, `postP_at_ret` (an own guarantee's instance
  written at the `ret`'s position is written by the path's events), `retEq_of_eq`, `retV_of_sv`, `retM_of_env`.
* The facts a statement establishes (`HeapCStmt.lean`'s steps, restated): an atom's writes (`HFact.w_after_load`),
  a call's guarantees at its words (`wAt_call`, `HFact.w_after_post`, `HFact.run_after_postR`), each at `q + 1`.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Local

@[expose] public section

/-! ## Positioned events -/

/-- An outcome whose events carry positions. -/
inductive OutP where
  | fall (es : List (ℕ × Ev))
  | ret (es : List (ℕ × Ev)) (vs : List V)
  | stuck

/-- Events before an outcome. -/
def OutP.pre (es : List (ℕ × Ev)) : OutP → OutP
  | .fall es' => .fall (es ++ es')
  | .ret es' vs => .ret (es ++ es') vs
  | .stuck => .stuck

/-- An outcome, then `k` if it falls through. -/
def OutP.seq : OutP → OutP → OutP
  | .fall es, k => k.pre es
  | .ret es vs, _ => .ret es vs
  | .stuck, _ => .stuck

/-- An outcome's events. -/
def OutP.evs : OutP → List (ℕ × Ev)
  | .fall es => es
  | .ret es _ => es
  | .stuck => []

/-- The outcome without positions. -/
def OutP.erase : OutP → Out
  | .fall es => .fall (es.map Prod.snd)
  | .ret es vs => .ret (es.map Prod.snd) vs
  | .stuck => .stuck

/-- An outcome's events, all at the position `p`. -/
def outAt (p : ℕ) : Out → OutP
  | .fall es => .fall (es.map fun e ↦ (p, e))
  | .ret es vs => .ret (es.map fun e ↦ (p, e)) vs
  | .stuck => .stuck

mutual
/-- `walk1` with positions, the statement at `p`. -/
noncomputable def walk1P (σ : Val) (p : ℕ) : Stmt → OutP
  | .atom a => .fall [(p, .atom a)]
  | .ite c z n => (if σ c = 0 then walkP σ (p + 1) z else walkP σ (p + 1 + sizeL z) n).pre [(p, .inK c)]
  | .match_ x arms => walkArmsP σ x 0 (p + 1) arms
  | .call f args rets => .fall [(p, .call f args rets)]
  | .callIf c f args => .fall [(p, .inK c), (p, if σ c = 0 then .skip f args else .call f args [])]
  | .dispatch x fs args rets => outAt p (pick σ x args rets 0 fs)
  | .ret vs => .ret [] vs

/-- `walk` with positions, the block at `p`. -/
noncomputable def walkP (σ : Val) (p : ℕ) : List Stmt → OutP
  | [] => .fall []
  | s :: ss => (walk1P σ p s).seq (walkP σ (p + size s) ss)

/-- `walkArms` with positions, the arms from `a`. -/
noncomputable def walkArmsP (σ : Val) (x : V) : ℕ → ℕ → List (List Stmt) → OutP
  | _, _, [] => .stuck
  | j, a, b :: bs => if σ x = ofK (addressOfIndex j) then walkP σ a b else walkArmsP σ x (j + 1) (a + sizeL b) bs
end

/-- **The events a statement makes at its own position** on the path: an atom, a branch's guard, a call, a
conditional call's guard and its call or skip, a dispatch's call. -/
def EvAt (σ : Val) : Stmt → Ev → Prop
  | .atom a, e => e = .atom a
  | .ite c _ _, e => e = .inK c
  | .call f args rets, e => e = .call f args rets
  | .callIf c f args, e => e = .inK c ∨ e = if σ c = 0 then .skip f args else .call f args []
  | .dispatch x fs args rets, e => e ∈ (pick σ x args rets 0 fs).evs
  | _, _ => False

/-- **The path's events before position `q`**, the block at `p`. -/
noncomputable def Before (σ : Val) (p : ℕ) (ss : List Stmt) (q : ℕ) : List Ev :=
  ((walkP σ p ss).evs.filter fun x ↦ decide (x.1 < q)).map Prod.snd

/-- **Written when the path reaches position `q`**: the own preconditions, and the writes of its events before. -/
def WAt (sigOf : FnId → HSig) (H : HCert) (rd : Reader) (σ : Val) (ws0 : List E) (p : ℕ) (ss : List Stmt) (q : ℕ)
    (x : K) : Prop :=
  WrittenC sigOf H rd σ ws0 (Before σ p ss q) x

section

variable {σ : Val}

theorem OutP.evs_pre (es : List (ℕ × Ev)) (o : OutP) : ∀ x ∈ (o.pre es).evs, x ∈ es ∨ x ∈ o.evs := by
  intro x hx; cases o <;> simp_all [OutP.pre, OutP.evs]

theorem OutP.erase_pre (es : List (ℕ × Ev)) (o : OutP) : (o.pre es).erase = o.erase.pre (es.map Prod.snd) := by
  cases o <;> simp [OutP.pre, OutP.erase, Out.pre]

theorem OutP.erase_seq (o k : OutP) : (o.seq k).erase = o.erase.seq k.erase := by
  cases o <;> cases k <;> simp [OutP.seq, OutP.pre, OutP.erase, Out.seq, Out.pre]

theorem outAt_erase (p : ℕ) (o : Out) : (outAt p o).erase = o := by
  cases o <;> simp [outAt, OutP.erase, Function.comp_def]

theorem outAt_evs (p : ℕ) (o : Out) : (outAt p o).evs = o.evs.map fun e ↦ (p, e) := by
  cases o <;> rfl

theorem OutP.erase_evs (o : OutP) : o.erase.evs = o.evs.map Prod.snd := by
  cases o <;> rfl

mutual
/-- **The positioned walk is the walk.** -/
theorem walk1P_erase : ∀ (p : ℕ) (s : Stmt), (walk1P σ p s).erase = walk1 σ s
  | _, .atom _ => rfl
  | p, .ite c z n => by
      rw [walk1P, walk1, OutP.erase_pre]
      split_ifs
      · rw [walkP_erase]; rfl
      · rw [walkP_erase]; rfl
  | p, .match_ x arms => by rw [walk1P, walk1]; exact walkArmsP_erase x 0 (p + 1) arms
  | _, .call .. => rfl
  | p, .callIf c f args => rfl
  | p, .dispatch .. => by rw [walk1P, walk1, outAt_erase]
  | _, .ret _ => rfl

theorem walkP_erase : ∀ (p : ℕ) (ss : List Stmt), (walkP σ p ss).erase = walk σ ss
  | _, [] => rfl
  | p, s :: ss => by rw [walkP, walk, OutP.erase_seq, walk1P_erase, walkP_erase]

theorem walkArmsP_erase (x : V) : ∀ (j a : ℕ) (bs : List (List Stmt)), (walkArmsP σ x j a bs).erase = walkArms σ x j bs
  | _, _, [] => rfl
  | j, a, b :: bs => by
      rw [walkArmsP, walkArms]
      split_ifs
      exacts [walkP_erase a b, walkArmsP_erase x (j + 1) _ bs]
end

theorem walkP_evs (p : ℕ) (ss : List Stmt) : (walkP σ p ss).evs.map Prod.snd = (walk σ ss).evs := by
  rw [← OutP.erase_evs, walkP_erase]

/-! ## Events in order of position -/

/-- Positions in `[lo, hi)`, in order. -/
def Srt (lo hi : ℕ) (l : List (ℕ × Ev)) : Prop := (∀ x ∈ l, lo ≤ x.1 ∧ x.1 < hi) ∧ l.Pairwise fun a b ↦ a.1 ≤ b.1

theorem Srt.weaken {lo hi lo' hi' : ℕ} {l : List (ℕ × Ev)} (h : Srt lo hi l) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    Srt lo' hi' l :=
  ⟨fun x hx ↦ by have := h.1 x hx; omega, h.2⟩

theorem Srt.append {lo m hi : ℕ} {l1 l2 : List (ℕ × Ev)} (h1 : Srt lo m l1) (h2 : Srt m hi l2) (hl : lo ≤ m)
    (hm : m ≤ hi) : Srt lo hi (l1 ++ l2) :=
  ⟨fun x hx ↦ by
    rcases List.mem_append.mp hx with hx | hx
    · have := h1.1 x hx; omega
    · have := h2.1 x hx; omega,
   List.pairwise_append.mpr ⟨h1.2, h2.2, fun a ha b hb ↦ by have := h1.1 a ha; have := h2.1 b hb; omega⟩⟩

theorem Srt.nil {lo hi : ℕ} : Srt lo hi [] := ⟨fun _ h ↦ (by cases h), List.Pairwise.nil⟩

theorem Srt.const {lo hi p : ℕ} (hp : lo ≤ p ∧ p < hi) {l : List (ℕ × Ev)} (h : ∀ x ∈ l, x.1 = p) : Srt lo hi l :=
  ⟨fun x hx ↦ by rw [h x hx]; exact hp, List.pairwise_of_forall_mem_list fun a ha b hb ↦ by rw [h a ha, h b hb]⟩

theorem Srt.pre {lo m hi : ℕ} {es : List (ℕ × Ev)} {o : OutP} (h1 : Srt lo m es) (h2 : Srt m hi o.evs)
    (hl : lo ≤ m) (hm : m ≤ hi) : Srt lo hi (o.pre es).evs := by
  cases o with
  | fall es' => exact h1.append h2 hl hm
  | ret es' _ => exact h1.append h2 hl hm
  | stuck => exact .nil

theorem Srt.seq {lo m hi : ℕ} {o k : OutP} (h1 : Srt lo m o.evs) (h2 : Srt m hi k.evs) (hl : lo ≤ m)
    (hm : m ≤ hi) : Srt lo hi (o.seq k).evs := by
  cases o with
  | fall es => exact Srt.pre h1 h2 hl hm
  | ret es _ => exact h1.weaken le_rfl hm
  | stuck => exact .nil


theorem OutP.evs_seq {o k : OutP} {x : ℕ × Ev} (h : x ∈ (o.seq k).evs) : x ∈ o.evs ∨ (Falls o.erase ∧ x ∈ k.evs) := by
  cases o with
  | fall es =>
    rcases OutP.evs_pre es k x h with h | h
    exacts [.inl h, .inr ⟨⟨_, rfl⟩, h⟩]
  | ret es vs => exact .inl h
  | stuck => simp [OutP.seq, OutP.evs] at h

theorem OutP.mem_pre_l {o : OutP} {es : List (ℕ × Ev)} {x : ℕ × Ev} (ho : o ≠ .stuck) (h : x ∈ es) :
    x ∈ (o.pre es).evs := by
  cases o <;> simp_all [OutP.pre, OutP.evs]

theorem OutP.mem_pre_r {o : OutP} {es : List (ℕ × Ev)} {x : ℕ × Ev} (h : x ∈ o.evs) : x ∈ (o.pre es).evs := by
  cases o <;> simp_all [OutP.pre, OutP.evs]

theorem OutP.pre_ne {o : OutP} {es : List (ℕ × Ev)} (h : o.pre es ≠ .stuck) : o ≠ .stuck := by
  rintro rfl; exact h rfl

theorem OutP.seq_ne {o k : OutP} (h : o.seq k ≠ .stuck) : o ≠ .stuck ∧ ∀ es, o = .fall es → k ≠ .stuck :=
  ⟨by rintro rfl; exact h rfl, by rintro es rfl rfl; exact h rfl⟩

theorem OutP.mem_seq_l {o k : OutP} {x : ℕ × Ev} (hk : ∀ es, o = .fall es → k ≠ .stuck) (h : x ∈ o.evs) :
    x ∈ (o.seq k).evs := by
  cases o with
  | fall es => exact OutP.mem_pre_l (hk es rfl) h
  | ret es vs => exact h
  | stuck => cases h

theorem OutP.mem_seq_r {es : List (ℕ × Ev)} {k : OutP} {x : ℕ × Ev} (h : x ∈ k.evs) :
    x ∈ ((OutP.fall es).seq k).evs :=
  OutP.mem_pre_r h

theorem OutP.falls_erase {o : OutP} (h : Falls o.erase) : ∃ es, o = .fall es := by
  obtain ⟨es, h⟩ := h
  cases o with
  | fall es' => exact ⟨es', rfl⟩
  | ret _ _ => cases h
  | stuck => cases h

theorem walkP_ne_stuck {p : ℕ} {ss : List Stmt} (h : walk σ ss ≠ .stuck) : walkP σ p ss ≠ .stuck := fun hs ↦
  h (by rw [← walkP_erase p, hs]; rfl)

mutual
theorem walk1P_srt : ∀ (p : ℕ) (s : Stmt), Srt p (p + size s) (walk1P σ p s).evs
  | p, .atom a => Srt.const ⟨le_rfl, by simp [size]⟩ (by simp [walk1P, OutP.evs])
  | p, .ite c z n => by
      rw [walk1P]
      have hs : size (.ite c z n) = sizeL z + sizeL n + 1 := rfl
      refine Srt.pre (m := p + 1) (Srt.const ⟨le_rfl, by omega⟩ (by simp)) ?_ (by omega) (by omega)
      split_ifs
      · exact (walkP_srt (p + 1) z).weaken le_rfl (by omega)
      · exact (walkP_srt (p + 1 + sizeL z) n).weaken (by omega) (by omega)
  | p, .match_ x arms => by
      rw [walk1P]
      have hs : size (.match_ x arms) = sizeA arms + 1 := rfl
      exact (walkArmsP_srt x 0 (p + 1) arms).weaken (by omega) (by omega)
  | p, .call .. => Srt.const ⟨le_rfl, by simp [size]⟩ (by simp [walk1P, OutP.evs])
  | p, .callIf .. => Srt.const ⟨le_rfl, by simp [size]⟩ (by simp [walk1P, OutP.evs])
  | p, .dispatch .. => by
      rw [walk1P, outAt_evs]
      exact Srt.const ⟨le_rfl, by simp [size]⟩ (by simp)
  | _, .ret _ => Srt.nil

theorem walkP_srt : ∀ (p : ℕ) (ss : List Stmt), Srt p (p + sizeL ss) (walkP σ p ss).evs
  | _, [] => Srt.nil
  | p, s :: ss => by
      rw [walkP]
      have : sizeL (s :: ss) = size s + sizeL ss := rfl
      exact Srt.seq (walk1P_srt p s) ((walkP_srt (p + size s) ss).weaken le_rfl (by omega)) (by omega) (by omega)

theorem walkArmsP_srt (x : V) : ∀ (j a : ℕ) (bs : List (List Stmt)), Srt a (a + sizeA bs) (walkArmsP σ x j a bs).evs
  | _, _, [] => Srt.nil
  | j, a, b :: bs => by
      rw [walkArmsP]
      have : sizeA (b :: bs) = sizeL b + sizeA bs := rfl
      split_ifs
      · exact (walkP_srt a b).weaken le_rfl (by omega)
      · exact (walkArmsP_srt x (j + 1) (a + sizeL b) bs).weaken (by omega) (by omega)
end

mutual
/-- **Each positioned event is made by a run statement in its own place.** -/
theorem walk1P_mem : ∀ (p : ℕ) (s : Stmt) {q : ℕ} {e : Ev}, (q, e) ∈ (walk1P σ p s).evs →
    (q = p ∧ EvAt σ s e) ∨ ∃ s' c', AtS p s q s' c' ∧ RunsS σ p s q ∧ EvAt σ s' e
  | p, .atom a, q, e, h => by
      simp only [walk1P, OutP.evs, List.mem_singleton, Prod.mk.injEq] at h
      exact .inl ⟨h.1, h.2⟩
  | p, .ite c z n, q, e, h => by
      rw [walk1P] at h
      rcases OutP.evs_pre _ _ _ h with h | h
      · simp only [List.mem_singleton, Prod.mk.injEq] at h; exact .inl ⟨h.1, h.2⟩
      · right
        split_ifs at h with h0
        · obtain ⟨s', c', h1, h2, h3⟩ := walkP_mem ⟨p + 1 + sizeL z, p, p + 1⟩ (p + 1) z h
          exact ⟨s', c', .zero h1, by simp only [RunsS]; exact .inr (.inl ⟨h0, h2⟩), h3⟩
        · obtain ⟨s', c', h1, h2, h3⟩ :=
            walkP_mem ⟨p + 1 + sizeL z + sizeL n, p, p + 1 + sizeL z⟩ (p + 1 + sizeL z) n h
          exact ⟨s', c', .nonzero h1, by simp only [RunsS]; exact .inr (.inr ⟨h0, h2⟩), h3⟩
  | p, .match_ x arms, q, e, h => by
      rw [walk1P] at h
      obtain ⟨s', c', h1, h2, h3⟩ := walkArmsP_mem p x arms 0 (p + 1) h
      exact .inr ⟨s', c', .arm h1, by simp only [RunsS]; exact .inr h2, h3⟩
  | p, .call f args rets, q, e, h => by
      simp only [walk1P, OutP.evs, List.mem_singleton, Prod.mk.injEq] at h
      exact .inl ⟨h.1, h.2⟩
  | p, .callIf c f args, q, e, h => by
      simp only [walk1P, OutP.evs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      left
      rcases h with h | h
      exacts [⟨h.1, .inl h.2⟩, ⟨h.1, .inr h.2⟩]
  | p, .dispatch x fs args rets, q, e, h => by
      rw [walk1P, outAt_evs] at h
      obtain ⟨e', he', hx⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact .inl ⟨rfl, he'⟩
  | p, .ret vs, q, e, h => by simp [walk1P, OutP.evs] at h

theorem walkP_mem : ∀ (c : Ctx) (p : ℕ) (ss : List Stmt) {q : ℕ} {e : Ev}, (q, e) ∈ (walkP σ p ss).evs →
    ∃ s c', AtL c p ss q s c' ∧ RunsL σ p ss q ∧ EvAt σ s e
  | c, p, [], q, e, h => by simp [walkP, OutP.evs] at h
  | c, p, s :: ss, q, e, h => by
      rw [walkP] at h
      rcases OutP.evs_seq h with h | ⟨hf, h⟩
      · rcases walk1P_mem p s h with ⟨rfl, hev⟩ | ⟨s', c', h1, h2, h3⟩
        · exact ⟨s, c, .head c _ s ss, .inl (runsS_self σ _ s), hev⟩
        · exact ⟨s', c', .inside h1, .inl h2, h3⟩
      · rw [walk1P_erase] at hf
        obtain ⟨s', c', h1, h2, h3⟩ := walkP_mem c (p + size s) ss h
        exact ⟨s', c', .tail h1, .inr ⟨hf, h2⟩, h3⟩

theorem walkArmsP_mem : ∀ (t : ℕ) (x : V) (bs : List (List Stmt)) (j a : ℕ) {q : ℕ} {e : Ev},
    (q, e) ∈ (walkArmsP σ x j a bs).evs → ∃ s c', AtA t a bs q s c' ∧ RunsA σ x j a bs q ∧ EvAt σ s e
  | t, x, [], j, a, q, e, h => by simp [walkArmsP, OutP.evs] at h
  | t, x, b :: bs, j, a, q, e, h => by
      rw [walkArmsP] at h
      split_ifs at h with h0
      · obtain ⟨s, c', h1, h2, h3⟩ := walkP_mem ⟨a + sizeL b, t, a⟩ a b h
        exact ⟨s, c', .here h1, by simp only [RunsA]; exact .inl ⟨h0, h2⟩, h3⟩
      · obtain ⟨s, c', h1, h2, h3⟩ := walkArmsP_mem t x bs (j + 1) (a + sizeL b) h
        exact ⟨s, c', .next h1, by simp only [RunsA]; exact .inr ⟨h0, h2⟩, h3⟩
end

/-- A statement's own events, at its position. -/
theorem mem_walk1P_self (p : ℕ) : ∀ (s : Stmt) {e : Ev}, walk1P σ p s ≠ .stuck → EvAt σ s e →
    (p, e) ∈ (walk1P σ p s).evs
  | .atom a, e, _, h => by rw [show e = _ from h]; exact List.mem_singleton_self _
  | .ite c z n, e, hs, h => by
      rw [show e = _ from h]
      rw [walk1P] at hs ⊢
      exact OutP.mem_pre_l (OutP.pre_ne hs) (List.mem_singleton_self _)
  | .call .., e, _, h => by rw [show e = _ from h]; exact List.mem_singleton_self _
  | .callIf c f args, e, _, h => by
      rcases h with h | h <;> rw [h]
      exacts [List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self]
  | .dispatch x fs args rets, e, _, h => by
      rw [walk1P, outAt_evs]
      exact List.mem_map.mpr ⟨e, h, rfl⟩
  | .match_ .., _, _, h => h.elim
  | .ret _, _, _, h => h.elim

mutual
theorem mem_walk1P : ∀ {p : ℕ} {s : Stmt} {q : ℕ} {s' : Stmt} {c' : Ctx}, AtS p s q s' c' → RunsS σ p s q →
    walk1P σ p s ≠ .stuck → ∀ {e : Ev}, EvAt σ s' e → (q, e) ∈ (walk1P σ p s).evs
  | p, _, q, s', c', @AtS.zero _ x z n _ _ _ h, hr, hs, e, he => by
      have hq := atL_range h
      simp only [RunsS] at hr
      rcases hr with rfl | ⟨h0, hr⟩ | ⟨h0, hr⟩
      · omega
      · rw [walk1P, ite_eq_left h0] at hs ⊢
        exact OutP.mem_pre_r (mem_walkP h hr (OutP.pre_ne hs) he)
      · have := runsL_range hr; omega
  | p, _, q, s', c', @AtS.nonzero _ x z n _ _ _ h, hr, hs, e, he => by
      have hq := atL_range h
      simp only [RunsS] at hr
      rcases hr with rfl | ⟨h0, hr⟩ | ⟨h0, hr⟩
      · omega
      · have := runsL_range hr; omega
      · rw [walk1P, ite_eq_right h0] at hs ⊢
        exact OutP.mem_pre_r (mem_walkP h hr (OutP.pre_ne hs) he)
  | p, _, q, s', c', @AtS.arm _ x arms _ _ _ h, hr, hs, e, he => by
      have hq := atA_range h
      simp only [RunsS] at hr
      rcases hr with rfl | hr
      · omega
      · rw [walk1P] at hs ⊢
        exact mem_walkArmsP h hr hs he

theorem mem_walkP : ∀ {c : Ctx} {p : ℕ} {ss : List Stmt} {q : ℕ} {s : Stmt} {c' : Ctx}, AtL c p ss q s c' →
    RunsL σ p ss q → walkP σ p ss ≠ .stuck → ∀ {e : Ev}, EvAt σ s e → (q, e) ∈ (walkP σ p ss).evs
  | _, p, s :: _, _, _, _, .head .., _, hs, _, he => by
      rw [walkP] at hs ⊢
      have hn := OutP.seq_ne hs
      exact OutP.mem_seq_l hn.2 (mem_walk1P_self p s hn.1 he)
  | _, p, s :: _, _, _, _, .inside h, hr, hs, _, he => by
      rw [walkP] at hs ⊢
      have hn := OutP.seq_ne hs
      simp only [RunsL] at hr
      rcases hr with hr | ⟨-, hr⟩
      · exact OutP.mem_seq_l hn.2 (mem_walk1P h hr hn.1 he)
      · have := atS_range h; have := runsL_range hr; omega
  | _, p, s :: _, _, _, _, .tail h, hr, hs, _, he => by
      rw [walkP] at hs ⊢
      have hq := atL_range h
      simp only [RunsL] at hr
      rcases hr with hr | ⟨hf, hr⟩
      · have := runsS_range hr; omega
      · obtain ⟨es, hes⟩ := OutP.falls_erase (o := walk1P σ p s) (by rw [walk1P_erase]; exact hf)
        rw [hes] at hs ⊢
        exact OutP.mem_seq_r (mem_walkP h hr ((OutP.seq_ne hs).2 es rfl) he)

theorem mem_walkArmsP : ∀ {t a : ℕ} {bs : List (List Stmt)} {q : ℕ} {s : Stmt} {c' : Ctx} {j : ℕ} {x : V},
    AtA t a bs q s c' → RunsA σ x j a bs q → walkArmsP σ x j a bs ≠ .stuck → ∀ {e : Ev}, EvAt σ s e →
      (q, e) ∈ (walkArmsP σ x j a bs).evs
  | _, a, b :: bs, _, _, _, j, x, .here h, hr, hs, _, he => by
      simp only [RunsA] at hr
      rw [walkArmsP] at hs ⊢
      rcases hr with ⟨h0, hr⟩ | ⟨h0, hr⟩
      · rw [ite_eq_left h0] at hs ⊢; exact mem_walkP h hr hs he
      · have := atL_range h; have := runsA_range hr; omega
  | _, a, b :: bs, _, _, _, j, x, .next h, hr, hs, _, he => by
      simp only [RunsA] at hr
      rw [walkArmsP] at hs ⊢
      rcases hr with ⟨h0, hr⟩ | ⟨h0, hr⟩
      · have := atA_range h; have := runsL_range hr; omega
      · rw [ite_eq_right h0] at hs ⊢; exact mem_walkArmsP h hr hs he
end

/-! ## Written before a position -/

theorem mem_before {p : ℕ} {ss : List Stmt} {q x : ℕ} {e : Ev} (h : (x, e) ∈ (walkP σ p ss).evs) (hx : x < q) :
    e ∈ Before σ p ss q :=
  List.mem_map.mpr ⟨(x, e), List.mem_filter.mpr ⟨h, by simpa using hx⟩, rfl⟩

theorem before_mono {p : ℕ} {ss : List Stmt} {q q' : ℕ} (h : q ≤ q') {e : Ev} (he : e ∈ Before σ p ss q) :
    e ∈ Before σ p ss q' := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
  obtain ⟨hy, hl⟩ := List.mem_filter.mp hy
  exact mem_before hy (by simp only [decide_eq_true_eq] at hl; omega)

/-- The events before a position are the path's. -/
theorem before_sub {p : ℕ} {ss : List Stmt} {q : ℕ} {e : Ev} (he : e ∈ Before σ p ss q) : e ∈ (walk σ ss).evs := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
  rw [← walkP_evs p]
  exact List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, rfl⟩

/-- **An event of a path, split**: made by a run statement at a position `q`, every event before `q` before it. -/
theorem walk_split (c : Ctx) (p : ℕ) (ss : List Stmt) {es1 es2 : List Ev} {e : Ev}
    (h : (walk σ ss).evs = es1 ++ e :: es2) :
    ∃ q s c', AtL c p ss q s c' ∧ RunsL σ p ss q ∧ EvAt σ s e ∧ ∀ e' ∈ Before σ p ss q, e' ∈ es1 := by
  rw [← walkP_evs p] at h
  obtain ⟨L1, L2', hL, h1, h2⟩ := List.map_eq_append_iff.mp h
  obtain ⟨x, L2, rfl, hx, -⟩ := List.map_eq_cons_iff.mp h2
  have hmem : (x.1, x.2) ∈ (walkP σ p ss).evs := by rw [hL]; simp
  obtain ⟨s, c', hat, hr, hev⟩ := walkP_mem c p ss hmem
  refine ⟨x.1, s, c', hat, hr, hx ▸ hev, fun e' he' ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he'
  obtain ⟨hy, hlt⟩ := List.mem_filter.mp hy
  simp only [decide_eq_true_eq] at hlt
  have hsrt := (walkP_srt (σ := σ) p ss).2
  rw [hL] at hy hsrt
  rcases List.mem_append.mp hy with hy | hy
  · rw [← h1]; exact List.mem_map.mpr ⟨y, hy, rfl⟩
  · rcases List.mem_cons.mp hy with rfl | hy
    · omega
    · have := (List.pairwise_cons.mp (List.pairwise_append.mp hsrt).2.1).1 y hy
      omega

section

variable {sigOf : FnId → HSig} {H : HCert} {rd : Reader} {ws0 : List E} {p : ℕ} {ss : List Stmt}

theorem writtenC_mono {es es' : List Ev} (h : ∀ e ∈ es, e ∈ es') {x : K} (hx : WrittenC sigOf H rd σ ws0 es x) :
    WrittenC sigOf H rd σ ws0 es' x :=
  hx.imp id fun ⟨e, he, hw⟩ ↦ ⟨e, h e he, hw⟩

/-- **What is written grows along the positions.** -/
theorem wAt_mono {q q' : ℕ} (h : q ≤ q') {x : K} (hx : WAt sigOf H rd σ ws0 p ss q x) :
    WAt sigOf H rd σ ws0 p ss q' x :=
  writtenC_mono (fun _ he ↦ before_mono h he) hx

/-- **A statement's own events are written from the next position**, on a path that does not get stuck. -/
theorem wAt_after {c : Ctx} {q : ℕ} {s : Stmt} {c' : Ctx} (hat : AtL c p ss q s c') (hr : RunsL σ p ss q)
    (hs : walk σ ss ≠ .stuck) {e : Ev} (he : EvAt σ s e) {x : K} (hx : EvW sigOf H.far rd σ e x) :
    WAt sigOf H rd σ ws0 p ss (q + 1) x :=
  .inr ⟨e, mem_before (mem_walkP hat hr (walkP_ne_stuck hs) he) (Nat.lt_succ_self q), hx⟩

/-- **What is written at a position of a returning path is written by its events.** -/
theorem wAt_ret {es : List Ev} {vs : List V} (hw : walk σ ss = .ret es vs) (q : ℕ) {x : K}
    (h : WAt sigOf H rd σ ws0 p ss q x) : WrittenC sigOf H rd σ ws0 es x :=
  writtenC_mono (fun e he ↦ by have := before_sub he; rwa [hw] at this) h

/-- **A path's needs, from each run statement's at its position** (`ReadsOkP`, `HeapCSpec.sound`'s first part): each
event a run statement makes needs only what is written before its position, once the calls before have their
callees' returned words. -/
theorem readsOkP_of_pos (c : Ctx)
    (h : ∀ q s c', AtL c p ss q s c' → RunsL σ p ss q → ∀ e, EvAt σ s e →
      (∀ e' ∈ Before σ p ss q, EvM sigOf rd σ e') → ReqOk sigOf H rd σ (WAt sigOf H rd σ ws0 p ss q) e) :
    ReadsOkP sigOf H rd σ ws0 (walk σ ss).evs := by
  intro es1 e es2 hes hM
  obtain ⟨q, s, c', hat, hr, hev, hb⟩ := walk_split c p ss hes
  exact ReqOk.mono (fun x hx ↦ writtenC_mono hb hx) (h q s c' hat hr e hev fun e' he' ↦ hM e' (hb e' he'))

/-- **Dominance**: a fact a top-level statement at `q'` establishes (holding from `q' + 1` where `q'` runs) holds
at each later position `q < e` of its block (`e` its block's end) that the path runs. -/
theorem HFact.holds_dom {c : Ctx} (hc : c.e = p + sizeL ss) {q' : ℕ} {s' : Stmt} {c' : Ctx}
    (hat : AtL c p ss q' s' c') {q : ℕ} (hlt : q' < q) (he : q < c'.e) (hr : RunsL σ p ss q) {f : HFact}
    (hf : RunsL σ p ss q' → f.Holds rd (WAt sigOf H rd σ ws0 p ss (q' + 1)) σ) :
    f.Holds rd (WAt sigOf H rd σ ws0 p ss q) σ :=
  (hf (runs_dom hc hat hlt.le he hr)).mono fun _ hx ↦ wAt_mono hlt hx

/-! ## Branches and joins -/

/-- **An `ite`'s guard is `0` on its zero branch.** -/
theorem HFact.cond_zero {c : Ctx} {t k : ℕ} {z n : List Stmt} {c0 : Ctx} {q : ℕ}
    (hat : AtL c p ss t (.ite (V.n k) z n) c0) (h1 : t + 1 ≤ q) (h2 : q < t + 1 + sizeL z) (hr : RunsL σ p ss q)
    {W : K → Prop} : (HFact.cond (.zero k)).Holds rd W σ :=
  runs_zero hat h1 h2 hr

/-- **An `ite`'s guard is not `0` on its nonzero branch.** -/
theorem HFact.cond_nonzero {c : Ctx} {t k : ℕ} {z n : List Stmt} {c0 : Ctx} {q : ℕ}
    (hat : AtL c p ss t (.ite (V.n k) z n) c0) (h1 : t + 1 + sizeL z ≤ q) (h2 : q < t + 1 + sizeL z + sizeL n)
    (hr : RunsL σ p ss q) {W : K → Prop} : (HFact.cond (.nonzero k)).Holds rd W σ :=
  runs_nonzero hat h1 h2 hr

/-- **A `match`'s selector is `g^i` on its arm `i`.** -/
theorem HFact.cond_arm {c : Ctx} {t k : ℕ} {arms : List (List Stmt)} {c0 : Ctx} {q : ℕ}
    (hat : AtL c p ss t (.match_ (V.n k) arms) c0) (i : ℕ) (h1 : t + 1 + sizeA (arms.take i) ≤ q)
    (h2 : q < t + 1 + sizeA (arms.take (i + 1))) (hr : RunsL σ p ss q) {W : K → Prop} :
    (HFact.cond (.arm k i)).Holds rd W σ :=
  runs_sel hat i h1 h2 hr

/-- **The equation an `ite`'s zero branch keeps** (`zeroEq`): the guard `a + b` being `0`, `a = b` (characteristic
2). -/
theorem HFact.eq_of_zero {W : K → Prop} {k : ℕ} {a b : CCell} (hs : (HFact.sum k a b).Holds rd W σ)
    (h0 : (HFact.cond (.zero k)).Holds rd W σ) : (HFact.eq a b).Holds rd W σ :=
  CoreMode.char2_eq (by rw [← (hs : σ (V.n k) = _)]; exact h0)

/-- **A fact a falling arm establishes at a top-level statement holds at the arm's end**: the arm (of context `ca`,
its branch before it) falls through, so runs that statement. -/
theorem HFact.holds_arm_end {a : ℕ} {b : List Stmt} {ca : Ctx} (hca : ca.t < a) {qa : ℕ} {s : Stmt}
    (hat : AtL ca a b qa s ca) (hf : Falls (walk σ b)) {f : HFact}
    (hh : RunsL σ a b qa → f.Holds rd (WAt sigOf H rd σ ws0 p ss (qa + 1)) σ) :
    f.Holds rd (WAt sigOf H rd σ ws0 p ss (a + sizeL b)) σ :=
  (hh (runsL_of_falls hf hat hca)).mono fun _ hx ↦ wAt_mono (atL_range hat).2 hx

/-- **A join after an `ite`**: a fact each branch establishes by its end, where it is taken and falls through,
holds at every later position of the `ite`'s block that the path runs. -/
theorem HFact.holds_join_ite {c : Ctx} {t : ℕ} {x : V} {z n : List Stmt} {c0 : Ctx}
    (hat : AtL c p ss t (.ite x z n) c0) {q : ℕ} (h1 : t + size (.ite x z n) ≤ q) (h2 : q < c0.e)
    (hr : RunsL σ p ss q) {f : HFact}
    (hz : σ x = 0 → Falls (walk σ z) → f.Holds rd (WAt sigOf H rd σ ws0 p ss (t + 1 + sizeL z)) σ)
    (hn : σ x ≠ 0 → Falls (walk σ n) → f.Holds rd (WAt sigOf H rd σ ws0 p ss (t + 1 + sizeL z + sizeL n)) σ) :
    f.Holds rd (WAt sigOf H rd σ ws0 p ss q) σ := by
  have hsz : size (.ite x z n) = sizeL z + sizeL n + 1 := rfl
  have hf := falls_ite (runsL_after hat h1 h2 hr)
  by_cases h0 : σ x = 0
  · exact (hz h0 (hf.1 h0)).mono fun _ hx ↦ wAt_mono (by omega) hx
  · exact (hn h0 (hf.2 h0)).mono fun _ hx ↦ wAt_mono (by omega) hx

/-- **A join after a `match`**: a fact each arm `i` establishes by its end, where it is taken (`x = g^i`) and falls
through, holds at every later position of the `match`'s block that the path runs. -/
theorem HFact.holds_join_match {c : Ctx} {t : ℕ} {x : V} {arms : List (List Stmt)}
    {c0 : Ctx} (hat : AtL c p ss t (.match_ x arms) c0) {q : ℕ} (h1 : t + size (.match_ x arms) ≤ q) (h2 : q < c0.e)
    (hr : RunsL σ p ss q) {f : HFact}
    (ha : ∀ i b, arms[i]? = some b → σ x = ofK (addressOfIndex i) → Falls (walk σ b) →
      f.Holds rd (WAt sigOf H rd σ ws0 p ss (t + 1 + sizeA (arms.take (i + 1)))) σ) :
    f.Holds rd (WAt sigOf H rd σ ws0 p ss q) σ := by
  have hsz : size (.match_ x arms) = sizeA arms + 1 := rfl
  have hf := runsL_after hat h1 h2 hr
  simp only [walk1] at hf
  obtain ⟨i, b, hb, hx, hfb⟩ := walkArms_falls hf
  rw [Nat.zero_add] at hx
  have hle := sizeA_take_le arms (i + 1)
  exact (ha i b hb hx hfb).mono fun _ hx ↦ wAt_mono (by omega) hx

/-! ## The facts a statement establishes -/

/-- **A load's cell is written after it** (`atomC`'s write event): `p·g^off`, `p`'s monomial `m`. -/
theorem HFact.w_after_load {c : Ctx} {q : ℕ} {d : V} {k off : ℕ} {c' : Ctx}
    (hat : AtL c p ss q (.atom (.load d (V.n k) off)) c') (hr : RunsL σ p ss q) (hs : walk σ ss ≠ .stuck)
    {W : K → Prop} {m : CCell} (hm : (HFact.env k m).Holds rd W σ) :
    (HFact.w (m.shift off)).Holds rd (WAt sigOf H rd σ ws0 p ss (q + 1)) σ :=
  wAt_after hat hr hs rfl (Or.inl (show (m.shift off).addr σ = cellAt σ (V.n k) off from (cellAt_env hm off).symm))

/-- **A call's guarantees at its words are written after it** (`callC`'s pushes). -/
theorem wAt_call {c : Ctx} {q : ℕ} {f : FnId} {args rets : List V} {c' : Ctx}
    (hat : AtL c p ss q (.call f args rets) c') (hr : RunsL σ p ss q) (hs : walk σ ss ≠ .stuck) {x : K}
    (hx : PostSet rd (sigOf f) ((args ++ rets).map σ) x) : WAt sigOf H rd σ ws0 p ss (q + 1) x :=
  wAt_after hat hr hs (e := .call f args rets) rfl hx

/-- **A callee's `post` cell, instantiated at a call, is written after it.** -/
theorem HFact.w_after_post {c : Ctx} {q : ℕ} {f : FnId} {args rets : List V} {c' : Ctx}
    (hat : AtL c p ss q (.call f args rets) c') (hr : RunsL σ p ss q) (hs : walk σ ss ≠ .stuck) {ms : List CCell}
    (hms : MsOk (vw σ) ms (slotW ((args ++ rets).map σ))) {cs ci : CCell} (hc : cs ∈ (sigOf f).post)
    (hi : instC ms cs = some ci) : (HFact.w ci).Holds rd (WAt sigOf H rd σ ws0 p ss (q + 1)) σ :=
  HFact.w_of_inst hms hi (wAt_call hat hr hs (.inl (.inl ⟨cs, hc, rfl⟩)))

/-- **A callee's `postR` run, instantiated at a call, is written after it.** -/
theorem HFact.run_after_postR {c : Ctx} {q : ℕ} {f : FnId} {args rets : List V} {c' : Ctx}
    (hat : AtL c p ss q (.call f args rets) c') (hr : RunsL σ p ss q) (hs : walk σ ss ≠ .stuck) {ms : List CCell}
    (hms : MsOk (vw σ) ms (slotW ((args ++ rets).map σ))) {r : CRun} (hrr : r ∈ (sigOf f).postR) {R : PRun}
    (hi : instR ms r = some R) : (HFact.run R).Holds rd (WAt sigOf H rd σ ws0 p ss (q + 1)) σ :=
  HFact.run_of_inst hms hi fun _ hx ↦ wAt_call hat hr hs (.inl (.inr ⟨r, hrr, hx⟩))


/-! ## The own guarantees at a `ret` -/

/-- **An own `post` cell at a `ret`**: its instance at the slot monomials `ms` (the parameters' and the returned
words') written at the `ret`'s position gives it written by the path's events (`PostOkC`'s cells). -/
theorem HFact.post_at_ret {es : List Ev} {vs : List V} (hw : walk σ ss = .ret es vs) {q : ℕ} {ms : List CCell}
    {ws : List E} (hms : MsOk (vw σ) ms (slotW ws)) {c c' : CCell} (hi : instC ms c = some c')
    (hf : (HFact.w c').Holds rd (WAt sigOf H rd σ ws0 p ss q) σ) : WrittenC sigOf H rd σ ws0 es (c.addrW (slotW ws)) :=
  wAt_ret hw q (HFact.inst_of_w hms hi hf)

/-- **An own `postR` run at a `ret`**, as `post_at_ret`. -/
theorem HFact.postR_at_ret {es : List Ev} {vs : List V} (hw : walk σ ss = .ret es vs) {q : ℕ} {ms : List CCell}
    {ws : List E} (hms : MsOk (vw σ) ms (slotW ws)) {r : CRun} {R : PRun} (hi : instR ms r = some R)
    (hf : (HFact.run R).Holds rd (WAt sigOf H rd σ ws0 p ss q) σ) : r.F (WrittenC sigOf H rd σ ws0 es) (slotW ws) :=
  fun x hx ↦ wAt_ret hw q (HFact.inst_of_run hms hi hf x hx)

/-- **An own `postP` pointer fact at a `ret`**, as `post_at_ret`. -/
theorem HFact.postP_at_ret {es : List Ev} {vs : List V} (hw : walk σ ss = .ret es vs) {q : ℕ} {ms : List CCell}
    {ws : List E} (hms : MsOk (vw σ) ms (slotW ws)) {c c' : CCell} (hi : instC ms c = some c') {offs : List ℕ}
    (hf : (HFact.ptr c' offs).Holds rd (WAt sigOf H rd σ ws0 p ss q) σ) :
    ∀ x, PtrSet rd (c.addrW (slotW ws)) offs x → WrittenC sigOf H rd σ ws0 es x := fun x hx ↦ by
  have hc : c'.addr σ = c.addrW (slotW ws) := by rw [addr_eq, CCell.addrW, instC_ok hms hi, CCell.addrW]
  exact wAt_ret hw q (hf x (hc ▸ hx))

/-- **An own equation at return** (`RetEqOk`'s): its instance an equation that holds. -/
theorem HFact.retEq_of_eq {W : K → Prop} {ms : List CCell} {ws : List E} (hms : MsOk (vw σ) ms (slotW ws))
    {a b a' b' : CCell} (ha : instC ms a = some a') (hb : instC ms b = some b') (h : (HFact.eq a' b').Holds rd W σ) :
    a.valW (slotW ws) = b.valW (slotW ws) := by
  rw [← instC_ok hms ha, ← instC_ok hms hb]; exact h

/-- **An own word at return** (`RetVOk`'s): its instance a stored word. -/
theorem HFact.retV_of_sv {W : K → Prop} {ms : List CCell} {ws : List E} (hms : MsOk (vw σ) ms (slotW ws))
    {c m c' m' : CCell} (hc : instC ms c = some c') (hm : instC ms m = some m') (h : (HFact.sv c' m').Holds rd W σ) :
    rd (c.addrW (slotW ws)) = some (m.valW (slotW ws)) := by
  have h' : rd (c'.addr σ) = some (m'.valW (vw σ)) := h
  rwa [addr_eq, CCell.addrW, instC_ok hms hc, instC_ok hms hm, ← CCell.addrW] at h'

/-- **An own returned word's monomial** (`RetMOk`'s): the returned value's environment row, its monomial the
instance at the parameters' monomials `ms`. -/
theorem HFact.retM_of_env {W : K → Prop} {ms : List CCell} {ws : List E} (hms : MsOk (vw σ) ms (slotW ws)) {k : ℕ}
    {m c c' : CCell} (h : (HFact.env k m).Holds rd W σ) (hc : instC ms c = some c')
    (he : m.valW (vw σ) = c'.valW (vw σ)) : σ (V.n k) = c.valW (slotW ws) := by
  rw [← instC_ok hms hc, ← he]; exact HFact.env_valW h

end

end

end

end LeanVM.Guest.CoreMode
