/-
  LeanVM.Guest.Emit.CallSim

  The soundness steps of the emitter's calls, loop tails and returns: the run through `emitCall`,
  `emitTail` and `retCopies`, and the claims of `call`, `callIf` and `ret`.
-/

module

public import LeanVM.Guest.Emit.AtomSim
public import LeanVM.Guest.Local.CallSound

/-!
# Calls, loop tails and returns

The run through each piece of a call's lowering (`Emit/Emit.lean`), from a state it simulates
(`Sim`, no chain pending) to the state after it, the code agreeing with a later state:

* `derefsFrom_sim`, `storesNext_sim`: the stores and loads through a callee frame pointer.
* `emitCall_sim`: a call whose return registers are its own (`form` bit `2` clear): the condition
  is a word of `K`; not zero, the callee is entered at the frame `pv` the arguments were stored
  into (`CallFrame`, which gives its precondition `P`), its contract (`FunSpecLtReached`) returns
  the run with `Q pv`, the returned words those of the frame; the run is at the state after.
* `emitCallTail_sim`, `emitTail_sim`: a tail call, a conditional call's (bit `2`) or a loop's
  (`emitTail`, the next frame `fp·g^fs`): the callee's frame holds this frame's return registers
  (`tailJump_sim`), so a taken call returns to this function's caller.
* `retCopies_sim`: a return's copies, the returned words then the frame's return area.

The claims: `stmtSim_call`, `stmtSim_ret` (outside `main`), and `blockSim_cons_callIf`, a block
starting with a conditional call: a tail call has no claim of its own, as its taken path never
reaches the state after it, but the emitter makes `ret []` follow it (`St.tail`, `tail_next`),
whose `kret []` the return to the caller gives.

The callee's contract is `CalleeOk`: its precondition from the frame a call sets up is an explicit
hypothesis (callee contracts are discharged by the local check in phase 1). The plumbing's run is
`PlumbsSim`, a hypothesis until its step lemma lands.
-/

namespace LeanVM.Guest.EmitFacts

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
  LeanVM.Guest.Local LeanVM.Guest.Emit

public section

variable {E : Env}

/-! ## The run through emitted instructions -/

/-- The run at a state is at any state that keeps its output, offset, chain and scope. -/
theorem Sim.keep {st st' : Emit.St} {k : ℕ} (h : Sim E st k) (hk : Keeps st st') (hs : st'.sc = st.sc) :
    Sim E st' k := by
  refine ⟨h.le, ?_, hs ▸ h.scope, by rw [hk.2.1, hk.1]; exact h.pc⟩
  have := h.run
  unfold RunAt at this ⊢
  rw [hk.2.2.2, hk.2.1]
  exact this

/-- The run at the offset after a state's next instruction, which held, is at the state after it. -/
theorem Sim.put_at {st : Emit.St} {k k' : ℕ} {i : EInstr} (h : Sim E st k) (hc : st.chain = [])
    (hi : ∃ pc, ESem E pc i) (hk : k' ≤ E.Kb)
    (hs : SafeReached guestProgram E.L k' ⟨addressOfIndex (E.X.entry + st.pc + 1), E.fp⟩) : Sim E (put i st) k' :=
  ⟨hk, RunAt.of_safe (by rw [put_chain]; exact hc) (by rw [put_pc, ← Nat.add_assoc]; exact hs), h.scope.put hi,
    by rw [put_pc, put_out, h.pc]; rfl⟩

theorem instrOk_jump {X : Emit.Ctx} {ins : OffsetInstruction} {a b c : ℕ}
    (h : instrOk X ins (.jump a b c) = true) : ins = .jump a b c := by
  cases ins with
  | jump x y z =>
    simp only [instrOk, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rfl
  | _ => simp [instrOk] at h

/-- **A `JUMP` the state emits next** is the code's. -/
theorem code_jump {st fin : Emit.St} {k : ℕ} {oc od of : ℕ} (hS : Sim E st k) (hA : Agrees E fin)
    (hg : Grows (put (.jump oc od of) st) fin) : E.code[st.pc]? = some (.jump oc od of) := by
  obtain ⟨ins, hw, hok⟩ := agrees_put hA hg hS.pc
  rw [hw, instrOk_jump hok]

/-- A `DEREF fp[q]·g^o ↔ fp[c]` that held: the word at `o` of the frame `fp[q]` is `fp[c]`'s. -/
theorem deref_cell {κ : ℕ} {L : MemoryImage κ} {fp : K} {pc q o c : ℕ} (h : Guest.Holds L pc fp (.deref q o c .cell)) :
    ∃ p v, L.read (fp * addressOfIndex q) = some p ∧ IsInK p ∧ L.read (fp * addressOfIndex c) = some v ∧
      L.read (p.limb 0 * addressOfIndex o) = some v := by
  obtain ⟨p, v3, hp, hpK, h3, h4⟩ := h
  exact ⟨p, v3, hp, hpK, h3, h4⟩

/-- **Stores or loads through a frame pointer**, `DEREF fp[nfp]·g^(o + i) ↔ fp[cs[i]]`. -/
theorem derefsFrom_sim (hE : EnvOk E) (nfp : ℕ) : ∀ (o : ℕ) (cs : List ℕ) {st fin : Emit.St} {k : ℕ},
    Sim E st k → st.chain = [] → Agrees E fin → Grows (derefsFrom nfp o cs st) fin →
    ∃ k', k' ≤ k ∧ Sim E (derefsFrom nfp o cs st) k' ∧ (derefsFrom nfp o cs st).chain = [] ∧
      ∀ i (hi : i < cs.length), ∃ pc, Guest.Holds E.L pc E.fp (.deref nfp (o + i) cs[i] .cell)
  | o, [], st, fin, k, hS, hc, _, _ => ⟨k, le_rfl, hS, hc, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | o, c :: cs, st, fin, k, hS, hc, hA, hg => by
    have g1 : Grows (put (.deref nfp o c .cell) st) fin := (grows_derefsFrom nfp (o + 1) cs _).trans hg
    obtain ⟨k1, rfl, hh, hS1⟩ := sim_put hE rfl hA g1 hS hc
    obtain ⟨k2, hk2, hS2, hc2, hall⟩ := derefsFrom_sim hE nfp (o + 1) cs hS1 (by rw [put_chain]; exact hc) hA hg
    refine ⟨k2, by omega, hS2, hc2, fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      have hh' : Guest.Holds E.L _ E.fp (.deref nfp o c .cell) := hh
      exact ⟨_, by simpa using hh'⟩
    | succ i =>
      obtain ⟨pc, h⟩ := hall i (by simpa using hi)
      exact ⟨pc, by rw [show o + (i + 1) = o + 1 + i by omega]; simpa using h⟩

/-- **A statement's start**, but a `match`'s: no chain pending, the run there. -/
theorem chainOk_sim {s : Core.Stmt} (hs : ∀ x arms, s ≠ .match_ x arms) {st fin : Emit.St} {k : ℕ}
    (hS : Sim E st k) (hA : Agrees E fin) (hg : Grows (chainOk s st) fin) :
    Sim E (chainOk s st) k ∧ (chainOk s st).chain = [] := by
  have plain : chainOk s st = need (st.chain.isEmpty && !st.tail) 45 st →
      Sim E (chainOk s st) k ∧ (chainOk s st).chain = [] := fun he ↦ by
    rw [he] at hg ⊢
    have h := need_true hA hg
    rw [need_eq h]
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨hS, h.1⟩
  cases s with
  | match_ x arms => exact absurd rfl (hs x arms)
  | ret vs =>
    cases vs with
    | nil =>
      have h := need_true hA hg
      have e : chainOk (.ret []) st = { st with tail := false } := need_eq h
      simp only [List.isEmpty_iff] at h
      rw [e]
      exact ⟨hS.keep (keeps_withTail st false) rfl, h⟩
    | cons => exact plain rfl
  | _ => exact plain rfl

/-! ## A call -/

/-- Cells whose words are read where the frame `fp'`'s from `o` are. -/
theorem words_of_reads {κ : ℕ} {L : MemoryImage κ} {fp fp' : K} {cs : List ℕ} {o : ℕ}
    (h : ∀ i (hi : i < cs.length), L.read (fp * addressOfIndex cs[i]) = L.read (fp' * addressOfIndex (o + i))) :
    cs.map (wd L fp) = frameWords L fp' o cs.length := by
  apply List.ext_getElem (by simp [frameWords])
  intro i h1 h2
  simp only [List.getElem_map, frameWords, List.getElem_range, wd]
  rw [h i (by simpa using h1)]

/-- **A callee frame as a call sets it up**: `fp[nfp]` holds the word `w` of the frame `pv`, the
arguments' cells read as `pv`'s from `2`, and, for a loop callee (`loop`), `w` after them. -/
structure CallFrame (E : Env) (nfp : ℕ) (args : List ℕ) (loop : Bool) (pv : K) : Prop where
  ptr : ∃ w, E.L.read (E.fp * addressOfIndex nfp) = some w ∧ IsInK w ∧ w.limb 0 = pv ∧
    (loop = true → E.L.read (pv * addressOfIndex (2 + args.length)) = some w)
  stored : ∀ i (hi : i < args.length),
    E.L.read (E.fp * addressOfIndex args[i]) = E.L.read (pv * addressOfIndex (2 + i))

/-- The frame a call's stores set up, `fp[nfp] = p`, its self store when a loop callee. -/
theorem callFrame_of {nfp : ℕ} {args : List ℕ} {loop : Bool} {p}
    (hp : E.L.read (E.fp * addressOfIndex nfp) = some p) (hpK : IsInK p)
    (hst : ∀ i (hi : i < args.length), ∃ pc, Guest.Holds E.L pc E.fp (.deref nfp (2 + i) args[i] .cell))
    (hself : loop = true → ∃ pc, Guest.Holds E.L pc E.fp (.deref nfp (2 + args.length) nfp .cell)) :
    CallFrame E nfp args loop (p.limb 0) := by
  refine ⟨⟨p, hp, hpK, rfl, fun hb ↦ ?_⟩, fun i hi ↦ ?_⟩
  · obtain ⟨pc, hh⟩ := hself hb
    obtain ⟨p', v, hp', -, hv, h4⟩ := deref_cell hh
    obtain rfl := Option.some.inj (hp'.symm.trans hp)
    obtain rfl := Option.some.inj (hv.symm.trans hp)
    exact h4
  · obtain ⟨pc, hh⟩ := hst i hi
    obtain ⟨p', v, hp', -, hv, h4⟩ := deref_cell hh
    obtain rfl := Option.some.inj (hp'.symm.trans hp)
    rw [hv, h4]

/-- A call's lowering up to its return registers: the test, the entry, the stores, the self
store of a loop callee. -/
theorem callHead_sim (hE : EnvOk E) {form : ℕ} {f : String} {nfp en oc : ℕ} {args : List ℕ}
    {st fin : Emit.St} {k : ℕ} (hS : Sim E st k) (hch : st.chain = []) (hA : Agrees E fin)
    (hg : Grows (bif Nat.beq (Nat.land form 1) 1 then put (.deref nfp (Nat.add 2 args.length) nfp .cell)
          (derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st))))
         else derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st)))) fin) :
    ∃ k5 e, k5 ≤ k ∧ entryOf E.X f = some e ∧ E.L.read (E.fp * addressOfIndex en) = some (ofK (addressOfIndex e)) ∧
      Sim E (bif Nat.beq (Nat.land form 1) 1 then put (.deref nfp (Nat.add 2 args.length) nfp .cell)
          (derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st))))
         else derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st)))) k5 ∧
      (bif Nat.beq (Nat.land form 1) 1 then put (.deref nfp (Nat.add 2 args.length) nfp .cell)
          (derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st))))
         else derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st)))).chain = [] ∧
      (∀ i (hi : i < args.length), ∃ pc, Guest.Holds E.L pc E.fp (.deref nfp (2 + i) args[i] .cell)) ∧
      (Nat.beq (Nat.land form 1) 1 = true →
        ∃ pc, Guest.Holds E.L pc E.fp (.deref nfp (2 + args.length) nfp .cell)) := by
  generalize hs1 : need (has oc) 51 st = s1 at hg ⊢
  generalize hs2 : put (.set en (.entry f)) s1 = s2 at hg ⊢
  generalize hs3 : freshW nfp s2 = s3 at hg ⊢
  generalize hs4 : derefsFrom nfp 2 args s3 = s4 at hg ⊢
  have g4 : Grows s4 fin := (grows_cond (c := Nat.beq (Nat.land form 1) 1)
    (grows_put (.deref nfp (Nat.add 2 args.length) nfp .cell) s4) (Grows.refl s4)).trans hg
  have g3 : Grows s3 fin := (grows_derefsFrom nfp 2 args s3).trans (hs4 ▸ g4)
  have g2 : Grows s2 fin := (keeps_freshW nfp s2).grows.trans (hs3 ▸ g3)
  have g1 : Grows s1 fin := (grows_put (.set en (.entry f)) s1).trans (hs2 ▸ g2)
  rw [need_eq (need_true hA (hs1 ▸ g1))] at hs1
  subst hs1
  obtain ⟨k2, rfl, ⟨w, hen, e, he, rfl⟩, hS2⟩ := sim_put hE rfl hA (hs2 ▸ g2) hS hch
  have hc2 : s2.chain = [] := by rw [← hs2, put_chain]; exact hch
  rw [hs2] at hS2
  have hc3 : s3.chain = [] := by rw [← hs3, (keeps_freshW nfp s2).2.2.2]; exact hc2
  have hS3 : Sim E s3 k2 := hs3 ▸ hS2.keep (keeps_freshW nfp s2) (keeps_sc_freshW nfp s2)
  obtain ⟨k4, hk4, hS4, hc4, hst⟩ := derefsFrom_sim hE nfp 2 args hS3 hc3 hA (hs4 ▸ g4)
  rw [hs4] at hS4 hc4
  cases hb : Nat.beq (Nat.land form 1) 1
  · rw [Bool.cond_false]
    exact ⟨k4, e, by omega, he, hen, hS4, hc4, hst, fun h ↦ absurd h (by simp)⟩
  · rw [hb, Bool.cond_true] at hg
    rw [Bool.cond_true]
    obtain ⟨k5, rfl, hh, hS5⟩ := sim_put hE rfl hA hg hS4 hc4
    exact ⟨k5, e, by omega, he, hen, hS5, by rw [put_chain]; exact hc4, hst, fun _ ↦ ⟨_, hh⟩⟩

/-- **A call's lowering, run** (`emitCall`, its return registers its own: `form` bit `2` clear):
the condition `fp[oc]` is a word of `K`; when it is not zero, the callee at its entry, entered at
the frame `pv` the call set up (`CallFrame`, which gives its precondition `P`), returns by its
contract with `Q pv`, the arguments' and returned cells' words those of the frame; the run is at
the state after. -/
theorem emitCall_sim (hE : EnvOk E) {form : ℕ} {f : String} {nfp en oc : ℕ} {args rets : List ℕ}
    {st fin : Emit.St} {k : ℕ} (hS : Sim E st k) (hch : st.chain = []) (hA : Agrees E fin)
    (hg : Grows (emitCall form f nfp en oc args rets st) fin) (hnt : Nat.beq (Nat.land form 2) 2 = false)
    {P Q : K → Prop} (hC : ∀ e, entryOf E.X f = some e → FunSpecLtReached guestProgram E.L E.Kb e P Q)
    (hP : ∀ pv, CallFrame E nfp args (Nat.beq (Nat.land form 1) 1) pv → P pv) :
    ∃ c k', E.L.read (E.fp * addressOfIndex oc) = some c ∧ IsInK c ∧
      (c ≠ 0 → ∃ pv, Q pv ∧ args.map (wd E.L E.fp) = frameWords E.L pv 2 args.length ∧
        rets.map (wd E.L E.fp) = frameWords E.L pv (2 + args.length) rets.length) ∧
      Sim E (emitCall form f nfp en oc args rets st) k' ∧ (emitCall form f nfp en oc args rets st).chain = [] := by
  have hcall : emitCall form f nfp en oc args rets st = derefsFrom nfp (2 + args.length) rets
      (put (.jump oc en nfp) (put (.deref nfp 0 0 .pc) (put (.deref nfp 1 0 .fp)
        (bif Nat.beq (Nat.land form 1) 1 then put (.deref nfp (Nat.add 2 args.length) nfp .cell)
          (derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st))))
         else derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st))))))) := by
    unfold emitCall; rw [hnt]; rfl
  rw [hcall]
  rw [hcall] at hg
  generalize hs5 : (bif Nat.beq (Nat.land form 1) 1 then put (.deref nfp (Nat.add 2 args.length) nfp .cell)
          (derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st))))
         else derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st)))) = s5 at hg
  generalize hs6 : put (.deref nfp 1 0 .fp) s5 = s6 at hg
  generalize hs7 : put (.deref nfp 0 0 .pc) s6 = s7 at hg
  generalize hs8 : put (.jump oc en nfp) s7 = s8 at hg ⊢
  have g8 : Grows s8 fin := (grows_derefsFrom nfp (2 + args.length) rets s8).trans hg
  have g7 : Grows s7 fin := (grows_put (.jump oc en nfp) s7).trans (hs8 ▸ g8)
  have g6 : Grows s6 fin := (grows_put (.deref nfp 0 0 .pc) s6).trans (hs7 ▸ g7)
  have g5 : Grows s5 fin := (grows_put (.deref nfp 1 0 .fp) s5).trans (hs6 ▸ g6)
  obtain ⟨k5, e, -, he, hen, hS5, hc5, hst, hself⟩ := callHead_sim hE hS hch hA (hs5 ▸ g5)
  rw [hs5] at hS5 hc5
  -- the return registers
  obtain ⟨k6, rfl, hfp, hS6⟩ := sim_put hE rfl hA (hs6 ▸ g6) hS5 hc5
  have hc6 : s6.chain = [] := by rw [← hs6, put_chain]; exact hc5
  rw [hs6] at hS6
  obtain ⟨k7, rfl, hpc, hS7⟩ := sim_put hE rfl hA (hs7 ▸ g7) hS6 hc6
  have hc7 : s7.chain = [] := by rw [← hs7, put_chain]; exact hc6
  rw [hs7] at hS7
  obtain ⟨p, hp, hpK, hret⟩ := call_extra hpc hfp
  -- the jump
  have hw := code_jump hS7 hA (hs8 ▸ g8)
  obtain ⟨k1, c, d, f', rfl, -, hc, hd, hf', hcK, hdK, hfK, hs⟩ := step_jump hE.fetch hw (hS7.safe hc7)
  obtain rfl := Option.some.inj (hd.symm.trans hen)
  obtain rfl := Option.some.inj (hf'.symm.trans hp)
  have hj : ∃ pc, ESem E pc (.jump oc en nfp) := ⟨0, c, _, _, hc, hd, hf', hcK, hdK, hfK⟩
  have hframe : CallFrame E nfp args (Nat.beq (Nat.land form 1) 1) (f'.limb 0) := callFrame_of hp hpK hst hself
  have hto : E.X.entry + s7.pc + 1 = E.X.entry + s6.pc + 2 := by rw [← hs7, put_pc]; omega
  have hc8 : s8.chain = [] := by rw [← hs8, put_chain]; exact hc7
  obtain ⟨k8, hk8, hS8, hQ⟩ : ∃ k8, k8 ≤ k1 ∧ Sim E s8 k8 ∧ (c ≠ 0 → Q (f'.limb 0)) := by
    by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte] at hs
      exact ⟨k1, le_rfl, hs8 ▸ hS7.put_at hc7 hj (by have := hS7.le; omega) hs, fun h ↦ absurd hc0 h⟩
    · simp only [hc0, ↓reduceIte, limb_ofK0] at hs
      obtain ⟨k2', hk2', r, hr, hQ, hs2⟩ := hC e he (f'.limb 0) k1 (by have := hS7.le; omega) (hP _ hframe) hs
      rw [hret] at hr
      obtain rfl := Option.some.inj hr
      rw [← hto] at hs2
      exact ⟨k2', hk2'.le, hs8 ▸ hS7.put_at hc7 hj (by have := hS7.le; omega) hs2, fun _ ↦ hQ⟩
  -- the returned words
  obtain ⟨k9, -, hS9, hc9, hld⟩ := derefsFrom_sim hE nfp (2 + args.length) rets hS8 hc8 hA hg
  refine ⟨c, k9, hc, hcK, fun hc0 ↦ ⟨f'.limb 0, hQ hc0, ?_, ?_⟩, hS9, hc9⟩
  · exact words_of_reads fun i hi ↦ hframe.stored i hi
  · refine words_eq fun i hi ↦ ?_
    obtain ⟨pc, hh⟩ := hld i hi
    obtain ⟨p', v, hp', -, hv, h4⟩ := deref_cell hh
    obtain rfl := Option.some.inj (hp'.symm.trans hp)
    exact ⟨v, hv, h4⟩

/-! ## Plumbing, pops and the call's claim -/

/-- **The run through plumbing** (the plumbing's step lemma, a hypothesis here). -/
def PlumbsSim (E : Env) : Prop :=
  ∀ (ps : List Plumb) (st fin : Emit.St) (k : ℕ), Sim E st k → st.chain = [] → Agrees E fin →
    Grows (plumbs E.X ps st) fin → ∃ k', k' ≤ k ∧ Sim E (plumbs E.X ps st) k' ∧ (plumbs E.X ps st).chain = []

/-- A state that emitted a `fail` agrees with no code. -/
theorem push_fail_absurd {st : Emit.St} {w : ℕ} (hA : Agrees E (push (.fail w) st)) : False :=
  hA.no_fail w (by simp [push])

/-- **What a call of `f` with `na` arguments and `nr` returns may assume of its callee**: a
contract from `P` to `Q` at `f`'s entry, `Q` at a frame giving the call relation on the frame's
words, and `P` at any frame a call sets up (`CallFrame`), the facts `Kn` known and the call's scope
holding. -/
def CalleeOk (E : Env) (Kn : Prop) (f : String) (na nr : ℕ) : Prop :=
  ∃ P Q : K → Prop, (∀ e, entryOf E.X f = some e → FunSpecLtReached guestProgram E.L E.Kb e P Q) ∧
    (∀ pv, Q pv → E.CR f (frameWords E.L pv 2 na) (frameWords E.L pv (2 + na) nr)) ∧
    ∀ (sc : Scope) (nfp : ℕ) (args : List ℕ) (loop : Bool) (pv : K), Kn → ScopeHolds E sc →
      args.length = na → CallFrame E nfp args loop pv → P pv

theorem land_one_two (x : ℕ) : Nat.beq (Nat.land (Nat.land x 1) 2) 2 = false := by
  show Nat.beq ((x &&& 1) &&& 2) 2 = false
  rw [Nat.and_assoc, show (1 &&& 2 : ℕ) = 0 from rfl, Nat.and_zero]
  rfl

/-- The words of the cells of values `vs`: their values. -/
theorem map_σ (vs : List Core.V) : vs.map E.σ = (cellsOf E.loc vs).map (wd E.L E.fp) := by
  simp only [cellsOf, List.map_map]
  rfl

/-- **A call's claim**: its callee's contract given (`CalleeOk`), the plumbing's run. -/
theorem stmtSim_call (hE : EnvOk E) (hpl : PlumbsSim E) {Kn : Prop} {f : String} {args rets : List Core.V}
    (hcal : CalleeOk E Kn f args.length rets.length) : StmtSim E Kn (.call f args rets) := by
  intro st k hKn hS hA N hN
  obtain ⟨P, Q, hspec, hrel, hpre⟩ := hcal
  obtain ⟨hSc, hch⟩ := chainOk_sim (fun _ _ h ↦ Core.Stmt.noConfusion h) hS hA (grows_emitS _ _ _ _ _ _)
  simp only [Env.S] at hA hN
  generalize chainOk (.call f args rets) st = st' at hSc hch hA hN
  revert hA hN
  simp only [emitS]
  generalize hp : Emit.pop st' = p
  obtain ⟨s, st0⟩ := p
  dsimp only
  have hS0 : Sim E st0 k := by have := sim_pop hSc; rw [hp] at this; exact this
  have hc0 : st0.chain = [] := by have := (keeps_pop st').2.2.2; rw [hp] at this; exact this.trans hch
  have hpl0 := hpl s.pre st0
  generalize plumbs E.X s.pre st0 = st1 at hpl0
  cases hc : s.cells with
  | nil => intro hA; exact (push_fail_absurd hA).elim
  | cons nfp cs =>
    cases cs with
    | nil => intro hA; exact (push_fail_absurd hA).elim
    | cons en cs' =>
    cases cs' with
    | nil => intro hA; exact (push_fail_absurd hA).elim
    | cons one cs'' =>
      dsimp only
      intro hA hN
      obtain ⟨k1, -, hS1, hc1⟩ := hpl0 _ k hS0 hc0 hA ((grows_need _ 52 st1).trans (grows_emitCall _ _ _ _ _ _ _ _))
      have hone := need_true hA (grows_emitCall _ _ _ _ _ _ _ _)
      rw [need_eq hone] at hA hN
      obtain ⟨c, k', hc, -, hcall, hSf, -⟩ := emitCall_sim hE hS1 hc1 hA (Grows.refl _) (land_one_two s.form) hspec
        fun pv hf ↦ hpre st1.sc nfp _ _ pv hKn hS1.scope (cellsOf_length _ _) hf
      have hc0 : c ≠ 0 := by
        have h1 := hS1.scope.one hone
        unfold CellIs at h1
        rw [Option.some.inj (hc.symm.trans h1)]
        exact gp_ne_zero 0 E.fp
      obtain ⟨pv, hQ, ha, hr⟩ := hcall hc0
      refine ⟨?_, hN k' hSf⟩
      rw [map_σ, map_σ, ha, hr, cellsOf_length, cellsOf_length]
      exact hrel pv hQ

/-! ## A return -/

theorem frameWords_succ {κ : ℕ} (L : MemoryImage κ) (fp : K) (o n : ℕ) :
    frameWords L fp o (n + 1) = wd L fp o :: frameWords L fp (o + 1) n := by
  apply List.ext_getElem (by simp [frameWords])
  intro i h1 h2
  cases i with
  | zero => simp only [frameWords, List.getElem_map, List.getElem_range, List.getElem_cons_zero, Nat.add_zero]
  | succ i =>
    simp only [frameWords, List.getElem_map, List.getElem_range, List.getElem_cons_succ]
    rw [show o + (i + 1) = o + 1 + i by omega]

/-- One copy of a returned cell into the return area. -/
theorem retCopy_sim (hE : EnvOk E) {one c o : ℕ} {st fin : Emit.St} {k : ℕ} (hS : Sim E st k) (hch : st.chain = [])
    (hA : Agrees E fin)
    (hg : Grows (bif Nat.beq c o then st else put (.mul c one o) (need (holds st.sc one 1) 83 st)) fin) :
    ∃ k1, k1 ≤ k ∧ Sim E (bif Nat.beq c o then st else put (.mul c one o) (need (holds st.sc one 1) 83 st)) k1 ∧
      (bif Nat.beq c o then st else put (.mul c one o) (need (holds st.sc one 1) 83 st)).chain = [] ∧
      wd E.L E.fp c = wd E.L E.fp o := by
  cases hb : Nat.beq c o
  · rw [hb, Bool.cond_false] at hg
    rw [Bool.cond_false]
    have h1 := need_true hA ((grows_put _ _).trans hg)
    rw [need_eq h1] at hg ⊢
    obtain ⟨k1, rfl, hh, hS1⟩ := sim_put hE rfl hA hg hS hch
    have hone := wd_one (hS.scope.one h1)
    refine ⟨k1, by omega, hS1, by rw [put_chain]; exact hch, ?_⟩
    have hh' : wd E.L E.fp o = wd E.L E.fp c * wd E.L E.fp one := hh
    rw [hh', hone, mul_one]
  · rw [Bool.cond_true]
    exact ⟨k, le_rfl, hS, hch, by rw [Nat.eq_of_beq_eq_true hb]⟩

theorem retCopies_cons (one o c : ℕ) (cs : List ℕ) (st : Emit.St) : retCopies one o (c :: cs) st =
    retCopies one (o + 1) cs (bif Nat.beq c o then st else put (.mul c one o) (need (holds st.sc one 1) 83 st)) := by
  rw [retCopies]

/-- **A return's copies**: the returned cells' words are then the frame's from `o`. -/
theorem retCopies_sim (hE : EnvOk E) (one : ℕ) : ∀ (o : ℕ) (cs : List ℕ) {st fin : Emit.St} {k : ℕ},
    Sim E st k → st.chain = [] → Agrees E fin → Grows (retCopies one o cs st) fin →
    ∃ k', k' ≤ k ∧ Sim E (retCopies one o cs st) k' ∧ (retCopies one o cs st).chain = [] ∧
      cs.map (wd E.L E.fp) = frameWords E.L E.fp o cs.length
  | o, [], st, fin, k, hS, hch, _, _ => ⟨k, le_rfl, hS, hch, by simp [frameWords]⟩
  | o, c :: cs, st, fin, k, hS, hch, hA, hg => by
    rw [retCopies_cons] at hg ⊢
    obtain ⟨k1, hk1, hS1, hc1, hw⟩ := retCopy_sim hE hS hch hA ((grows_retCopies one (o + 1) cs _).trans hg)
    obtain ⟨k2, hk2, hS2, hc2, hws⟩ := retCopies_sim hE one (o + 1) cs hS1 hc1 hA hg
    refine ⟨k2, by omega, hS2, hc2, ?_⟩
    rw [List.map_cons, List.length_cons, frameWords_succ, hw, hws]

/-- **A return's claim**, outside `main`: the returned words are the frame's from `2 + np`, and the
run, taking the `JUMP` to the frame's return registers with fewer steps than `Kb`, gives `kret` of
them (`Local.RetW`: the words the return area's, back to the caller, the bounds after). -/
theorem stmtSim_ret (hE : EnvOk E) (hpl : PlumbsSim E) (hmain : E.X.main = false) {Kn : Prop} {vs : List Core.V}
    (hkret : ∀ k' < E.Kb, ∀ r, retRegs E.L E.fp = some r → SafeReached guestProgram E.L k' r →
      E.kret (frameWords E.L E.fp (2 + E.np) vs.length)) : StmtSim E Kn (.ret vs) := by
  intro st k hKn hS hA N _
  obtain ⟨hSc, hch⟩ := chainOk_sim (fun _ _ h ↦ Core.Stmt.noConfusion h) hS hA (grows_emitS _ _ _ _ _ _)
  simp only [Env.S] at hA
  generalize chainOk (.ret vs) st = st' at hSc hch hA
  revert hA
  simp only [emitS, hmain]
  generalize hp : Emit.pop st' = p
  obtain ⟨s, st0⟩ := p
  dsimp only
  intro hA
  have hS0 : Sim E st0 k := by have := sim_pop hSc; rw [hp] at this; exact this
  have hc0 : st0.chain = [] := by have := (keeps_pop st').2.2.2; rw [hp] at this; exact this.trans hch
  generalize hs1 : plumbs E.X s.pre st0 = s1 at hA
  generalize hs2 : retCopies (cell0 s) (Nat.add 2 E.np) (cellsOf E.loc vs) s1 = s2 at hA
  generalize hs3 : plumbs E.X s.mid s2 = s3 at hA
  have g3 : Grows s3 (put (.jump (cell0 s) 0 1) (need (holds s3.sc (cell0 s) 1) 82 s3)) :=
    ((Grows.refl s3).need (holds s3.sc (cell0 s) 1) 82).put (.jump (cell0 s) 0 1)
  have g2 : Grows s2 _ := (show Grows s2 s3 by rw [← hs3]; exact grows_plumbs _ _ _).trans g3
  have g1 : Grows s1 _ := (show Grows s1 s2 by rw [← hs2]; exact grows_retCopies _ _ _ _).trans g2
  obtain ⟨k1, -, hS1, hc1⟩ := hpl s.pre st0 _ k hS0 hc0 hA (by rw [hs1]; exact g1)
  rw [hs1] at hS1 hc1
  obtain ⟨k2, -, hS2, hc2, hws⟩ :=
    retCopies_sim hE (cell0 s) (Nat.add 2 E.np) (cellsOf E.loc vs) hS1 hc1 hA (by rw [hs2]; exact g2)
  rw [hs2] at hS2 hc2
  obtain ⟨k3, -, hS3, hc3⟩ := hpl s.mid s2 _ k2 hS2 hc2 hA (by rw [hs3]; exact g3)
  rw [hs3] at hS3 hc3
  have h1 := need_true hA (grows_put _ _)
  rw [need_eq h1] at hA
  have hw := code_jump hS3 hA (Grows.refl _)
  have hone := hS3.scope.one h1
  unfold CellIs at hone
  obtain ⟨k4, d, f', rfl, -, hd, hf', -, -, hs⟩ :=
    step_taken hE.fetch hw hone (gp_ne_zero 0 E.fp) (hS3.safe hc3)
  have hr : retRegs E.L E.fp = some ⟨d.limb 0, f'.limb 0⟩ :=
    retRegs_eq_some_iff.mpr ⟨d, f', by simpa using hd, by simpa using hf', rfl⟩
  have := hkret k4 (by have := hS3.le; omega) _ hr hs
  show E.kret (vs.map E.σ)
  rw [map_σ, hws, cellsOf_length]
  exact this

end

end LeanVM.Guest.EmitFacts
