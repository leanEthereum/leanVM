/-
  LeanVM.Guest.Emit.CallSim

  The soundness steps of the emitter's calls, loop tails and returns: the run through `emitCall`,
  `emitTail` and `retCopies`, and the claims of `call`, `callIf` and `ret`.
-/

module

import LeanVM.Guest.Emit.AtomSim
import LeanVM.Guest.Local.Base
import LeanVM.Guest.Emit.SelOk
public import LeanVM.Guest.Emit.RunSim
import LeanVM.Parameters.Field
import Mathlib.Algebra.GroupWithZero.Idempotent
import Mathlib.Algebra.CharP.Two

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

The callee's contract is `CalleeOk`: its precondition from the frame a call sets up, given the
call's test of the callee's tagged tuples (`semCallOk`, discharged in `Emit/SoundGlue.lean`). A return's claim reads
its continuation through a hook (`RetFacts`), which the final assembly discharges for `Local.RetW`.
-/

namespace LeanVM.Guest.EmitFacts

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
  LeanVM.Guest.Local LeanVM.Guest.Emit

public section

variable {E : Env}

/-! ## The run through emitted instructions -/

/-- The run at the offset after a state's next instruction, which held, is at the state after it. -/
theorem Sim.put_at {st : Emit.St} {k k' : ℕ} {i : EInstr} (h : Sim E st k) (hc : st.chain = [])
    (hi : ∃ pc, ESem E pc i) (hk : k' ≤ E.Kb)
    (hs : SafeReached guestProgram E.L E.free k' ⟨addressOfIndex (E.X.entry + st.pc + 1), E.fp⟩) : Sim E (put i st) k' :=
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
theorem deref_cell {κ : ℕ} {L : MemoryImage κ} {fp : K} {pc q o c : ℕ} (h : Guest.Holds L (fun _ ↦ 0) pc fp (.deref q o c .cell)) :
    ∃ p v, L.read (fp * addressOfIndex q) = some p ∧ IsInK p ∧ L.read (fp * addressOfIndex c) = some v ∧
      L.read (p.limb 0 * addressOfIndex o) = some v := by
  obtain ⟨p, v3, hp, hpK, h3, h4⟩ := h
  exact ⟨p, v3, hp, hpK, h3, h4⟩

/-- **Stores or loads through a frame pointer**, `DEREF fp[nfp]·g^(o + i) ↔ fp[cs[i]]`. -/
theorem derefsFrom_sim (hE : EnvOk E) (nfp : ℕ) : ∀ (o : ℕ) (cs : List ℕ) {st fin : Emit.St} {k : ℕ},
    Sim E st k → st.chain = [] → Agrees E fin → Grows (derefsFrom nfp o cs st) fin →
    ∃ k', k' ≤ k ∧ Sim E (derefsFrom nfp o cs st) k' ∧ (derefsFrom nfp o cs st).chain = [] ∧
      ∀ i (hi : i < cs.length), ∃ pc, Guest.Holds E.L E.free pc E.fp (.deref nfp (o + i) cs[i] .cell)
  | o, [], st, fin, k, hS, hc, _, _ => ⟨k, le_rfl, hS, hc, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | o, c :: cs, st, fin, k, hS, hc, hA, hg => by
    have g1 : Grows (put (.deref nfp o c .cell) st) fin := (grows_derefsFrom nfp (o + 1) cs _).trans hg
    obtain ⟨k1, rfl, hh, hS1⟩ := sim_put hE rfl hA g1 hS hc
    obtain ⟨k2, hk2, hS2, hc2, hall⟩ := derefsFrom_sim hE nfp (o + 1) cs hS1 (by rw [put_chain]; exact hc) hA hg
    refine ⟨k2, by omega, hS2, hc2, fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      have hh' : Guest.Holds E.L E.free _ E.fp (.deref nfp o c .cell) := hh
      exact ⟨_, by simpa using hh'⟩
    | succ i =>
      obtain ⟨pc, h⟩ := hall i (by simpa using hi)
      exact ⟨pc, by rw [show o + (i + 1) = o + 1 + i by omega]; simpa using h⟩

theorem keeps_tail (st : Emit.St) (b : Bool) : Keeps st { st with tail := b } := ⟨rfl, rfl, rfl, rfl⟩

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
      exact ⟨hS.keeps (keeps_tail st false) rfl, h⟩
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
    (hst : ∀ i (hi : i < args.length), ∃ pc, Guest.Holds E.L E.free pc E.fp (.deref nfp (2 + i) args[i] .cell))
    (hself : loop = true → ∃ pc, Guest.Holds E.L E.free pc E.fp (.deref nfp (2 + args.length) nfp .cell)) :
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
theorem callHead_sim (hE : EnvOk E) {form : ℕ} {f : FnId} {nfp en oc : ℕ} {args : List ℕ}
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
      (∀ i (hi : i < args.length), ∃ pc, Guest.Holds E.L E.free pc E.fp (.deref nfp (2 + i) args[i] .cell)) ∧
      (Nat.beq (Nat.land form 1) 1 = true →
        ∃ pc, Guest.Holds E.L E.free pc E.fp (.deref nfp (2 + args.length) nfp .cell)) := by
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
  have hS3 : Sim E s3 k2 := hs3 ▸ hS2.keeps (keeps_freshW nfp s2) (keeps_sc_freshW nfp s2)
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
theorem emitCall_sim (hE : EnvOk E) {form : ℕ} {f : FnId} {nfp en oc : ℕ} {args rets : List ℕ}
    {st fin : Emit.St} {k : ℕ} (hS : Sim E st k) (hch : st.chain = []) (hA : Agrees E fin)
    (hg : Grows (emitCall form f nfp en oc args rets st) fin) (hnt : Nat.beq (Nat.land form 2) 2 = false)
    {P Q : K → Prop} (hC : ∀ e, entryOf E.X f = some e → FunSpecLtReached guestProgram E.L E.free E.Kb e P Q)
    (hP : ∀ pv, CallFrame E nfp args (Nat.beq (Nat.land form 1) 1) pv → wd E.L E.fp oc ≠ 0 → P pv) :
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
  obtain ⟨p, hp, hpK, hret⟩ := call_extra (free := E.free) hpc hfp
  -- the jump
  have hw := code_jump hS7 hA (hs8 ▸ g8)
  obtain ⟨k1, c, d, f', rfl, -, hc, hd, hf', hcK, hdK, hfK, hs⟩ := step_jump (free := E.free) hE.fetch hw (hS7.safe hc7)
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
      obtain ⟨k2', hk2', r, hr, hQ, hs2⟩ := hC e he (f'.limb 0) k1 (by have := hS7.le; omega)
        (hP _ hframe (by rw [wd_of hc]; exact hc0)) hs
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

/-- **A statement's plumbing**, its frame addresses written after it (test 54). -/
theorem sim_plumbsS (hE : EnvOk E) (ps : List Plumb) {st fin : Emit.St} {k : ℕ} (hs : Sim E st k)
    (hc : st.chain = []) (hA : Agrees E fin) (hg : Grows (plumbsS E.X ps st) fin) :
    ∃ k' ≤ k, Sim E (plumbsS E.X ps st) k' ∧ (plumbsS E.X ps st).chain = [] := by
  have hg' : Grows (plumbs E.X ps st) fin := (grows_need _ _ _).trans hg
  obtain ⟨k', hk', hs', hc'⟩ := sim_plumbs hE ps hs hc hA hg'
  have h := need_true hA hg
  show ∃ k' ≤ k, Sim E (need _ 54 (plumbs E.X ps st)) k' ∧ (need _ 54 (plumbs E.X ps st)).chain = []
  rw [need_eq h]
  exact ⟨k', hk', hs', hc'⟩

/-- A state that emitted a `fail` agrees with no code. -/
theorem push_fail_absurd {st : Emit.St} {w : ℕ} (hA : Agrees E (push (.fail w) st)) : False :=
  hA.no_fail w (by simp [push])

/-- **What a call of `f` with `na` arguments and `nr` returns may assume of its callee**: a
contract from `P` to `Q` at `f`'s entry, `Q` at a frame giving the call relation on the frame's
words and the callee's bounds after (`postOf`), and `P` at any frame a call sets up (`CallFrame`), the facts
`Kn` known, the call's scope
holding, the call emitted before the code's end, its test of the callee's tagged tuples passing
(`semCallOk` at its offset `pc`, its condition `oc` not zero, a dispatch's selector at its arm),
the frame holding its own pointer if `f` is a loop callee (`loopOk`, `noLoops`). -/
@[expose] def CalleeOk (E : Env) (Kn : Prop) (f : FnId) (na nr : ℕ) : Prop :=
  ∃ P Q : K → Prop, (∀ e, entryOf E.X f = some e → FunSpecLtReached guestProgram E.L E.free E.Kb e P Q) ∧
    (∀ pv, Q pv → E.CR f (frameWords E.L pv 2 na) (frameWords E.L pv (2 + na) nr) ∧ BndHolds E.L pv (postOf E.X f)) ∧
    ∀ (sc : Scope) (pc : ℕ) (oc : Option ℕ) (sel : Option (ℕ × ℕ)) (nfp : ℕ) (args : List ℕ) (loop : Bool)
      (pv : K), Kn → ScopeHolds E sc → pc < E.code.length → semCallOk E.X sc pc oc sel f args = true →
      (∀ c ∈ oc, wd E.L E.fp c ≠ 0) → (∀ p ∈ sel, CellIs E.L E.fp p.1 (.gp p.2)) →
      args.length = na → (E.X.loops.contains f = true → loop = true) → CallFrame E nfp args loop pv → P pv

theorem Grows.pc_le {a b : Emit.St} (h : Grows a b) : a.pc ≤ b.pc := by
  obtain ⟨n, -, hp, -⟩ := h; omega

/-- A state before an instruction the code agrees with is before the code's end. -/
theorem pc_lt_code {st D fin : Emit.St} {i : EInstr} (hA : Agrees E fin) (h1 : Grows st D) (h2 : Grows (put i D) fin)
    (hst : st.pc = st.out.length) : st.pc < E.code.length := by
  have hD : D.pc = D.out.length := by
    obtain ⟨new, h1o, h1p, -⟩ := h1
    rw [h1p, h1o, hst, List.length_append]; omega
  obtain ⟨ins, hw, -⟩ := agrees_put hA h2 hD
  exact lt_of_le_of_lt h1.pc_le (List.getElem?_eq_some_iff.mp hw).1

/-- A call's head, its entry's `SET`, before the rest of its lowering. -/
theorem grows_callHead (form : ℕ) (f : FnId) (nfp en oc : ℕ) (args rets : List ℕ) (st : Emit.St) :
    Grows (put (.set en (.entry f)) (need (has oc) 51 st)) (emitCall form f nfp en oc args rets st) := by
  have hZ := (keeps_freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st))).grows.trans
    (grows_derefsFrom nfp 2 args _)
  have hY := grows_cond (c := Nat.beq (Nat.land form 1) 1) (hZ.put (.deref nfp (Nat.add 2 args.length) nfp .cell)) hZ
  have hX := grows_cond (c := Nat.beq (Nat.land form 2) 2)
    ((hY.put (.deref nfp 1 1 .cell)).put (.deref nfp 0 0 .cell)) ((hY.put (.deref nfp 1 0 .fp)).put (.deref nfp 0 0 .pc))
  exact (hX.put (.jump oc en nfp)).trans (grows_derefsFrom nfp (Nat.add 2 args.length) rets _)

/-- A call emitted from `st`, the code agreeing past it: `st` is before the code's end. -/
theorem pc_lt_emitCall {form : ℕ} {f : FnId} {nfp en oc : ℕ} {args rets : List ℕ} {st fin : Emit.St}
    (hA : Agrees E fin) (hg : Grows (emitCall form f nfp en oc args rets st) fin) (hst : st.pc = st.out.length) :
    st.pc < E.code.length :=
  pc_lt_code hA ((Grows.refl st).need (has oc) 51) ((grows_callHead form f nfp en oc args rets st).trans hg) hst

/-- A loop tail emitted from `st`, the code agreeing past it: `st` is before the code's end. -/
theorem pc_lt_emitTail {X : Emit.Ctx} {fs : ℕ} {f : FnId} {mid : List Plumb} {scale nfp en fpc oc : ℕ}
    {args : List ℕ} {st fin : Emit.St} (hA : Agrees E fin) (hg : Grows (emitTail X fs f mid scale nfp en fpc oc args st) fin)
    (hst : st.pc = st.out.length) : st.pc < E.code.length := by
  have hZ := ((((Grows.refl (put (.set scale (.gp fs)) (need (fpOk X st.sc fpc && has oc) 60 st))).put
    (.mul fpc scale nfp)).trans (grows_plumbs X mid _)).put (.set en (.entry f))).trans
    (grows_storesNext nfp fs 2 args _)
  have hY := grows_cond (c := Nat.beq nfp (Nat.add fs (Nat.add 2 args.length))) hZ
    (hZ.put (.deref nfp (Nat.add 2 args.length) nfp .cell))
  exact pc_lt_code hA ((Grows.refl st).need (fpOk X st.sc fpc && has oc) 60)
    ((((hY.put (.deref nfp 1 1 .cell)).put (.deref nfp 0 0 .cell)).put (.jump oc en nfp)).trans hg) hst

/-- A dispatch emitted from `st`, the code agreeing past it: `st` is before the code's end. -/
theorem pc_lt_emitDispatch {xc : ℕ} {fs : List FnId} {first nfp jn en one tJ : ℕ} {args rets : List ℕ}
    {st fin : Emit.St} (hA : Agrees E fin) (hg : Grows (emitDispatch xc fs first nfp jn en one tJ args rets st) fin)
    (hst : st.pc = st.out.length) : st.pc < E.code.length := by
  have hZ := (((Grows.refl st).need (holds st.sc one 1) 70).trans (keeps_freshW nfp _).grows).trans
    (grows_derefsFrom nfp 2 args _)
  have hY := ((((((Grows.refl (put (.deref nfp 1 0 .fp)
      (derefsFrom nfp 2 args (freshW nfp (need (holds st.sc one 1) 70 st))))).put (.set jn (.pc tJ))).put
      (.deref nfp 0 jn .cell)).put
    (.slot xc first en)).put (.jump one en nfp)))
  have hW := hY.need (Nat.beq (put (.jump one en nfp) (put (.slot xc first en)
    (put (.deref nfp 0 jn .cell) (put (.set jn (.pc tJ)) (put (.deref nfp 1 0 .fp)
      (derefsFrom nfp 2 args (freshW nfp (need (holds st.sc one 1) 70 st)))))))).pc tJ) 71
  exact pc_lt_code hA hZ (((hW.trans (grows_tbl _ _ (entriesObl_ext first fs _))).trans
    (grows_derefsFrom nfp (Nat.add 2 args.length) rets _)).trans hg) hst

/-- `semDispOk` at arm `k + j`: `semCallOk` of the callee there. -/
theorem semDispOk_get {X : Emit.Ctx} {sc : Scope} {pc xc : ℕ} {args : List ℕ} :
    ∀ {k : ℕ} {fs : List FnId}, semDispOk X sc pc xc args k fs = true → ∀ j (hj : j < fs.length),
      semCallOk X sc pc none (some (xc, k + j)) fs[j] args = true
  | _, [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k, f :: fs, h, j, hj => by
    simp only [semDispOk, Bool.and_eq_true] at h
    cases j with
    | zero => exact h.1
    | succ j =>
      have := semDispOk_get h.2 j (by simpa using hj)
      rwa [show Nat.succ k + j = k + (j + 1) by omega] at this

/-- A loop callee's call stores its own pointer. -/
theorem loopOk_loop {X : Emit.Ctx} {f : FnId} {form : ℕ} (h : loopOk X f form = true) (hc : X.loops.contains f = true) :
    Nat.beq (Nat.land form 1) 1 = true := by
  unfold loopOk at h
  rw [hc, Bool.not_true, Bool.false_or] at h
  exact h

theorem land_one_one (x : ℕ) : Nat.land (Nat.land x 1) 1 = Nat.land x 1 := by
  show (x &&& 1) &&& 1 = x &&& 1
  rw [Nat.and_assoc, show (1 &&& 1 : ℕ) = 1 from rfl]

theorem land_one_two (x : ℕ) : Nat.beq (Nat.land (Nat.land x 1) 2) 2 = false := by
  show Nat.beq ((x &&& 1) &&& 2) 2 = false
  rw [Nat.and_assoc, show (1 &&& 2 : ℕ) = 0 from rfl, Nat.and_zero]
  rfl

/-- The words of the cells of values `vs`: their values. -/
theorem map_σ (vs : List Core.V) : vs.map E.σ = (cellsOf E.loc vs).map (wd E.L E.fp) := by
  simp only [cellsOf, List.map_map]
  rfl

/-- **A callee's bounds after, filed** (`filePost`): the returned cells `cs` hold the words of the
callee's frame `pv` from `r`, where its bounds `ps` hold. -/
theorem sim_filePost {pv : K} {r : ℕ} {cs : List ℕ}
    (hw : cs.map (wd E.L E.fp) = frameWords E.L pv r cs.length) :
    ∀ (ps : List (ℕ × ℕ)), BndHolds E.L pv ps → ∀ {st : Emit.St} {k : ℕ}, Sim E st k → Sim E (filePost r cs ps st) k
  | [], _, _, _, h => h
  | p :: ps, hb, st, k, h => by
    rw [filePost_cons]
    refine sim_filePost hw ps (fun q hq ↦ hb q (List.mem_cons_of_mem _ hq)) ?_
    cases hc : Nat.ble r p.1 && Nat.blt (p.1 - r) cs.length
    · exact h
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
      obtain ⟨e, he, hrd⟩ := hb p List.mem_cons_self
      show Sim E (Emit.fileBnd _ _ st) k
      refine h.withSc (h.scope.fileBnd ⟨e, he, cellIs_of_wd ?_⟩)
      have hi : (cs.map (wd E.L E.fp))[p.1 - r]? = (frameWords E.L pv r cs.length)[p.1 - r]? := by rw [hw]
      rw [List.getElem?_map, List.getElem?_eq_getElem hc.2, Option.map_some] at hi
      simp only [frameWords, List.getElem?_map, List.getElem?_range hc.2, Option.map_some, Option.some.injEq] at hi
      rw [nth_eq hc.2, hi, show r + (p.1 - r) = p.1 by omega, wd_of hrd]

/-- **A call's claim**: its callee's contract given (`CalleeOk`), the plumbing's run. -/
theorem stmtSim_call (hE : EnvOk E) {Kn : Prop} {f : FnId} {args rets : List Core.V}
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
  have hpl0 : ∀ (fin : Emit.St) (k : ℕ), Sim E st0 k → st0.chain = [] → Agrees E fin →
      Grows (plumbsS E.X s.pre st0) fin → ∃ k' ≤ k, Sim E (plumbsS E.X s.pre st0) k' ∧ (plumbsS E.X s.pre st0).chain = [] :=
    fun _ _ h hc ha hg ↦ sim_plumbsS hE s.pre h hc ha hg
  generalize plumbsS E.X s.pre st0 = st1 at hpl0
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
      have gP := keeps_filePost (Nat.add 2 args.length) (cellsOf E.loc rets) (postOf E.X f)
      obtain ⟨k1, -, hS1, hc1⟩ := hpl0 _ k hS0 hc0 hA
        (((grows_need _ 52 st1).trans (grows_emitCall _ _ _ _ _ _ _ _)).trans (gP _).grows)
      have hone := need_true hA ((grows_emitCall _ _ _ _ _ _ _ _).trans (gP _).grows)
      rw [need_eq hone] at hA hN
      have hpc := pc_lt_emitCall hA (gP _).grows hS1.pc
      simp only [Bool.and_eq_true] at hone
      obtain ⟨c, k', hc, -, hcall, hSf, -⟩ := emitCall_sim hE hS1 hc1 hA (gP _).grows (land_one_two s.form) hspec
        fun pv hf _ ↦ hpre st1.sc st1.pc (some one) none nfp _ _ pv hKn hS1.scope hpc hone.2
          (fun c hc ↦ by
            simp only [Option.mem_def, Option.some.injEq] at hc
            subst hc
            rw [wd_one (hS1.scope.one hone.1.1)]
            exact one_ne_zero)
          (fun p hp ↦ by cases hp) (cellsOf_length _ _)
          (fun hl ↦ by rw [land_one_one]; exact loopOk_loop hone.1.2 hl) hf
      have hc0 : c ≠ 0 := by
        have h1 := hS1.scope.one hone.1.1
        unfold CellIs at h1
        rw [Option.some.inj (hc.symm.trans h1)]
        exact gp_ne_zero 0 E.fp
      obtain ⟨pv, hQ, ha, hr⟩ := hcall hc0
      have hr' : (cellsOf E.loc rets).map (wd E.L E.fp) =
          frameWords E.L pv (Nat.add 2 args.length) (cellsOf E.loc rets).length := by
        rw [hr, cellsOf_length E.loc args]; rfl
      refine ⟨?_, hN k' (sim_filePost hr' _ (hrel pv hQ).2 hSf)⟩
      rw [map_σ, map_σ, ha, hr, cellsOf_length, cellsOf_length]
      exact (hrel pv hQ).1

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
    rw [wd_mul (pc := E.X.entry + st.pc) hh, hone, mul_one]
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

/-- **What a return gives its continuation**, outside `main`: the run at the state `st` of its
`JUMP`, the returned words the frame's from `2 + np`, and the run back at the frame's return
registers with fewer steps. -/
structure RetFacts (E : Env) (st : Emit.St) (k : ℕ) (vs : List Core.V) : Prop where
  sim : Sim E st k
  words : vs.map E.σ = frameWords E.L E.fp (2 + E.np) vs.length
  back : ∃ k' < k, ∃ r, retRegs E.L E.fp = some r ∧ SafeReached guestProgram E.L E.free k' r
  /-- The function's bounds after hold (`postOk`). -/
  post : ∀ p ∈ E.X.post, ∃ e < p.2, CellIs E.L E.fp p.1 (.gp e)

/-- **The bounds after, at a return** (`postOk`): each on a return cell `o = 2 + np + i`, the
returned cell `cs[i]` bounded, its word the frame's at `o`. -/
theorem postOk_sound {sc : Scope} (h : ScopeHolds E sc) {np : ℕ} {cs : List ℕ}
    (hp : postOk E.X sc np cs = true) (hw : cs.map (wd E.L E.fp) = frameWords E.L E.fp (Nat.add 2 np) cs.length) :
    ∀ p ∈ E.X.post, ∃ e < p.2, CellIs E.L E.fp p.1 (.gp e) := by
  intro p hp'
  have h1 := List.all_eq_true.mp hp p hp'
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h1
  obtain ⟨⟨hlo, hlt⟩, hb⟩ := h1
  simp only [Nat.add_eq, Nat.sub_eq] at hlo hlt hb hw
  unfold bndOk at hb
  split at hb
  · rename_i m hm
    obtain ⟨e, he, hc⟩ := h.bnd _ m hm
    refine ⟨e, by have := Nat.ble_eq.mp hb; omega, cellIs_of_wd ?_⟩
    have hi : (cs.map (wd E.L E.fp))[p.1 - (2 + np)]? = (frameWords E.L E.fp (2 + np) cs.length)[p.1 - (2 + np)]? := by
      rw [hw]
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some] at hi
    simp only [frameWords, List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.some.injEq] at hi
    rw [show p.1 = 2 + np + (p.1 - (2 + np)) by omega, ← hi, ← nth_eq hlt]
    exact wd_cellIs hc
  · cases hb

/-- **A return's claim**, outside `main`, from its continuation's hook: `kret` of the returned words
whenever a return's facts hold (`RetFacts`). The final assembly takes `kret = Local.RetW` and the
hook from `retOk` (the arity, no bounds after). -/
theorem stmtSim_ret (hE : EnvOk E) (hmain : E.X.main = false) {Kn : Prop} {vs : List Core.V}
    (hkret : ∀ st k, RetFacts E st k vs → E.kret (vs.map E.σ)) : StmtSim E Kn (.ret vs) := by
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
  generalize hs0 : plumbsS E.X s.pre st0 = s0 at hA
  generalize hs1 : need (fasOk s0 (s0.fas ++ s0.fasOut)) 49 s0 = s1 at hA
  generalize hs1p : need (postOk E.X s1.sc E.np (cellsOf E.loc vs)) 84 s1 = s1p at hA
  generalize hs2 : retCopies (cell0 s) (Nat.add 2 E.np) (cellsOf E.loc vs) s1p = s2 at hA
  generalize hs3 : plumbs E.X s.mid s2 = s3 at hA
  have g3 : Grows s3 (put (.jump (cell0 s) 0 1) (need (holds s3.sc (cell0 s) 1) 82 s3)) :=
    ((Grows.refl s3).need (holds s3.sc (cell0 s) 1) 82).put (.jump (cell0 s) 0 1)
  have g2 : Grows s2 _ := (show Grows s2 s3 by rw [← hs3]; exact grows_plumbs _ _ _).trans g3
  have g1p : Grows s1p _ := (show Grows s1p s2 by rw [← hs2]; exact grows_retCopies _ _ _ _).trans g2
  have g1 : Grows s1 _ := (show Grows s1 s1p by rw [← hs1p]; exact grows_need _ _ _).trans g1p
  have g0 : Grows s0 _ := (show Grows s0 s1 by rw [← hs1]; exact grows_need _ _ _).trans g1
  obtain ⟨k1, -, hS1, hc1⟩ := sim_plumbsS hE s.pre hS0 hc0 hA (by rw [hs0]; exact g0)
  rw [hs0] at hS1 hc1
  rw [need_eq (need_true hA (by rw [hs1]; exact g1))] at hs1
  subst hs1
  have hpost := need_true hA (by rw [hs1p]; exact g1p)
  rw [need_eq hpost] at hs1p
  subst hs1p
  obtain ⟨k2, -, hS2, hc2, hws⟩ :=
    retCopies_sim hE (cell0 s) (Nat.add 2 E.np) (cellsOf E.loc vs) hS1 hc1 hA (by rw [hs2]; exact g2)
  rw [hs2] at hS2 hc2
  obtain ⟨k3, -, hS3, hc3⟩ := sim_plumbs hE s.mid hS2 hc2 hA (by rw [hs3]; exact g3)
  rw [hs3] at hS3 hc3
  have h1 := need_true hA (grows_put _ _)
  rw [need_eq h1] at hA
  have hw := code_jump hS3 hA (Grows.refl _)
  have hone := hS3.scope.one h1
  unfold CellIs at hone
  obtain ⟨k4, d, f', rfl, -, hd, hf', -, -, hs⟩ :=
    step_taken (free := E.free) hE.fetch hw hone (gp_ne_zero 0 E.fp) (hS3.safe hc3)
  have hr : retRegs E.L E.fp = some ⟨d.limb 0, f'.limb 0⟩ :=
    retRegs_eq_some_iff.mpr ⟨d, f', by simpa using hd, by simpa using hf', rfl⟩
  refine hkret s3 (k4 + 1) ⟨hS3, ?_, ⟨k4, Nat.lt_succ_self _, _, hr, hs⟩, fun p hp ↦ ?_⟩
  · rw [map_σ, hws, cellsOf_length]
    rfl
  · exact postOk_sound hS1.scope hpost hws p hp

/-! ## Tail calls -/

/-- A frame's cell at `a + b` is the frame `fp·g^a`'s at `b`. -/
theorem addr_shift (fp : K) (a b : ℕ) : fp * addressOfIndex (a + b) = fp * addressOfIndex a * addressOfIndex b := by
  rw [mul_assoc, addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add]

theorem isInK_ofK (a : K) : IsInK (ofK a) := by
  show (ofK a).limb 1 = 0
  simp

/-- **A tail call's jump**: the frame `fp[nfp] = w` holding this frame's return registers, the
`JUMP` on `oc` to the entry `en` of a callee at `e`: on a zero condition the run is at the state
after; otherwise the callee, entered at `w`'s frame with its precondition, returns to this
frame's caller with its postcondition, with fewer steps. -/
theorem tailJump_sim (hE : EnvOk E) {st fin : Emit.St} {k : ℕ} {oc en nfp e : ℕ}
    (hS : Sim E st k) (hch : st.chain = []) (hA : Agrees E fin) (hg : Grows (put (.jump oc en nfp) st) fin)
    (hen : E.L.read (E.fp * addressOfIndex en) = some (ofK (addressOfIndex e)))
    {w : Parameters.E} (hw : E.L.read (E.fp * addressOfIndex nfp) = some w)
    (hregs : retRegs E.L (w.limb 0) = retRegs E.L E.fp)
    {P Q : K → Prop} (hC : FunSpecLtReached guestProgram E.L E.free E.Kb e P Q) (hP : wd E.L E.fp oc ≠ 0 → P (w.limb 0)) :
    ∃ c k', E.L.read (E.fp * addressOfIndex oc) = some c ∧ IsInK c ∧
      (c = 0 → Sim E (put (.jump oc en nfp) st) k') ∧
      (c ≠ 0 → k' < k ∧ Q (w.limb 0) ∧ ∃ r, retRegs E.L E.fp = some r ∧ SafeReached guestProgram E.L E.free k' r) := by
  have hj := code_jump hS hA hg
  obtain ⟨k1, c, d, f', rfl, -, hc, hd, hf', hcK, hdK, hfK, hs⟩ := step_jump (free := E.free) hE.fetch hj (hS.safe hch)
  obtain rfl := Option.some.inj (hd.symm.trans hen)
  obtain rfl := Option.some.inj (hf'.symm.trans hw)
  have hjs : ∃ pc, ESem E pc (.jump oc en nfp) := ⟨0, c, _, _, hc, hd, hf', hcK, hdK, hfK⟩
  by_cases hc0 : c = 0
  · simp only [hc0, ↓reduceIte] at hs
    exact ⟨c, k1, hc, hcK, fun _ ↦ hS.put_at hch hjs (by have := hS.le; omega) hs, fun h ↦ absurd hc0 h⟩
  · simp only [hc0, ↓reduceIte, limb_ofK0] at hs
    obtain ⟨k2, hk2, r, hr, hQ, hs2⟩ := hC _ k1 (by have := hS.le; omega) (hP (by rw [wd_of hc]; exact hc0)) hs
    rw [hregs] at hr
    exact ⟨c, k2, hc, hcK, fun h ↦ absurd h hc0, fun _ ↦ ⟨by omega, hQ, r, hr, hs2⟩⟩

theorem storesNext_cons (nfp fs o a : ℕ) (as : List ℕ) (st : Emit.St) : storesNext nfp fs o (a :: as) st =
    storesNext nfp fs (o + 1) as (bif Nat.beq a (Nat.add fs o) then st else put (.deref nfp o a .cell) st) := by
  rw [storesNext]

/-- **A loop tail's stores**: each argument stored into the next frame through `nfp`, or its cell
already the next frame's. -/
theorem storesNext_sim (hE : EnvOk E) (nfp fs : ℕ) : ∀ (o : ℕ) (as : List ℕ) {st fin : Emit.St} {k : ℕ},
    Sim E st k → st.chain = [] → Agrees E fin → Grows (storesNext nfp fs o as st) fin →
    ∃ k', k' ≤ k ∧ Sim E (storesNext nfp fs o as st) k' ∧ (storesNext nfp fs o as st).chain = [] ∧
      ∀ i (hi : i < as.length), as[i] = fs + (o + i) ∨ ∃ pc, Guest.Holds E.L E.free pc E.fp (.deref nfp (o + i) as[i] .cell)
  | o, [], st, fin, k, hS, hch, _, _ => ⟨k, le_rfl, hS, hch, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | o, a :: as, st, fin, k, hS, hch, hA, hg => by
    rw [storesNext_cons] at hg ⊢
    have g1 := (grows_storesNext nfp fs (o + 1) as _).trans hg
    obtain ⟨k1, hk1, hS1, hc1, h0⟩ : ∃ k1, k1 ≤ k ∧
        Sim E (bif Nat.beq a (Nat.add fs o) then st else put (.deref nfp o a .cell) st) k1 ∧
        (bif Nat.beq a (Nat.add fs o) then st else put (.deref nfp o a .cell) st).chain = [] ∧
        (a = fs + o ∨ ∃ pc, Guest.Holds E.L E.free pc E.fp (.deref nfp o a .cell)) := by
      cases hb : Nat.beq a (Nat.add fs o)
      · rw [hb, Bool.cond_false] at g1
        rw [Bool.cond_false]
        obtain ⟨k1, rfl, hh, hS1⟩ := sim_put hE rfl hA g1 hS hch
        exact ⟨k1, by omega, hS1, by rw [put_chain]; exact hch, .inr ⟨_, hh⟩⟩
      · rw [Bool.cond_true]
        exact ⟨k, le_rfl, hS, hch, .inl (Nat.eq_of_beq_eq_true hb)⟩
    obtain ⟨k2, hk2, hS2, hc2, hall⟩ := storesNext_sim hE nfp fs (o + 1) as hS1 hc1 hA hg
    refine ⟨k2, by omega, hS2, hc2, fun i hi ↦ ?_⟩
    cases i with
    | zero => simpa using h0
    | succ i =>
      rcases hall i (by simpa using hi) with h | ⟨pc, h⟩
      · exact .inl (by simp only [List.getElem_cons_succ]; omega)
      · exact .inr ⟨pc, by rw [show o + (i + 1) = o + 1 + i by omega]; simpa using h⟩

/-- The return registers of a frame whose cells `0`, `1` read as this frame's. -/
theorem retRegs_copied {κ : ℕ} {L : MemoryImage κ} {fp fp' : K}
    (h0 : L.read (fp' * addressOfIndex 0) = L.read (fp * addressOfIndex 0))
    (h1 : L.read (fp' * addressOfIndex 1) = L.read (fp * addressOfIndex 1)) : retRegs L fp' = retRegs L fp := by
  unfold retRegs
  rw [h0, h1]

/-- A `DEREF fp[nfp]·g^o ← fp[o]` that held, `fp[nfp] = w`: `w`'s frame's cell `o` reads as this one's. -/
theorem copy_cell {κ : ℕ} {L : MemoryImage κ} {fp : K} {pc nfp o : ℕ} {w : Parameters.E}
    (hw : L.read (fp * addressOfIndex nfp) = some w) (h : Guest.Holds L (fun _ ↦ 0) pc fp (.deref nfp o o .cell)) :
    L.read (w.limb 0 * addressOfIndex o) = L.read (fp * addressOfIndex o) := by
  obtain ⟨p, v, hp, -, hv, h4⟩ := deref_cell h
  obtain rfl := Option.some.inj (hp.symm.trans hw)
  rw [hv, h4]

/-- **A conditional tail call's lowering, run** (`emitCall`, `form` bit `2`): the condition
`fp[oc]` a word of `K`; zero, the run at the state after; not zero, the callee entered at the
frame `pv` the call set up returns to this frame's caller with `Q pv`, the arguments' words the
frame's. -/
theorem emitCallTail_sim (hE : EnvOk E) {form : ℕ} {f : FnId} {nfp en oc : ℕ} {args : List ℕ}
    {st fin : Emit.St} {k : ℕ} (hS : Sim E st k) (hch : st.chain = []) (hA : Agrees E fin)
    (hg : Grows (emitCall form f nfp en oc args [] st) fin) (htl : Nat.beq (Nat.land form 2) 2 = true)
    {P Q : K → Prop} (hC : ∀ e, entryOf E.X f = some e → FunSpecLtReached guestProgram E.L E.free E.Kb e P Q)
    (hP : ∀ pv, CallFrame E nfp args (Nat.beq (Nat.land form 1) 1) pv → wd E.L E.fp oc ≠ 0 → P pv) :
    ∃ c k', E.L.read (E.fp * addressOfIndex oc) = some c ∧ IsInK c ∧
      (c = 0 → Sim E (emitCall form f nfp en oc args [] st) k') ∧
      (c ≠ 0 → k' < k ∧ ∃ pv, Q pv ∧ args.map (wd E.L E.fp) = frameWords E.L pv 2 args.length ∧
        ∃ r, retRegs E.L E.fp = some r ∧ SafeReached guestProgram E.L E.free k' r) := by
  have hcall : emitCall form f nfp en oc args [] st = put (.jump oc en nfp) (put (.deref nfp 0 0 .cell)
      (put (.deref nfp 1 1 .cell)
        (bif Nat.beq (Nat.land form 1) 1 then put (.deref nfp (Nat.add 2 args.length) nfp .cell)
          (derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st))))
         else derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st)))))) := by
    unfold emitCall; rw [htl]; rfl
  rw [hcall] at hg ⊢
  generalize hs5 : (bif Nat.beq (Nat.land form 1) 1 then put (.deref nfp (Nat.add 2 args.length) nfp .cell)
          (derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st))))
         else derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st)))) = s5 at hg
  generalize hs6 : put (.deref nfp 1 1 .cell) s5 = s6 at hg
  generalize hs7 : put (.deref nfp 0 0 .cell) s6 = s7 at hg ⊢
  have g7 : Grows s7 fin := (grows_put _ s7).trans hg
  have g6 : Grows s6 fin := (grows_put (.deref nfp 0 0 .cell) s6).trans (hs7 ▸ g7)
  have g5 : Grows s5 fin := (grows_put (.deref nfp 1 1 .cell) s5).trans (hs6 ▸ g6)
  obtain ⟨k5, e, hk5, he, hen, hS5, hc5, hst, hself⟩ := callHead_sim hE hS hch hA (hs5 ▸ g5)
  rw [hs5] at hS5 hc5
  obtain ⟨k6, rfl, h1, hS6⟩ := sim_put hE rfl hA (hs6 ▸ g6) hS5 hc5
  have hc6 : s6.chain = [] := by rw [← hs6, put_chain]; exact hc5
  rw [hs6] at hS6
  obtain ⟨k7, rfl, h0, hS7⟩ := sim_put hE rfl hA (hs7 ▸ g7) hS6 hc6
  have hc7 : s7.chain = [] := by rw [← hs7, put_chain]; exact hc6
  rw [hs7] at hS7
  have h1' : Guest.Holds E.L E.free _ E.fp (.deref nfp 1 1 .cell) := h1
  have h0' : Guest.Holds E.L E.free _ E.fp (.deref nfp 0 0 .cell) := h0
  obtain ⟨p, -, hp, hpK, -, -⟩ := deref_cell h1'
  have hframe : CallFrame E nfp args (Nat.beq (Nat.land form 1) 1) (p.limb 0) := callFrame_of hp hpK hst hself
  obtain ⟨c, k', hc, hcK, hz, hnz⟩ := tailJump_sim hE hS7 hc7 hA hg hen hp
    (retRegs_copied (copy_cell hp h0') (copy_cell hp h1')) (hC e he) (hP _ hframe)
  refine ⟨c, k', hc, hcK, hz, fun hc0 ↦ ?_⟩
  obtain ⟨hk', hQ, r, hr, hs⟩ := hnz hc0
  exact ⟨by omega, _, hQ, words_of_reads fun i hi ↦ hframe.stored i hi, r, hr, hs⟩

/-- **A loop tail's lowering, run** (`emitTail`): the next frame `fp·g^fs`, its arguments, frame
pointer and return registers stored; the condition `fp[oc]` a word of `K`; zero, the run at the
state after; not zero, the callee entered at the next frame with its precondition (from the frame,
`CallFrame`) returns to this frame's caller with `Q`, the arguments' words the frame's. -/
theorem emitTail_sim (hE : EnvOk E) {fs : ℕ} {f : FnId} {mid : List Plumb}
    {scale nfp en fpc oc : ℕ} {args : List ℕ} {st fin : Emit.St} {k : ℕ} (hS : Sim E st k) (hch : st.chain = [])
    (hA : Agrees E fin) (hg : Grows (emitTail E.X fs f mid scale nfp en fpc oc args st) fin)
    {P Q : K → Prop} (hC : ∀ e, entryOf E.X f = some e → FunSpecLtReached guestProgram E.L E.free E.Kb e P Q)
    (hP : ∀ pv, CallFrame E nfp args true pv → wd E.L E.fp oc ≠ 0 → P pv) :
    ∃ c k', E.L.read (E.fp * addressOfIndex oc) = some c ∧ IsInK c ∧
      (c = 0 → Sim E (emitTail E.X fs f mid scale nfp en fpc oc args st) k') ∧
      (c ≠ 0 → k' < k ∧ ∃ pv, Q pv ∧ args.map (wd E.L E.fp) = frameWords E.L pv 2 args.length ∧
        ∃ r, retRegs E.L E.fp = some r ∧ SafeReached guestProgram E.L E.free k' r) := by
  have ht : emitTail E.X fs f mid scale nfp en fpc oc args st = put (.jump oc en nfp)
      (put (.deref nfp 0 0 .cell) (put (.deref nfp 1 1 .cell)
        (bif Nat.beq nfp (Nat.add fs (Nat.add 2 args.length)) then
          storesNext nfp fs 2 args (put (.set en (.entry f)) (plumbs E.X mid (put (.mul fpc scale nfp)
            (put (.set scale (.gp fs)) (need (fpOk E.X st.sc fpc && has oc) 60 st)))))
         else put (.deref nfp (Nat.add 2 args.length) nfp .cell) (storesNext nfp fs 2 args (put (.set en (.entry f))
           (plumbs E.X mid (put (.mul fpc scale nfp) (put (.set scale (.gp fs))
             (need (fpOk E.X st.sc fpc && has oc) 60 st))))))))) := by
    unfold emitTail; rfl
  rw [ht] at hg ⊢
  generalize hs1 : need (fpOk E.X st.sc fpc && has oc) 60 st = t1 at hg
  generalize hs2 : put (.set scale (.gp fs)) t1 = t2 at hg
  generalize hs3 : put (.mul fpc scale nfp) t2 = t3 at hg
  generalize hs4 : plumbs E.X mid t3 = t4 at hg
  generalize hs5 : put (.set en (.entry f)) t4 = t5 at hg
  generalize hs6 : storesNext nfp fs 2 args t5 = t6 at hg
  generalize hs7 : (bif Nat.beq nfp (Nat.add fs (Nat.add 2 args.length)) then t6
    else put (.deref nfp (Nat.add 2 args.length) nfp .cell) t6) = t7 at hg
  generalize hs8 : put (.deref nfp 1 1 .cell) t7 = t8 at hg
  generalize hs9 : put (.deref nfp 0 0 .cell) t8 = t9 at hg ⊢
  have g9 : Grows t9 fin := (grows_put _ t9).trans hg
  have g8 : Grows t8 fin := (grows_put (.deref nfp 0 0 .cell) t8).trans (hs9 ▸ g9)
  have g7 : Grows t7 fin := (grows_put (.deref nfp 1 1 .cell) t7).trans (hs8 ▸ g8)
  have g6 : Grows t6 fin := (grows_cond (c := Nat.beq nfp (Nat.add fs (Nat.add 2 args.length))) (Grows.refl t6)
    (grows_put (.deref nfp (Nat.add 2 args.length) nfp .cell) t6)).trans (hs7 ▸ g7)
  have g5 : Grows t5 fin := (grows_storesNext nfp fs 2 args t5).trans (hs6 ▸ g6)
  have g4 : Grows t4 fin := (grows_put (.set en (.entry f)) t4).trans (hs5 ▸ g5)
  have g3 : Grows t3 fin := (grows_plumbs E.X mid t3).trans (hs4 ▸ g4)
  have g2 : Grows t2 fin := (grows_put (.mul fpc scale nfp) t2).trans (hs3 ▸ g3)
  have g1 : Grows t1 fin := (grows_put (.set scale (.gp fs)) t1).trans (hs2 ▸ g2)
  have hok := need_true hA (hs1 ▸ g1)
  rw [need_eq hok] at hs1
  subst hs1
  simp only [Bool.and_eq_true] at hok
  have hfpc := hS.scope.fpOk hE hok.1
  -- the next frame `nfp = fp·g^fs`
  obtain ⟨k2, rfl, ⟨ws, hsc, hws⟩, hS2⟩ := sim_put hE rfl hA (hs2 ▸ g2) hS hch
  have hc2 : t2.chain = [] := by rw [← hs2, put_chain]; exact hch
  rw [hs2] at hS2
  obtain ⟨k3, rfl, hh3, hS3⟩ := sim_put hE rfl hA (hs3 ▸ g3) hS2 hc2
  have hc3 : t3.chain = [] := by rw [← hs3, put_chain]; exact hc2
  rw [hs3] at hS3
  have hW : E.L.read (E.fp * addressOfIndex nfp) = some (ofK (E.fp * addressOfIndex fs)) := by
    unfold CellIs at hfpc
    obtain ⟨vA, vB, hA', hB', hC'⟩ := (hh3 : Guest.Holds E.L E.free _ E.fp (.mul fpc scale nfp))
    rw [hC', Option.some.inj (hA'.symm.trans hfpc), Option.some.inj (hB'.symm.trans hsc), hws]
    simp only [Sym.val, gpow_zero', mul_one, ← ofK_mul]
  obtain ⟨k4, hk4, hS4, hc4⟩ := sim_plumbs hE mid hS3 hc3 hA (hs4 ▸ g4)
  rw [hs4] at hS4 hc4
  obtain ⟨k5, rfl, ⟨w5, hen, e, he, rfl⟩, hS5⟩ := sim_put hE rfl hA (hs5 ▸ g5) hS4 hc4
  have hc5 : t5.chain = [] := by rw [← hs5, put_chain]; exact hc4
  rw [hs5] at hS5
  obtain ⟨k6, hk6, hS6, hc6, hst⟩ := storesNext_sim hE nfp fs 2 args hS5 hc5 hA (hs6 ▸ g6)
  rw [hs6] at hS6 hc6
  obtain ⟨k7, hk7, hS7, hc7, hself⟩ : ∃ k7, k7 ≤ k6 ∧ Sim E t7 k7 ∧ t7.chain = [] ∧
      (nfp = fs + (2 + args.length) ∨ ∃ pc, Guest.Holds E.L E.free pc E.fp (.deref nfp (2 + args.length) nfp .cell)) := by
    cases hb : Nat.beq nfp (Nat.add fs (Nat.add 2 args.length))
    · rw [hb, Bool.cond_false] at hs7
      subst hs7
      obtain ⟨k7, rfl, hh, hS7⟩ := sim_put hE rfl hA g7 hS6 hc6
      exact ⟨k7, by omega, hS7, by rw [put_chain]; exact hc6, .inr ⟨_, hh⟩⟩
    · rw [hb, Bool.cond_true] at hs7
      subst hs7
      exact ⟨k6, le_rfl, hS6, hc6, .inl (Nat.eq_of_beq_eq_true hb)⟩
  obtain ⟨k8, rfl, h1, hS8⟩ := sim_put hE rfl hA (hs8 ▸ g8) hS7 hc7
  have hc8 : t8.chain = [] := by rw [← hs8, put_chain]; exact hc7
  rw [hs8] at hS8
  obtain ⟨k9, rfl, h0, hS9⟩ := sim_put hE rfl hA (hs9 ▸ g9) hS8 hc8
  have hc9 : t9.chain = [] := by rw [← hs9, put_chain]; exact hc8
  rw [hs9] at hS9
  have hregs := retRegs_copied (copy_cell hW (h0 : Guest.Holds E.L E.free _ E.fp (.deref nfp 0 0 .cell)))
    (copy_cell hW (h1 : Guest.Holds E.L E.free _ E.fp (.deref nfp 1 1 .cell)))
  have hframe : CallFrame E nfp args true (E.fp * addressOfIndex fs) := by
    refine ⟨⟨_, hW, isInK_ofK _, limb_ofK0 _, fun _ ↦ ?_⟩, fun i hi ↦ ?_⟩
    · rcases hself with h | ⟨pc, hh⟩
      · rw [← addr_shift, ← h]; exact hW
      · obtain ⟨p, v, hp, -, hv, h4⟩ := deref_cell hh
        obtain rfl := Option.some.inj (hp.symm.trans hW)
        obtain rfl := Option.some.inj (hv.symm.trans hW)
        rwa [limb_ofK0] at h4
    · rcases hst i hi with h | ⟨pc, hh⟩
      · rw [h, addr_shift]
      · obtain ⟨p, v, hp, -, hv, h4⟩ := deref_cell hh
        obtain rfl := Option.some.inj (hp.symm.trans hW)
        rw [limb_ofK0] at h4
        rw [hv, h4]
  have hP' : wd E.L E.fp oc ≠ 0 → P ((ofK (E.fp * addressOfIndex fs)).limb 0) := by
    rw [limb_ofK0]; exact hP _ hframe
  obtain ⟨c, k', hc, hcK, hz, hnz⟩ := tailJump_sim hE hS9 hc9 hA hg hen hW hregs (hC e he) hP'
  refine ⟨c, k', hc, hcK, hz, fun hc0 ↦ ?_⟩
  obtain ⟨hk', hQ, r, hr, hs⟩ := hnz hc0
  rw [limb_ofK0] at hQ
  exact ⟨by omega, _, hQ, words_of_reads fun i hi ↦ hframe.stored i hi, r, hr, hs⟩

/-! ## A conditional call's block -/

/-- **After a tail call** (`St.tail`), the block's next statement is `ret []`. -/
theorem tail_next {st : Emit.St} (ht : st.tail = true) :
    ∀ {ss : List Core.Stmt}, Agrees E (E.B ss st) → ∃ ss', ss = .ret [] :: ss'
  | [], hA => by
    exfalso
    have h := need_true hA (grows_need (fasOk st st.fas) 48 (need (st.chain.isEmpty && !st.tail) 45 st))
    simp [ht] at h
  | s :: ss, hA => by
    have hg : Grows (chainOk s st) (E.B (s :: ss) st) :=
      (grows_emitS E.X E.loc E.fs E.np s _).trans (grows_emitL E.X E.loc E.fs E.np ss _)
    cases s with
    | ret vs =>
      cases vs with
      | nil => exact ⟨ss, rfl⟩
      | cons v vs => exfalso; have h := need_true hA hg; simp [ht] at h
    | match_ x arms => exfalso; have h := need_true hA hg; simp [ht] at h
    | atom => exfalso; have h := need_true hA hg; simp [ht] at h
    | ite => exfalso; have h := need_true hA hg; simp [ht] at h
    | call => exfalso; have h := need_true hA hg; simp [ht] at h
    | callIf => exfalso; have h := need_true hA hg; simp [ht] at h
    | dispatch => exfalso; have h := need_true hA hg; simp [ht] at h

/-- **A block starting with a conditional call**: its callee's contract given (`CalleeOk`), the
rest of the block's claim, and, the rest a `ret []`, `kret []` from a return to the caller with
fewer than `Kb` steps.
A plain conditional call goes on at the state after it; a tail call, taken, returns to the caller,
the next statement `ret []` (`tail_next`), its block holding by `kret []`. -/
theorem blockSim_cons_callIf (hE : EnvOk E) {Kn : Prop} {c : Core.V} {f : FnId}
    {args : List Core.V} {ss : List Core.Stmt} (hss : BlockSim E Kn ss) (hcal : CalleeOk E Kn f args.length 0)
    (hkret : (∃ ss', ss = .ret [] :: ss') → ∀ k' < E.Kb, ∀ r, retRegs E.L E.fp = some r →
      SafeReached guestProgram E.L E.free k' r → E.kret []) :
    BlockSim E Kn (.callIf c f args :: ss) := by
  intro st k hKn hS hA N hN
  obtain ⟨P, Q, hspec, hrel, hpre⟩ := hcal
  have hA' : Agrees E (E.B ss (E.S (.callIf c f args) st)) := hA
  have hAS : Agrees E (E.S (.callIf c f args) st) := hA'.of_grows (grows_emitL _ _ _ _ ss _)
  have hnext : ∀ k', Sim E (E.S (.callIf c f args) st) k' →
      HoldsListQ E.Q E.CR E.rd E.σ ss N E.kret := fun k' h ↦ hss _ k' hKn h hA' N hN
  have hfin : (E.S (.callIf c f args) st).tail = true → ((∃ ss', ss = .ret [] :: ss') → E.kret []) →
      HoldsListQ E.Q E.CR E.rd E.σ ss N E.kret := fun ht hk ↦ by
    obtain ⟨ss', rfl⟩ := tail_next ht hA'
    exact hk ⟨ss', rfl⟩
  show IsInK (E.σ c) ∧ (E.σ c ≠ 0 → E.CR f (args.map E.σ) []) ∧ HoldsListQ E.Q E.CR E.rd E.σ ss N E.kret
  obtain ⟨hSc, hch⟩ := chainOk_sim (fun _ _ h ↦ Core.Stmt.noConfusion h) hS hAS (grows_emitS _ _ _ _ _ _)
  simp only [Env.S] at hAS hnext hfin
  generalize chainOk (.callIf c f args) st = st' at hSc hch hAS hnext hfin
  revert hAS hnext hfin
  simp only [emitS]
  generalize hp : Emit.pop st' = p
  obtain ⟨s, st0⟩ := p
  dsimp only
  have hS0 : Sim E st0 k := by have := sim_pop hSc; rw [hp] at this; exact this
  have hc0 : st0.chain = [] := by have := (keeps_pop st').2.2.2; rw [hp] at this; exact this.trans hch
  have hpl0 : ∀ (fin : Emit.St), Agrees E fin → Grows (plumbsS E.X s.pre st0) fin →
      ∃ k' ≤ k, Sim E (plumbsS E.X s.pre st0) k' ∧ (plumbsS E.X s.pre st0).chain = [] :=
    fun _ ha hg ↦ sim_plumbsS hE s.pre hS0 hc0 ha hg
  generalize plumbsS E.X s.pre st0 = st1 at hpl0
  have hσ : ∀ {x}, E.L.read (E.fp * addressOfIndex (cellOf E.loc c)) = some x → E.σ c = x := fun h ↦ wd_of h
  have hcr : ∀ pv, Q pv → (cellsOf E.loc args).map (wd E.L E.fp) = frameWords E.L pv 2 (cellsOf E.loc args).length →
      E.CR f (args.map E.σ) [] := fun pv hQ ha ↦ by
    have := (hrel pv hQ).1
    rw [frameWords_zero] at this
    rw [map_σ, ha, cellsOf_length]
    exact this
  cases hf4 : Nat.beq (Nat.land s.form 4) 4 with
  | true =>
    cases hc : s.cells with
    | nil => intro hA; exact (push_fail_absurd hA).elim
    | cons nfp cs =>
      cases cs with
      | nil => intro hA; exact (push_fail_absurd hA).elim
      | cons en cs1 =>
        dsimp only
        cases hb2 : Nat.beq (Nat.land s.form 2) 2
        · simp only [Bool.cond_false]
          intro hA hnext _
          obtain ⟨k1, -, hS1, hc1⟩ := hpl0 _ hA ((grows_need _ 63 st1).trans (grows_emitCall _ _ _ _ _ _ _ _))
          have hl := need_true hA (grows_emitCall _ _ _ _ _ _ _ _)
          rw [need_eq hl] at hA hnext
          have hpc := pc_lt_emitCall hA (Grows.refl _) hS1.pc
          rw [Bool.and_eq_true] at hl
          obtain ⟨cv, k', hcv, hcK, hcall, hSf, -⟩ := emitCall_sim hE hS1 hc1 hA (Grows.refl _) hb2 hspec
            fun pv hf hne ↦ hpre st1.sc st1.pc _ none nfp _ _ pv hKn hS1.scope hpc hl.2
              (fun c' hc' ↦ by simp only [Option.mem_def, Option.some.injEq] at hc'; subst hc'; exact hne)
              (fun p hp ↦ by cases hp) (cellsOf_length _ _) (loopOk_loop hl.1) hf
          rw [hσ hcv]
          refine ⟨hcK, fun h0 ↦ ?_, hnext k' hSf⟩
          obtain ⟨pv, hQ, ha, -⟩ := hcall h0
          exact hcr pv hQ ha
        · simp only [Bool.cond_true]
          intro hA hnext hfin
          have hAc := hA.of_grows (keeps_tail _ true).grows
          obtain ⟨k1, -, hS1, hc1⟩ := hpl0 _ hAc ((grows_need _ 62 st1).trans (grows_emitCall _ _ _ _ _ _ _ _))
          have hm := need_true hAc (grows_emitCall _ _ _ _ _ _ _ _)
          rw [need_eq hm] at hAc hnext
          have hpc := pc_lt_emitCall hAc (Grows.refl _) hS1.pc
          simp only [Bool.and_eq_true] at hm
          obtain ⟨cv, k', hcv, hcK, hz, hnz⟩ := emitCallTail_sim hE hS1 hc1 hAc (Grows.refl _) hb2 hspec
            fun pv hf hne ↦ hpre st1.sc st1.pc _ none nfp _ _ pv hKn hS1.scope hpc hm.2
              (fun c' hc' ↦ by simp only [Option.mem_def, Option.some.injEq] at hc'; subst hc'; exact hne)
              (fun p hp ↦ by cases hp) (cellsOf_length _ _) (loopOk_loop hm.1.2) hf
          rw [hσ hcv]
          refine ⟨hcK, fun h0 ↦ ?_, ?_⟩
          · obtain ⟨-, pv, hQ, ha, -⟩ := hnz h0
            exact hcr pv hQ ha
          · by_cases h0 : cv = 0
            · exact hnext k' ((hz h0).keeps (keeps_tail _ true) rfl)
            · obtain ⟨hk', -, -, -, r, hr, hs⟩ := hnz h0
              exact hfin (by trivial) fun h ↦ hkret h k' (by have := hS1.le; omega) r hr hs
  | false =>
    cases hc : s.cells with
    | nil => intro hA; exact (push_fail_absurd hA).elim
    | cons scale cs =>
      cases cs with
      | nil => intro hA; exact (push_fail_absurd hA).elim
      | cons nfp cs1 =>
      cases cs1 with
      | nil => intro hA; exact (push_fail_absurd hA).elim
      | cons en cs2 =>
      cases cs2 with
      | nil => intro hA; exact (push_fail_absurd hA).elim
      | cons fpc cs3 =>
        dsimp only
        intro hA hnext hfin
        have hAc := hA.of_grows (keeps_tail _ true).grows
        obtain ⟨k1, -, hS1, hc1⟩ := hpl0 _ hAc ((grows_need _ 62 st1).trans (grows_emitTail _ _ _ _ _ _ _ _ _ _ _))
        have hm := need_true hAc (grows_emitTail _ _ _ _ _ _ _ _ _ _ _)
        rw [need_eq hm] at hAc hnext
        have hpc := pc_lt_emitTail hAc (Grows.refl _) hS1.pc
        rw [Bool.and_eq_true] at hm
        obtain ⟨cv, k', hcv, hcK, hz, hnz⟩ := emitTail_sim hE hS1 hc1 hAc (Grows.refl _) hspec
          fun pv hf hne ↦ hpre st1.sc st1.pc _ none nfp _ _ pv hKn hS1.scope hpc hm.2
            (fun c' hc' ↦ by simp only [Option.mem_def, Option.some.injEq] at hc'; subst hc'; exact hne)
            (fun p hp ↦ by cases hp) (cellsOf_length _ _) (fun _ ↦ rfl) hf
        rw [hσ hcv]
        refine ⟨hcK, fun h0 ↦ ?_, ?_⟩
        · obtain ⟨-, pv, hQ, ha, -⟩ := hnz h0
          exact hcr pv hQ ha
        · by_cases h0 : cv = 0
          · exact hnext k' ((hz h0).keeps (keeps_tail _ true) rfl)
          · obtain ⟨hk', -, -, -, r, hr, hs⟩ := hnz h0
            exact hfin (by trivial) fun h ↦ hkret h k' (by have := hS1.le; omega) r hr hs

/-! ## A dispatch -/

/-! ## Bounds the scope gives -/

/-- The loads the scope files held. -/
theorem ScopeHolds.loadsHold {sc : Scope} (h : ScopeHolds E sc) :
    ∀ d p off, availLoad sc d p off = true → Core.LoadHolds E.L.read (wd E.L E.fp p) off (wd E.L E.fp d) := by
  intro d p off hl
  unfold availLoad at hl
  split at hl
  · rename_i l hl'
    obtain ⟨q, hq, hqe⟩ := List.any_eq_true.mp hl
    simp only [Bool.and_eq_true, Nat.beq_eq] at hqe
    obtain ⟨pc, hh⟩ := h.loads d l hl' q hq
    rw [hqe.1, hqe.2] at hh
    exact load_deref hh
  · cases hl

/-- **A cell the scope knows a `SET` of `1 + g^k` in** (`onePowOf`). -/
theorem ScopeHolds.onePowOf {sc : Scope} (h : ScopeHolds E sc) {q k : ℕ} (hq : Emit.onePowOf sc q = some k) :
    wd E.L E.fp q = ofK (1 + addressOfIndex k) := by
  unfold Emit.onePowOf at hq
  split at hq
  · rename_i o k0 k1 ho
    simp only [Bool.cond_eq_ite, Bool.and_eq_true, Nat.beq_eq] at hq
    split_ifs at hq with hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨pc, w, hr, hw⟩ := h.avail _ _ ho
    rw [wd_of hr, show w = _ from hw, imm_of_ofBits (onePlusPow_spec hq)]
  · cases hq

/-- **A cell the scope knows a `MUL c c c` of** holds `0` or `1`. -/
theorem ScopeHolds.idem {sc : Scope} (h : ScopeHolds E sc) {c : ℕ} (hc : availMul sc c c c = true) :
    wd E.L E.fp c = 0 ∨ wd E.L E.fp c = 1 := by
  unfold availMul at hc
  split at hc
  · rename_i x y z hx
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hc
    obtain ⟨rfl, hxy⟩ := hc
    obtain ⟨pc, hh⟩ := h.avail _ _ hx
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact IsIdempotentElem.iff_eq_zero_or_one.mp (wd_mul (pc := pc) hh).symm
  · cases hc

/-- **A cell the scope knows to be `b·(1 + g^k)`, `b` boolean** (`boolPowOf`): `0` or `1 + g^k`. -/
theorem ScopeHolds.boolPowOf {sc : Scope} (h : ScopeHolds E sc) {u k : ℕ} (hu : Emit.boolPowOf sc u = some k) :
    wd E.L E.fp u = 0 ∨ wd E.L E.fp u = ofK (1 + addressOfIndex k) := by
  unfold Emit.boolPowOf at hu
  split at hu
  · rename_i x y z hm
    simp only [Bool.cond_eq_ite, Nat.beq_eq] at hu
    split_ifs at hu with hz
    subst hz
    obtain ⟨pc, hh⟩ := h.avail _ _ hm
    rw [wd_mul (pc := pc) hh]
    have key : ∀ {p q : ℕ}, availMul sc p p p = true → Emit.onePowOf sc q = some k →
        wd E.L E.fp p * wd E.L E.fp q = 0 ∨ wd E.L E.fp p * wd E.L E.fp q = ofK (1 + addressOfIndex k) := by
      intro p q hb hc
      rw [h.onePowOf hc]
      rcases h.idem hb with h0 | h1
      · exact .inl (by rw [h0, zero_mul])
      · exact .inr (by rw [h1, one_mul])
    rcases orOpt_eq_some hu with hq | hq
    · obtain ⟨hb, hc⟩ := optIf_eq_some hq
      exact key hb hc
    · obtain ⟨hb, hc⟩ := optIf_eq_some hq
      rw [mul_comm]
      exact key hb hc
  · cases hu

/-- A slot `slotAt` finds is listed. -/
theorem slotAt_mem {S : List (ℕ × ℕ)} {i e : ℕ} (h : slotAt S i = some e) : (i, e) ∈ S := by
  unfold slotAt at h
  obtain ⟨⟨a, b⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  have hi := List.find?_some hs
  obtain rfl := Nat.eq_of_beq_eq_true hi
  exact List.mem_of_find?_eq_some hs

/-- `slotsBnd`'s bound is above each of its slots' exponents. -/
theorem slotsBnd_spec {S : List (ℕ × ℕ)} {o : ℕ} :
    ∀ {k m : ℕ}, slotsBnd S o k = some m → ∀ d < k, ∃ e < m, (o + d, e) ∈ S
  | 0, _, _, d, hd => absurd hd (Nat.not_lt_zero d)
  | k + 1, m, h, d, hd => by
    unfold slotsBnd at h
    split at h
    · rename_i m' e h1 h2
      obtain rfl := Option.some.inj h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd | rfl
      · obtain ⟨e', he', hm⟩ := slotsBnd_spec h1 d hd
        exact ⟨e', lt_of_lt_of_le he' (Nat.le_max_left _ _), hm⟩
      · exact ⟨e, lt_of_lt_of_le (Nat.lt_succ_self e) (Nat.le_max_right _ _), slotAt_mem h2⟩
    · cases h

/-- **A slot the scope knows** (`tabSlots`): the table's word there is its power of `g`. -/
theorem ScopeHolds.tabSlots (hp : E.X.pows.Ok) {sc : Scope} (h : ScopeHolds E sc) {w i e : ℕ}
    (hs : (i, e) ∈ Emit.tabSlots E.X sc w) :
    Core.LoadHolds E.L.read (wd E.L E.fp w) i (ofK (addressOfIndex e)) := by
  obtain ⟨o, -, ho⟩ := List.mem_flatMap.mp hs
  split at ho
  · rename_i e' l hg hl
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp ho
    obtain ⟨hq, hw⟩ := List.mem_filter.mp hq
    obtain ⟨pc, hh⟩ := h.loads o l hl q hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
    have hv := load_deref hh
    rw [Nat.eq_of_beq_eq_true hw, wd_cellIs (h.gpOf hp hg)] at hv
    exact hv
  · cases ho

/-- **A word read from a table of constants** (`tabAt`) at `fp[w]·fp[x]·g^o` is one of them. -/
theorem ScopeHolds.tabAt (hp : E.X.pows.Ok) {sc : Scope} (h : ScopeHolds E sc) {w x o n : ℕ} {v}
    (ht : Emit.tabAt E.X sc w x o = some n)
    (hv : Core.LoadHolds E.L.read (wd E.L E.fp w * wd E.L E.fp x) o v) : ∃ e < n, v = ofK (addressOfIndex e) := by
  unfold Emit.tabAt at ht
  split at ht
  · rename_i k hk
    obtain ⟨d, hd, hx⟩ := h.bnd x k hk
    obtain ⟨e, he, hs⟩ := slotsBnd_spec ht d hd
    obtain ⟨hwK, hr⟩ := h.tabSlots hp hs
    obtain ⟨a, ha⟩ := (isInK_iff _).mp hwK
    refine ⟨e, he, Option.some.inj (hv.2.symm.trans ?_)⟩
    rw [ha, limb_ofK0] at hr
    have hx' : wd E.L E.fp x = ofK (addressOfIndex d) := wd_cellIs hx
    rw [← hr, hx', ha, ← ofK_mul, limb_ofK0, mul_assoc, addressOfIndex, addressOfIndex, addressOfIndex,
      ← pow_add, Nat.add_comm d o]
  · cases ht

/-- **A bound from a table of constants holds** (`tabOf`). -/
theorem ScopeHolds.tabOf (hp : E.X.pows.Ok) {sc : Scope} (h : ScopeHolds E sc) {c n : ℕ}
    (ht : Emit.tabOf E.X sc c = some n) : ∃ e < n, wd E.L E.fp c = ofK (addressOfIndex e) := by
  unfold Emit.tabOf at ht
  split at ht
  · rename_i l hl
    obtain ⟨q, hq, hqe⟩ := List.exists_of_findSome?_eq_some ht
    split at hqe
    · rename_i a b p hav
      simp only [Bool.cond_eq_ite, Nat.beq_eq] at hqe
      split_ifs at hqe with hpq
      obtain ⟨pc, hh⟩ := h.loads c l hl q hq
      obtain ⟨pc', hm⟩ := h.avail _ _ hav
      have hv := load_deref hh
      rw [← hpq, wd_mul (pc := pc') hm] at hv
      rcases orOpt_eq_some hqe with ht | ht
      · exact h.tabAt hp ht hv
      · exact h.tabAt hp ht (by rwa [mul_comm] at hv)
    · cases hqe
  · cases ht

/-- `bndOf` one step: its bound holds, given its products' factors' bounds one level down. -/
theorem ScopeHolds.bndOf_step (hE : EnvOk E) {sc : Scope} (h : ScopeHolds E sc) {pc : ℕ}
    (hmem : MemIf E.L E.fp (memsAt E.X pc)) {fuel : ℕ}
    (ih : ∀ f, fuel = f + 1 → ∀ {c n : ℕ}, Emit.bndOf E.X sc pc f c = some n →
      ∃ e < n, wd E.L E.fp c = ofK (addressOfIndex e))
    {c n : ℕ} (hb0 : Emit.bndOf E.X sc pc fuel c = some n) : ∃ e < n, wd E.L E.fp c = ofK (addressOfIndex e) := by
  unfold Emit.bndOf at hb0
  rcases orOpt_eq_some hb0 with hb1 | hb1
  · obtain ⟨e, he, hc⟩ := h.bnd c n hb1
    exact ⟨e, he, wd_cellIs hc⟩
  rcases orOpt_eq_some hb1 with hb2 | hb2
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hb2
    exact ⟨e, Nat.lt_succ_self e, wd_cellIs (h.gpOf hE.pows he)⟩
  rcases orOpt_eq_some hb2 with hb3 | hb3
  · exact memBndOf_sound hmem h.loadsHold hb3
  rcases orOpt_eq_some hb3 with hb4 | hb
  · exact h.tabOf hE.pows hb4
  clear hb0 hb1 hb2 hb3
  cases hav : getF sc.avail c with
  | none => simp [hav] at hb
  | some i =>
    cases i with
    | xor x y z =>
      -- `1 + b·(1 + g^k)`, `b` boolean: `g^0` or `g^k`
      cases hz : Nat.beq z c
      · simp [hav, hz] at hb
      simp only [hav, hz, Bool.cond_true] at hb
      obtain rfl := Nat.eq_of_beq_eq_true hz
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨pc, hh⟩ := h.avail _ _ hav
      rw [wd_xor (pc := pc) hh]
      have key : ∀ {p q : ℕ}, holds sc p 1 = true → Emit.boolPowOf sc q = some k →
          ∃ e < Nat.succ k, wd E.L E.fp p + wd E.L E.fp q = ofK (addressOfIndex e) := by
        intro p q h1 hq
        rw [wd_one (h.one h1)]
        rcases h.boolPowOf hq with h0 | h0
        · exact ⟨0, by omega, by rw [h0, add_zero, gpow_zero', ofK_one]⟩
        · exact ⟨k, by omega, by rw [h0, ofK_add, ofK_one, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]⟩
      rcases orOpt_eq_some hk with hq | hq
      · obtain ⟨h1, hq⟩ := optIf_eq_some hq
        exact key h1 hq
      · obtain ⟨h1, hq⟩ := optIf_eq_some hq
        rw [add_comm]
        exact key h1 hq
    | mul x y z =>
      -- a product of two bounded cells
      cases fuel with
      | zero => simp [hav] at hb
      | succ f =>
        cases hz : Nat.beq z c
        · simp [hav, hz] at hb
        cases h₁ : Emit.bndOf E.X sc pc f x with
        | none => simp [hav, hz, h₁] at hb
        | some n₁ =>
          cases h₂ : Emit.bndOf E.X sc pc f y with
          | none => simp [hav, hz, h₁, h₂] at hb
          | some n₂ =>
            simp only [hav, hz, h₁, h₂, Bool.cond_true, Option.some.injEq] at hb
            subst hb
            obtain rfl := Nat.eq_of_beq_eq_true hz
            obtain ⟨e₁, he₁, hx'⟩ := ih f rfl h₁
            obtain ⟨e₂, he₂, hy'⟩ := ih f rfl h₂
            obtain ⟨pc, hh⟩ := h.avail _ _ hav
            refine ⟨e₁ + e₂, show e₁ + e₂ < n₁ + n₂ - 1 by omega, ?_⟩
            rw [wd_mul (pc := pc) hh, hx', hy', ofK_gpow_mul]
    | _ => simp [hav] at hb

/-- **A bound the scope gives holds** (`bndOf`). -/
theorem ScopeHolds.bndOf (hE : EnvOk E) {sc : Scope} (h : ScopeHolds E sc) {pc : ℕ}
    (hmem : MemIf E.L E.fp (memsAt E.X pc)) :
    ∀ (fuel : ℕ) {c n : ℕ}, Emit.bndOf E.X sc pc fuel c = some n → ∃ e < n, wd E.L E.fp c = ofK (addressOfIndex e)
  | 0, _, _, hb => h.bndOf_step hE hmem (fun _ h0 ↦ absurd h0 (Nat.succ_ne_zero _).symm) hb
  | f + 1, _, _, hb => h.bndOf_step hE hmem (fun f' hf ↦ by
      obtain rfl : f = f' := Nat.succ.inj hf
      exact h.bndOf hE hmem f) hb

/-- **The selector-bound test** at the scope (`selOk_sound`, `bndOf`): the function's bounds holding,
the selector is `g^e` below the arms' number. -/
theorem ScopeHolds.sel (hE : EnvOk E) {sc : Scope} (h : ScopeHolds E sc) (hpre : BndHolds E.L E.fp E.X.pre)
    {pc : ℕ} (hmem : MemIf E.L E.fp (memsAt E.X pc)) {xc n : ℕ} {w : List ℕ} (hs : selOk E.X sc pc xc n w = true) :
    ∃ e < n, CellIs E.L E.fp xc (.gp e) := by
  rcases Bool.or_eq_true_iff.mp hs with hs | hs
  swap
  · cases hb : Emit.bndOf E.X sc pc bndFuel xc with
    | none => simp [boundLe, hb] at hs
    | some m =>
      simp only [boundLe, hb, Nat.ble_eq] at hs
      obtain ⟨e, he, hw⟩ := h.bndOf hE hmem _ hb
      exact ⟨e, by omega, cellIs_of_wd hw⟩
  refine selOk_sound hE.le hE.pows hpre hmem (fun d p off hl ↦ ?_) (fun c a b d hc ↦ ?_) (fun c o k hc ↦ ?_) hs
  · unfold availLoad at hl
    split at hl
    · rename_i l hl'
      obtain ⟨q, hq, hqe⟩ := List.any_eq_true.mp hl
      simp only [Bool.and_eq_true, Nat.beq_eq] at hqe
      obtain ⟨pc, hh⟩ := h.loads d l hl' q hq
      rw [hqe.1, hqe.2] at hh
      exact load_deref hh
    · cases hl
  · obtain ⟨pc, hh⟩ := h.avail c _ hc
    exact wd_mul (pc := pc) hh
  · obtain ⟨pc, w, hw, hi⟩ := h.avail c _ hc
    refine ⟨fun e he ↦ ?_, fun k0 k1 hk ↦ ?_⟩
    · subst he; rw [wd_of hw]; exact hi
    · subst hk; rw [wd_of hw]; exact hi

theorem mem_entriesObl : ∀ (first : ℕ) (fs : List FnId) (t : List (ℕ × Imm)) (j : ℕ) (hj : j < fs.length),
    (first + j, Imm.entry fs[j]) ∈ entriesObl first fs t
  | _, [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | first, f :: fs, t, j, hj => by
    show (first + j, Imm.entry (f :: fs)[j]) ∈ entriesObl (first + 1) fs ((first, .entry f) :: t)
    cases j with
    | zero =>
      obtain ⟨u, hu⟩ := entriesObl_ext (first + 1) fs ((first, .entry f) :: t)
      rw [hu]
      simp
    | succ j =>
      have := mem_entriesObl (first + 1) fs ((first, .entry f) :: t) j (by simpa using hj)
      rwa [show first + 1 + j = first + (j + 1) by omega] at this

/-- **A dispatch's lowering, run** (`emitDispatch`): the selector `fp[xc] = g^j`, `j` below the
callees' number, the callee `fs[j]` its table slot names entered at the frame `pv` the dispatch set
up (`CallFrame`), returns to the join with `R j pv` (`hC`, its contract), the arguments' and returned cells' words those of the frame; the run at the state after. -/
theorem emitDispatch_sim (hE : EnvOk E) {xc : ℕ} {fs : List FnId} {first nfp jn en one tJ : ℕ}
    {args rets : List ℕ} {st fin : Emit.St} {k : ℕ} (hS : Sim E st k) (hch : st.chain = []) (hA : Agrees E fin)
    (hg : Grows (emitDispatch xc fs first nfp jn en one tJ args rets st) fin)
    (hsel : ∃ j < fs.length, CellIs E.L E.fp xc (.gp j))
    {R : ℕ → K → Prop}
    (hC : ∀ j (hj : j < fs.length) e, entryOf E.X fs[j] = some e → CellIs E.L E.fp xc (.gp j) → ∀ pv k1, k1 < E.Kb →
      CallFrame E nfp args false pv → SafeReached guestProgram E.L E.free k1 ⟨addressOfIndex e, pv⟩ →
      ∃ k2 < k1, ∃ r, retRegs E.L pv = some r ∧ R j pv ∧ SafeReached guestProgram E.L E.free k2 r) :
    ∃ k', Sim E (emitDispatch xc fs first nfp jn en one tJ args rets st) k' ∧
      (emitDispatch xc fs first nfp jn en one tJ args rets st).chain = [] ∧
      ∃ j, j < fs.length ∧ wd E.L E.fp xc = ofK (addressOfIndex j) ∧ ∃ pv, R j pv ∧
        args.map (wd E.L E.fp) = frameWords E.L pv 2 args.length ∧
        rets.map (wd E.L E.fp) = frameWords E.L pv (2 + args.length) rets.length := by
  unfold emitDispatch at hg ⊢
  dsimp only at hg ⊢
  generalize hd0 : need (holds st.sc one 1) 70 st = d0 at hg ⊢
  generalize hd1 : freshW nfp d0 = d1 at hg ⊢
  generalize hd2 : derefsFrom nfp 2 args d1 = d2 at hg ⊢
  generalize hd3 : put (.deref nfp 1 0 .fp) d2 = d3 at hg ⊢
  generalize hd4 : put (.set jn (.pc tJ)) d3 = d4 at hg ⊢
  generalize hd5 : put (.deref nfp 0 jn .cell) d4 = d5 at hg ⊢
  generalize hd6 : put (.slot xc first en) d5 = d6 at hg ⊢
  generalize hd7 : put (.jump one en nfp) d6 = d7 at hg ⊢
  generalize hd8 : need (Nat.beq d7.pc tJ) 71 d7 = d8 at hg ⊢
  generalize hd9 : { d8 with tbl := entriesObl first fs d8.tbl } = d9 at hg ⊢
  have g9 : Grows d9 fin := (grows_derefsFrom nfp (Nat.add 2 args.length) rets d9).trans hg
  have g8 : Grows d8 fin := (hd9 ▸ grows_tbl d8 _ (entriesObl_ext first fs d8.tbl)).trans g9
  have g7 : Grows d7 fin := (grows_need _ 71 d7).trans (hd8 ▸ g8)
  have g6 : Grows d6 fin := (grows_put (.jump one en nfp) d6).trans (hd7 ▸ g7)
  have g5 : Grows d5 fin := (grows_put (.slot xc first en) d5).trans (hd6 ▸ g6)
  have g4 : Grows d4 fin := (grows_put (.deref nfp 0 jn .cell) d4).trans (hd5 ▸ g5)
  have g3 : Grows d3 fin := (grows_put (.set jn (.pc tJ)) d3).trans (hd4 ▸ g4)
  have g2 : Grows d2 fin := (grows_put (.deref nfp 1 0 .fp) d2).trans (hd3 ▸ g3)
  have g1 : Grows d1 fin := (grows_derefsFrom nfp 2 args d1).trans (hd2 ▸ g2)
  have g0 : Grows d0 fin := (keeps_freshW nfp d0).grows.trans (hd1 ▸ g1)
  have hone := need_true hA (hd0 ▸ g0)
  rw [need_eq hone] at hd0
  subst hd0
  have hone' := hS.scope.one hone
  have hc1 : d1.chain = [] := by rw [← hd1, (keeps_freshW nfp st).2.2.2]; exact hch
  have hS1 : Sim E d1 k := hd1 ▸ hS.keeps (keeps_freshW nfp st) (keeps_sc_freshW nfp st)
  obtain ⟨k2, hk2, hS2, hc2, hst⟩ := derefsFrom_sim hE nfp 2 args hS1 hc1 hA (hd2 ▸ g2)
  rw [hd2] at hS2 hc2
  obtain ⟨k3, rfl, hfp, hS3⟩ := sim_put hE rfl hA (hd3 ▸ g3) hS2 hc2
  have hc3 : d3.chain = [] := by rw [← hd3, put_chain]; exact hc2
  rw [hd3] at hS3
  obtain ⟨k4, rfl, ⟨wj, hjn, hwj⟩, hS4⟩ := sim_put hE rfl hA (hd4 ▸ g4) hS3 hc3
  have hc4 : d4.chain = [] := by rw [← hd4, put_chain]; exact hc3
  rw [hd4] at hS4
  obtain ⟨k5, rfl, hrp, hS5⟩ := sim_put hE rfl hA (hd5 ▸ g5) hS4 hc4
  have hc5 : d5.chain = [] := by rw [← hd5, put_chain]; exact hc4
  rw [hd5] at hS5
  obtain ⟨k6, rfl, hsl, hS6⟩ := sim_put hE rfl hA (hd6 ▸ g6) hS5 hc5
  have hc6 : d6.chain = [] := by rw [← hd6, put_chain]; exact hc5
  rw [hd6] at hS6
  -- the callee frame and its return registers: the join
  obtain ⟨p, v0, hp, hpK, hv0, h0⟩ := deref_cell (hrp : Guest.Holds E.L E.free _ E.fp (.deref nfp 0 jn .cell))
  obtain ⟨p', v1, hp', -, -, h1⟩ := hfp
  rw [Option.some.inj (hp'.symm.trans hp), derefSource_fp] at h1
  obtain rfl := Option.some.inj (hv0.symm.trans hjn)
  simp only [ImmIs] at hwj
  subst hwj
  have hret : retRegs E.L (p.limb 0) = some ⟨addressOfIndex (E.X.entry + tJ), E.fp⟩ := retRegs_of_ofK h0 h1
  -- the slot the selector picks
  obtain ⟨j, hj, hxj⟩ := hsel
  have hxj0 := hxj
  obtain ⟨q, ve, hq, -, hve, hslot⟩ := deref_cell (hsl : Guest.Holds E.L E.free _ E.fp (.deref xc (E.X.tblBase + first) en .cell))
  unfold CellIs at hxj
  obtain rfl := Option.some.inj (hq.symm.trans hxj)
  simp only [Sym.val, limb_ofK0] at hslot
  have hmem : (first + j, Imm.entry fs[j]) ∈ fin.tbl := by
    obtain ⟨-, -, -, t, ht⟩ := g9
    rw [ht, ← hd9]
    exact List.mem_append_right _ (mem_entriesObl first fs d8.tbl j hj)
  obtain ⟨pc, hpc, hrd⟩ := hA.2 _ hmem
  have hadr : addressOfIndex j * addressOfIndex (E.X.tblBase + first) = addressOfIndex (E.X.tblBase + (first + j)) := by
    rw [addressOfIndex, addressOfIndex, addressOfIndex, ← pow_add]
    congr 1
    omega
  rw [hadr, hrd] at hslot
  obtain rfl := Option.some.inj hslot
  -- the jump into the callee, back at the join
  have hw := code_jump hS6 hA (hd7 ▸ g7)
  unfold CellIs at hone'
  obtain ⟨k1, d, f', rfl, -, hd, hf', hdK, hfK, hs⟩ := step_taken (free := E.free) hE.fetch hw hone' (gp_ne_zero 0 E.fp) (hS6.safe hc6)
  obtain rfl := Option.some.inj (hd.symm.trans hve)
  obtain rfl := Option.some.inj (hf'.symm.trans hp)
  simp only [limb_ofK0] at hs
  have hframe : CallFrame E nfp args false (f'.limb 0) := callFrame_of hp hpK hst (fun h ↦ absurd h (by simp))
  obtain ⟨k2', hk2', r, hr, hQ, hs2⟩ := hC j hj pc hpc hxj0 (f'.limb 0) k1 (by have := hS6.le; omega) hframe hs
  rw [hret] at hr
  obtain rfl := Option.some.inj hr
  have hj' : ∃ pc, ESem E pc (.jump one en nfp) := ⟨0, _, _, _, hone', hd, hf', isInK_ofK _, hdK, hfK⟩
  have h7 := need_true hA (hd8 ▸ g8)
  have hd7pc : d7.pc = tJ := Nat.eq_of_beq_eq_true h7
  have hS7 : Sim E d7 k2' := hd7 ▸ hS6.put_at hc6 hj' (by have := hS6.le; omega) (by
    have : E.X.entry + d6.pc + 1 = E.X.entry + tJ := by rw [← hd7pc, ← hd7, put_pc]; omega
    rw [this]; exact hs2)
  have hc7 : d7.chain = [] := by rw [← hd7, put_chain]; exact hc6
  rw [need_eq h7] at hd8
  subst hd8
  have hS9 : Sim E d9 k2' := hd9 ▸ ⟨hS7.le, hS7.run, hS7.scope, hS7.pc⟩
  have hc9 : d9.chain = [] := by rw [← hd9]; exact hc7
  obtain ⟨k9, -, hS10, hc10, hld⟩ := derefsFrom_sim hE nfp (Nat.add 2 args.length) rets hS9 hc9 hA hg
  refine ⟨k9, hS10, hc10, j, hj, by rw [wd_of hq]; rfl, f'.limb 0, hQ, words_of_reads fun i hi ↦ hframe.stored i hi, ?_⟩
  refine words_eq fun i hi ↦ ?_
  obtain ⟨pc', hh⟩ := hld i hi
  obtain ⟨p'', v, hp'', -, hv, h4⟩ := deref_cell hh
  obtain rfl := Option.some.inj (hp''.symm.trans hp)
  exact ⟨v, hv, h4⟩

/-- **A dispatch's claim**: the selector-bound test (73) read with the function's bounds, each
callee's contract given (`CalleeOk`), none a loop callee. -/
theorem stmtSim_dispatch (hE : EnvOk E) {Kn : Prop} (hpre : Kn → BndHolds E.L E.fp E.X.pre)
    (hmem : Kn → ∀ pc < E.code.length, MemIf E.L E.fp (memsAt E.X pc)) {x : Core.V}
    {fs : List FnId} {args rets : List Core.V}
    (hcal : ∀ j (hj : j < fs.length), CalleeOk E Kn fs[j] args.length rets.length) :
    StmtSim E Kn (.dispatch x fs args rets) := by
  intro st k hKn hS hA N hN
  obtain ⟨hSc, hch⟩ := chainOk_sim (fun _ _ h ↦ Core.Stmt.noConfusion h) hS hA (grows_emitS _ _ _ _ _ _)
  simp only [Env.S] at hA hN
  generalize chainOk (.dispatch x fs args rets) st = st' at hSc hch hA hN
  revert hA hN
  simp only [emitS]
  generalize hp : Emit.pop st' = p
  obtain ⟨s, st0⟩ := p
  dsimp only
  have hS0 : Sim E st0 k := by have := sim_pop hSc; rw [hp] at this; exact this
  have hc0 : st0.chain = [] := by have := (keeps_pop st').2.2.2; rw [hp] at this; exact this.trans hch
  have hpl0 : ∀ (fin : Emit.St), Agrees E fin → Grows (plumbsS E.X s.pre st0) fin →
      ∃ k' ≤ k, Sim E (plumbsS E.X s.pre st0) k' ∧ (plumbsS E.X s.pre st0).chain = [] :=
    fun _ ha hg ↦ sim_plumbsS hE s.pre hS0 hc0 ha hg
  generalize plumbsS E.X s.pre st0 = st1 at hpl0
  cases hc : s.cells with
  | nil => intro hA; exact (push_fail_absurd hA).elim
  | cons nfp cs =>
  cases cs with
  | nil => intro hA; exact (push_fail_absurd hA).elim
  | cons jn cs1 =>
  cases cs1 with
  | nil => intro hA; exact (push_fail_absurd hA).elim
  | cons en cs2 =>
  cases cs2 with
  | nil => intro hA; exact (push_fail_absurd hA).elim
  | cons one cs3 =>
  cases ht : s.tgts with
  | nil => intro hA; exact (push_fail_absurd hA).elim
  | cons tJ ts =>
    dsimp only
    intro hA hN
    obtain ⟨k1, -, hS1, hc1⟩ := hpl0 _ hA ((grows_need _ 73 st1).trans (grows_emitDispatch _ _ _ _ _ _ _ _ _ _ _))
    have hs := need_true hA (grows_emitDispatch _ _ _ _ _ _ _ _ _ _ _)
    rw [need_eq hs] at hA hN
    have hpc := pc_lt_emitDispatch hA (Grows.refl _) hS1.pc
    simp only [Bool.and_eq_true] at hs
    have hsel := hS1.scope.sel hE (hpre hKn) (hmem hKn _ hpc) hs.1.1
    obtain ⟨k', hSf, -, j, hj, hxj, pv, hR, ha, hr⟩ := emitDispatch_sim (R := fun j pv ↦ ∀ hj : j < fs.length,
        E.CR fs[j] (frameWords E.L pv 2 args.length) (frameWords E.L pv (2 + args.length) rets.length))
      hE hS1 hc1 hA (Grows.refl _) hsel fun j hj e he hxj pv k1 hk1 hf hs1 ↦ by
        obtain ⟨P, Q, hspec, hrel, hpre'⟩ := hcal j hj
        have hsj := semDispOk_get hs.2 j hj
        rw [Nat.zero_add] at hsj
        obtain ⟨k2, hk2, r, hr, hQ, hs2⟩ :=
          hspec e he pv k1 hk1 (hpre' st1.sc st1.pc none _ nfp _ false pv hKn hS1.scope hpc hsj
            (fun c hc ↦ by cases hc)
            (fun p hp ↦ by simp only [Option.mem_def, Option.some.injEq] at hp; subst hp; exact hxj)
            (cellsOf_length _ _) (fun hl ↦ by
            have := List.all_eq_true.mp hs.1.2 _ (List.getElem_mem hj)
            simp only [hl, Bool.not_true, Bool.false_eq_true] at this) hf) hs1
        exact ⟨k2, hk2, r, hr, fun _ ↦ (hrel pv hQ).1, hs2⟩
    refine ⟨⟨j, hj, hxj, ?_⟩, hN k' hSf⟩
    rw [map_σ, map_σ, ha, hr, cellsOf_length, cellsOf_length]
    exact hR hj

/-- **`main`'s return**: it hands its words to `kret`, which the final assembly gives from `retOk`
(no words, none returned); its run is not needed. -/
theorem stmtSim_ret_main {Kn : Prop} {vs : List Core.V} (hk : E.kret (vs.map E.σ)) : StmtSim E Kn (.ret vs) :=
  fun _ _ _ _ _ _ _ ↦ hk

end

end LeanVM.Guest.EmitFacts
