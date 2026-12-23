module

public import ProverX64V3Clmul.Runtime.DispKit.Drain

/-!
# Inline pool dispatches: the ends' walks (x86-64)

The walks that end at the dispatch's end (`DispSite.done`) clear `IN_TASK` and leave the site's
`outRegs`. Their states hold region `0` the frame (RSP its `16`) and region `1` `IN_TASK`, aliased
by the frame word at `DispSite.itO` where it holds the address (`itOk`, `itH`) and by registers
that hold it (`DispSite.itRegs` when no frame word does). A leaf passes `endOk` when it is at
`done`, `IN_TASK` cleared, writes only in its regions `wr` (region `0` not among them), and each of
`outRegs` names its value (`denotes`): a register the walk's start knows (`kn`), a frame slot of
`sl`, a frame word off the slots (the head's), an address in the frame, a value the walk computes
from such frame words (`DVal.sym`, `frameSym`).

- `denotes_eval`: a value `denotes` names has the `DVal`'s value;
- `end_leaf`: a leaf that passes `endOk` gives the end's registers and memory.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (PubOff JoinAt keepsOff keepsOff_none wroteAt wroteAt_get)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten)

@[expose] public section

/-- The head's frame word at `o` at a walk's start: a slot of `sl` with that value, or a frame
word off the slots. -/
def wordOk (K : DispSite) (sl : List (Nat × Nat × DVal)) (o : Nat) : Bool :=
  decide ((o, 8, DVal.word o) ∈ sl) || frameFree K o 8

/-- **A value names a `DVal`** but `.sym`, at a walk's start: a register the start knows to hold it
(`kn`), a frame slot of `sl`, a frame word off the slots (`.word`), an address in the frame
(`.lea`), a register kept from the head plus the head's frame word (`.addW`, either order). -/
def denotes0 (K : DispSite) (kn : Reg64 → DVal → Bool) (sl : List (Nat × Nat × DVal)) :
    Sym → DVal → Bool
  | .reg x, v => kn x v
  | .load 0 o 8, v => decide ((o, 8, v) ∈ sl) || (decide (v = .word o) && frameFree K o 8)
  | .ptr 0 o, v => decide (0 ≤ o ∧ v = .lea o.toNat)
  | .bin .add .W64 (.load 0 o 8) (.reg x), .addW r o' =>
    decide (o = o') && kn x (.kept r) && wordOk K sl o
  | .bin .add .W64 (.reg x) (.load 0 o 8), .addW r o' =>
    decide (o = o') && kn x (.kept r) && wordOk K sl o
  | _, _ => false

/-- **A value names a `DVal.sym t`**: the value is `t` itself, over the head's frame words that
hold at the walk's start (`frameSym` with `wordOk`). -/
def denSym (K : DispSite) (sl : List (Nat × Nat × DVal)) : Sym → DVal → Bool
  | s, .sym t => decide (s = t) && frameSym (wordOk K sl) t
  | _, _ => false

/-- **A value names a `DVal`**, at a walk's start: `denotes0` or `denSym`. -/
def denotes (K : DispSite) (kn : Reg64 → DVal → Bool) (sl : List (Nat × Nat × DVal)) (s : Sym)
    (v : DVal) : Bool :=
  denotes0 K kn sl s v || denSym K sl s v

/-- `IN_TASK`'s frame word holds its address from the head on: with no `itRegs`, one of the head's
slots, or a frame word off the slots that is no head's slot (the head's cut holds it,
`AtHeadK.itW`). The clear's walk aliases it then (`clrS`). -/
def itH (K : DispSite) : Bool :=
  decide (K.itRegs = []) && (decide ((K.itO, 8, DVal.it) ∈ K.hslots) ||
    (frameFree K K.itO 8 && decide ((K.itO, 8, DVal.it) ∉ K.hslots)))

/-- The registers `drain`'s return knows: the site's `callRegs` among the kept `kr`. -/
def knDrain (K : DispSite) (kr : List Reg64) (x : Reg64) (v : DVal) : Bool :=
  K.callRegs.any (fun q ↦ decide (q.1 = x) && decide (q.2 = v)) && kr.any fun y ↦ decide (y = x)

/-- `IN_TASK`'s address at the join. With no `itRegs`, its frame word: one of the slots (a head's
slot or one the lock's walk writes, `DispSite.lslots`), or a frame word off the slots that is no
head's slot (the head's cut holds it, `AtHeadK.itW`). Else the registers `itRegs`, which `drain`'s
return knows to hold it (`knDrain`: `callRegs` with `.it`, kept `kr`). -/
def itOk (K : DispSite) (kr : List Reg64) : Bool :=
  match K.itRegs with
  | [] => decide ((K.itO, 8, DVal.it) ∈ K.slots) ||
    (frameFree K K.itO 8 && decide ((K.itO, 8, DVal.it) ∉ K.hslots))
  | r :: l => (r :: l).all fun x ↦ knDrain K kr x .it

/-- **A leaf at the dispatch's end**: at `done`, RSP region `0`'s `16`, `IN_TASK` cleared, writes in
`1 :: wr` only (region `0` unwritten), `outRegs` named. -/
def endOk (K : DispSite) (kn : Reg64 → DVal → Bool) (sl : List (Nat × Nat × DVal))
    (wr : List Nat) (S : SState) (stop : Stop) : Bool :=
  decide (stop = .at K.done) && decide (S.reg .rsp = some (.ptr 0 16)) &&
    wroteAt 1 0 1 (.lit 0) S.mem && writesIn (1 :: wr) S && decide (0 ∉ wr) &&
    K.outRegs.all fun r ↦ match S.reg r.1 with
      | some s => denotes K kn sl s r.2
      | none => false

end

/-! ## Values -/

public section

theorem allOf_of_forall {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ x ∈ l, P x) → AllOf P l
  | [], _ => trivial
  | _ :: _, h => ⟨h _ List.mem_cons_self, allOf_of_forall fun x hx ↦ h x (List.mem_cons_of_mem _ hx)⟩

variable [Host] {c : DispCtx} {K : DispSite} {d0 : MachineData}

/-- **The head's frame word** at a walk's start (`wordOk`), in an environment as `denotes_eval`'s. -/
theorem wordOk_eval {env : Env} (hb0 : env.base 0 = c.base) {sl : List (Nat × Nat × DVal)}
    (hsl' : ∀ s ∈ sl, s.2.1 = 8 → WordAt env.mem0 (c.base + BitVec.ofNat 64 s.1) 8 (s.2.2.eval c d0).toNat)
    (hfr : ∀ o, frameFree K o 8 = true → ∀ i < 8,
      env.mem0.get? (c.base + BitVec.ofNat 64 (o + i)) = d0.dmem.get? (c.base + BitVec.ofNat 64 (o + i)))
    {o : Nat} (h : wordOk K sl o = true) :
    env.load 0 o 8 = BitVec.ofNat 64 (wordOf d0.dmem (c.base + BitVec.ofNat 64 o) 8) := by
  simp only [wordOk, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | hf
  · have hw := hsl' _ h rfl
    rw [ProverX64V3Clmul.Trace.eval_load (v := ((DVal.word o).eval c d0).toNat) (by rw [hb0]; exact hw),
      ProverX64V3Clmul.Trace.ofNat_toNat']
    rfl
  · rw [ProverX64V3Clmul.Trace.load_eq_wordOf', hb0]
    congr 1
    exact wordOf_congr fun i hi ↦ by rw [add_add_ofNat]; exact hfr o hf i hi

/-- **What `denotes0` names**: in an environment whose region `0` is the frame, whose known
registers hold their values, whose slots of `sl` hold theirs and whose frame words off the slots
are the head's. -/
theorem denotes0_eval {env : Env}
    (hb0 : env.base 0 = c.base) {kn : Reg64 → DVal → Bool}
    (hkn : ∀ x v, kn x v = true → env.regs x = v.eval c d0) {sl : List (Nat × Nat × DVal)}
    (hsl' : ∀ s ∈ sl, s.2.1 = 8 → WordAt env.mem0 (c.base + BitVec.ofNat 64 s.1) 8 (s.2.2.eval c d0).toNat)
    (hfr : ∀ o, frameFree K o 8 = true → ∀ i < 8,
      env.mem0.get? (c.base + BitVec.ofNat 64 (o + i)) = d0.dmem.get? (c.base + BitVec.ofNat 64 (o + i)))
    {s : Sym} {v : DVal} (h : denotes0 K kn sl s v = true) : s.eval env = v.eval c d0 := by
  match s, h with
  | .reg x, h => exact hkn x v h
  | .load 0 o 8, h =>
    simp only [denotes0, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    show env.load 0 o 8 = _
    rcases h with h | ⟨rfl, hf⟩
    · have hw := hsl' _ h rfl
      rw [ProverX64V3Clmul.Trace.eval_load (v := (v.eval c d0).toNat) (by rw [hb0]; exact hw),
        ProverX64V3Clmul.Trace.ofNat_toNat']
    · rw [ProverX64V3Clmul.Trace.load_eq_wordOf', hb0]
      show _ = BitVec.ofNat 64 (wordOf d0.dmem (c.base + BitVec.ofNat 64 o) 8)
      congr 1
      exact wordOf_congr fun i hi ↦ by rw [add_add_ofNat]; exact hfr o hf i hi
  | .ptr 0 o, h =>
    simp only [denotes0, decide_eq_true_eq] at h
    obtain ⟨h0, rfl⟩ := h
    show env.base 0 + BitVec.ofInt 64 o = c.base + BitVec.ofNat 64 o.toNat
    rw [hb0, ← BitVec.ofInt_natCast, Int.toNat_of_nonneg h0]
  | .bin .add .W64 (.load 0 o 8) (.reg x), h =>
    cases v with
    | addW r o' =>
      simp only [denotes0, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, hx⟩, hw⟩ := h
      show BinOp.apply .add .W64 (env.load 0 o 8) (env.regs x) = _
      rw [ProverX64V3Clmul.Trace.add_apply, wordOk_eval hb0 hsl' hfr hw, hkn x _ hx,
        BitVec.add_comm]
      rfl
    | _ => simp only [denotes0, Bool.false_eq_true] at h
  | .bin .add .W64 (.reg x) (.load 0 o 8), h =>
    cases v with
    | addW r o' =>
      simp only [denotes0, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, hx⟩, hw⟩ := h
      show BinOp.apply .add .W64 (env.regs x) (env.load 0 o 8) = _
      rw [ProverX64V3Clmul.Trace.add_apply, wordOk_eval hb0 hsl' hfr hw, hkn x _ hx]
      rfl
    | _ => simp only [denotes0, Bool.false_eq_true] at h

/-- **What `denotes` names**, in an environment as `denotes0_eval`'s. -/
theorem denotes_eval {env : Env}
    (hb0 : env.base 0 = c.base) {kn : Reg64 → DVal → Bool}
    (hkn : ∀ x v, kn x v = true → env.regs x = v.eval c d0) {sl : List (Nat × Nat × DVal)}
    (hsl' : ∀ s ∈ sl, s.2.1 = 8 → WordAt env.mem0 (c.base + BitVec.ofNat 64 s.1) 8 (s.2.2.eval c d0).toNat)
    (hfr : ∀ o, frameFree K o 8 = true → ∀ i < 8,
      env.mem0.get? (c.base + BitVec.ofNat 64 (o + i)) = d0.dmem.get? (c.base + BitVec.ofNat 64 (o + i)))
    {s : Sym} {v : DVal} (h : denotes K kn sl s v = true) : s.eval env = v.eval c d0 := by
  unfold denotes at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact denotes0_eval hb0 hkn hsl' hfr h
  cases v with
  | sym t =>
    simp only [denSym, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hst, ht⟩ := h
    subst hst
    exact frameSym_eval (fun o ho ↦ (wordOk_eval hb0 hsl' hfr ho).trans (DVal.env_load o).symm) _ ht
  | _ => simp only [denSym, Bool.false_eq_true] at h

end

/-! ## The ends' leaves -/

public section

variable [Host] {c : DispCtx} {K : DispSite} {k : Nat} {d0 : MachineData}

/-- **A leaf at the dispatch's end**: from a state whose first two regions are the frame
and `IN_TASK`, a leaf that passes `endOk` is at `done` with RSP region `0`'s `16`, `IN_TASK` `0`,
the frame and memory off `IN_TASK` and the regions `wr` unchanged, `outRegs` the named values. -/
theorem end_leaf {env : Env} (hwf : env.WFRo)
    (hb0 : env.regions[0]? = some (c.base, K.fsz)) (hb1 : env.regions[1]? = some (c.X.it, 1))
    {kn : Reg64 → DVal → Bool} (hkn : ∀ x v, kn x v = true → env.regs x = v.eval c d0)
    {sl : List (Nat × Nat × DVal)}
    (hsl' : ∀ s ∈ sl, s.2.1 = 8 → WordAt env.mem0 (c.base + BitVec.ofNat 64 s.1) 8 (s.2.2.eval c d0).toNat)
    (hfr : ∀ o, frameFree K o 8 = true → ∀ i < 8,
      env.mem0.get? (c.base + BitVec.ofNat 64 (o + i)) = d0.dmem.get? (c.base + BitVec.ofNat 64 (o + i)))
    {wr : List Nat} {S : SState} {stop : Stop} (hok : endOk K kn sl wr S stop = true)
    {st : MachineState} (hm : Match env S st.data) (hpc : stop.Ok env k st) :
    st.pc = Host.addrOf (k + K.done) ∧ rspOf st.data = c.base + 16#64 ∧
      st.data.dmem.get? c.X.it = some 0 ∧
      (∀ q, q ≠ c.X.it → (∀ r ∈ wr, ∀ b sz, env.regions[r]? = some (b, sz) → ¬ InRange b sz q) →
        st.data.dmem.get? q = env.mem0.get? q) ∧
      ∀ r ∈ K.outRegs, reg st.data r.1 = r.2.eval c d0 := by
  simp only [endOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hstop, hrsp⟩, hit⟩, hwi⟩, hw0⟩, hout⟩ := hok
  subst hstop
  have hbase0 : env.base 0 = c.base := Env.base_eq hb0
  refine ⟨hpc, (hm.regs .rsp _ hrsp).trans (by
      show env.base 0 + BitVec.ofInt 64 16 = c.base + 16#64
      rw [hbase0]; rfl), ?_, fun q hq hw ↦ ?_, fun r hr ↦ ?_⟩
  · have := hm.bytesAt_write hb1 (o := 0) (n := 1) (by decide) (wroteAt_get hit) 0 (by simp)
    simp only [BitVec.add_zero] at this
    rw [this, List.getElem_map, List.getElem_range]
    show some (Sym.byteOf (BitVec.ofNat 64 0) 0) = some 0
    decide
  · refine get?_of_unwritten hm hwf hwi fun r hr b sz hb hin ↦ ?_
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [hb1] at hb; cases hb; exact hq (ProverX64V3Clmul.Runtime.eq_of_inRange_one hin)
    · exact hw r hr b sz hb hin
  · have := hout r hr
    cases hs : S.reg r.1 with
    | none => rw [hs] at this; cases this
    | some s =>
      rw [hs] at this
      exact (hm.regs _ _ hs).trans (denotes_eval hbase0 hkn hsl' hfr this)

end

end ProverX64V3Clmul.DispKit
