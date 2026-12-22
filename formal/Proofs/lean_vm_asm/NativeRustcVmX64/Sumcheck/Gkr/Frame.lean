module

public import NativeRustcVmX64.Sumcheck.Gkr.Exec
public import NativeRustcVmX64.Sumcheck.Loop
public meta import NativeRustcVmX64.Sumcheck.Gkr.Exec

/-! The frame and loop state for GKR and layer sumcheck. -/

namespace NativeRustcVmX64.Sumcheck.Point

open NativeRustcX64 hiding Mapped Apart NoWrap InRange SameOutside
open NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Sumcheck
open NativeRustcVm (EWAt EWsAt WordAt Mapped Apart NoWrap InRange SameOutside)

@[expose] public section

abbrev F : Nat := 256
abbrev N : Nat := sumcheckGkrStack
abbrev f (m0 : MachineData) := stackBelow m0 F
abbrev ap (m0 : MachineData) := rspOf m0 + 8#64
abbrev t (m0 : MachineData) := reg m0 .rsi
abbrev out (m0 : MachineData) := reg m0 .rdi
abbrev p (v : Variant) (m0 : MachineData) := reg m0 (pointR v)
abbrev sl (v : Variant) (m0 : MachineData) := v.choose (stackArg m0 0) (reg m0 .r9)
abbrev count (v : Variant) (m0 : MachineData) := v.choose (reg m0 .rcx).toNat 3
abbrev roundsArg (v : Variant) : Nat := v.choose 1 0

/-- The two ABI contracts, with the differences in register roles separated from the geometry. -/
structure Input [Labels] (v : Variant) (a : NativeRustcVm.Region) (s : TState) (x : EW) (pt : Array EW)
    (n : Nat) (m0 : MachineData) : Prop where
  g : Geo a s x m0 (t m0) (out m0) (sl v m0) (count v m0) n N F slots 208
  args : ArgsOk m0 (argN v)
  nEq : (stackArg m0 (roundsArg v)).toNat = n
  len : (reg m0 (lenR v)).toNat = pt.size
  point : EWsAt m0.dmem (p v m0) pt.toList
  pNoWrap : NoWrap (p v m0) (24 * pt.size)
  pStack : Apart (p v m0) (24 * pt.size) (stackBelow m0 N) (N + 8)
  pT : Apart (p v m0) (24 * pt.size) (t m0) tstateBytes
  pSl : Apart (p v m0) (24 * pt.size) (sl v m0) (24 * n)
  pClaim : Apart (p v m0) (24 * pt.size) (cp m0) 24
  claimArgs : Apart (cp m0) 24 (ap m0) (8 * argN v)
  gkrArgs : v = .gkr → Apart (t m0) tstateBytes (ap m0) (8 * argN v) ∧
    Apart (sl v m0) (24 * n) (ap m0) (8 * argN v)

abbrev Fr [Labels] (v : Variant) (m0 : MachineData) (n o : Nat) (m : MachineData) :=
  SF m0 (t m0) (sl v m0) n N F slots o m

/-- The saved words below the equality and message buffers. -/
structure Words (v : Variant) (m0 : MachineData) (n : Nat) (d : Mem 64) : Prop where
  out : WordAt d (off (f m0) 8) (UInt64.ofBitVec (out m0))
  t : WordAt d (off (f m0) 16) (UInt64.ofBitVec (t m0))
  point : WordAt d (off (f m0) (pointO v)) (UInt64.ofBitVec (p v m0))
  len : WordAt d (off (f m0) 48) (UInt64.ofBitVec (reg m0 (lenR v)))
  extra : WordAt d (off (f m0) (v.choose 24 40)) (UInt64.ofBitVec (reg m0 (v.choose .rcx .r9)))
  limit : WordAt d (off (f m0) (endO v)) (UInt64.ofNat (24 * n))

structure Regs (v : Variant) (m0 : MachineData) (i : Nat) (m : MachineData) : Prop where
  opt : reg m .rbx = off (f m0) 56
  msg : reg m (msgR v) = off (f m0) 88
  claim : reg m (claimR v) = cp m0
  index : reg m (indexR v) = BitVec.ofNat 64 i
  offset : reg m (offsetR v) = BitVec.ofNat 64 (24 * i)

abbrev Run (v : Variant) (a : NativeRustcVm.Region) (s : TState) (x : EW) (pt : Array EW)
    (m0 : MachineData) (d : Mem 64) (i : Nat) (c : EW) :=
  Rounds d (t m0) a (sl v m0) x (count v m0) (fun j ↦ pt[j]?) s i c

structure Inv [Labels] (v : Variant) (a : NativeRustcVm.Region) (s : TState) (x : EW) (pt : Array EW)
    (n : Nat) (m0 : MachineData) (i : Nat) (m : MachineData) : Prop where
  fr : Fr v m0 n 8 m
  lt : i < n
  words : Words v m0 n m.dmem
  regs : Regs v m0 i m
  run : ∃ c, EWAt m.dmem (cp m0) c ∧ Run v a s x pt m0 m.dmem i c

abbrev Result (v : Variant) (s : TState) (x : EW) (pt : Array EW)
    (n : Nat) (m0 : MachineData) := (sumcheckFn x (count v m0) (pt[·]?) n).run s

/-- Either exit has saved the output address; the successful one also reads the claim. -/
structure Done [Labels] (v : Variant) (a : NativeRustcVm.Region) (s : TState) (x : EW) (pt : Array EW)
    (n : Nat) (m0 : MachineData) (m : MachineData) : Prop where
  fr : Fr v m0 n 8 m
  out : WordAt m.dmem (off (f m0) 8) (UInt64.ofBitVec (out m0))
  claim : reg m (claimR v) = cp m0
  run : ∃ c, EWAt m.dmem (cp m0) c ∧ Run v a s x pt m0 m.dmem n c

abbrev Post (v : Variant) (a : NativeRustcVm.Region) (s : TState) (x : EW) (pt : Array EW) (n : Nat)
    (m0 m : MachineData) : Prop :=
  SumcheckOut m.dmem (t m0) a (out m0) (sl v m0) (Result v s x pt n m0) ∧
    SameOutside m0.dmem m.dmem (fun q ↦ InRange (out m0) 32 q ∨ InRange (sl v m0) (24 * n) q ∨
      InRange (t m0) tstateBytes q ∨ InRange (cp m0) 24 q ∨ InRange (stackBelow m0 N) N q) ∧ Saved m0 m

abbrev Goal [Host] (v : Variant) (a : NativeRustcVm.Region) (s : TState) (x : EW) (pt : Array EW) (n : Nat)
    (m0 : MachineData) (st : MachineState) :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Post v a s x pt n m0 st.data

abbrev envB (v : Variant) (m0 m : MachineData) (ret : BitVec 64) : Env :=
  frameEnv m0 m F [(ap m0, 8 * argN v)] (fun _ ↦ 0) ret
abbrev envX (m0 m : MachineData) (addr : BitVec 64) (sz : Nat) (ret : BitVec 64) : Env :=
  frameEnv m0 m F [(addr, sz)] (fun _ ↦ 0) ret
abbrev envOut (m0 m : MachineData) : Env :=
  frameEnv m0 m F [(out m0, 32), (cp m0, 24)] (fun _ ↦ 0) 0

end

public section

variable [Labels] {v : Variant} {a : NativeRustcVm.Region} {s : TState} {x : EW} {pt : Array EW}
  {n : Nat} {m0 m m' : MachineData} {i : Nat} {ret : BitVec 64}

omit [Labels] in
lemma slots_le : ∀ p ∈ slots, p.1 + 8 ≤ F := by native_decide
omit [Labels] in
lemma slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by native_decide
omit [Labels] in
lemma slots_shape : ∀ p ∈ slots, 208 ≤ p.1 ∧ p.1 + 8 ≤ F := by native_decide
omit [Labels] in
lemma argN_pos (v : Variant) : 0 < argN v := by cases v <;> native_decide
omit [Labels] in
lemma roundsArg_lt (v : Variant) : roundsArg v < argN v := by cases v <;> native_decide
omit [Labels] in
lemma stable_cs {r : Reg64} (hr : r ∈ stable v) : calleeSaved r = true := by
  cases v <;> exact (by decide : ∀ r ∈ stable _, calleeSaved r = true) r hr

omit [Labels] in
lemma frame_arg (m0 : MachineData) (j : Nat) :
    f m0 + BitVec.ofNat 64 (F + 8 + j) = ap m0 + BitVec.ofNat 64 j := by
  rw [show f m0 + BitVec.ofNat 64 (F + 8 + j) = off (f m0) (F + (8 + j)) by rw [← Nat.add_assoc],
    frame_add, BitVec.ofNat_add, BitVec.add_assoc]

lemma aliases (v : Variant) : AllOf (fun a ↦ a.1.eval (envB v m0 m ret) =
    (envB v m0 m ret).base a.2.1 + BitVec.ofInt 64 a.2.2) (argAl v) := by
  cases v
  · exact ⟨frame_arg m0 0, frame_arg m0 8, trivial⟩
  · exact ⟨frame_arg m0 0, trivial⟩

lemma wfB (h : Input v a s x pt n m0) (hk : Kept m0.dmem m.dmem) : (envB v m0 m ret).WF := by
  have ha := args_readable h.args (argN_pos v)
  refine frame_wf ⟨h.g.ctx.mapped_frame hk, h.g.ctx.noWrap_frame⟩ (fun u hu ↦ ?_)
    (List.pairwise_pair.mpr (args_apart h.g.ok.1 h.args (argN_pos v) h.g.ctx.le))
  rw [List.mem_singleton] at hu
  subst u
  exact ⟨Mapped.keeps ha.1 hk, ha.2⟩

lemma matchB (hf : Fr v m0 n 8 m) : Match (envB v m0 m ret) (bodyS v) m :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.frame.rsp_eval, trivial⟩ trivial trivial (aliases v)

lemma matchEntry : Match (envB v m0 m0 ret) (entryS v) m0 :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial (aliases v)

lemma wfX (h : Input v a s x pt n m0) (hk : Kept m0.dmem m.dmem) {addr : BitVec 64} {sz : Nat}
    (hm : Mapped m.dmem addr sz) (hn : NoWrap addr sz)
    (hf : Apart addr sz (stackBelow m0 N) (N + 8)) : (envX m0 m addr sz ret).WF := by
  refine frame_wf ⟨h.g.ctx.mapped_frame hk, h.g.ctx.noWrap_frame⟩ (fun u hu ↦ ?_)
    (List.pairwise_pair.mpr (Apart.symm' (apart_frame hf h.g.ctx.spN h.g.ctx.le)))
  rw [List.mem_singleton] at hu
  subst u
  exact ⟨hm, hn⟩

omit [Labels] in
lemma keepRegs (h : Regs v m0 i m) (hk : ∀ r ∈ stable v, reg m' r = reg m r) :
    Regs v m0 i m' :=
  ⟨(hk .rbx (by simp [stable])).trans h.opt, (hk _ (by simp [stable])).trans h.msg,
    (hk _ (by simp [stable])).trans h.claim, (hk _ (by simp [stable])).trans h.index,
    (hk _ (by simp [stable])).trans h.offset⟩

omit [Labels] in
lemma Words.keep (hw : Words v m0 n m.dmem)
    (h : ∀ o w, 8 ≤ o → o + 8 ≤ 56 → WordAt m.dmem (off (f m0) o) w → WordAt m'.dmem (off (f m0) o) w) :
    Words v m0 n m'.dmem := by
  refine ⟨h _ _ (by native_decide) (by native_decide) hw.out, h _ _ (by native_decide) (by native_decide) hw.t,
    h _ _ ?_ ?_ hw.point, h _ _ (by native_decide) (by native_decide) hw.len, h _ _ ?_ ?_ hw.extra, h _ _ ?_ ?_ hw.limit⟩ <;>
    cases v <;> native_decide

lemma Words.block {rest ret A} (hw : Words v m0 n m.dmem)
    (hwf : (frameEnv m0 m F rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 m F rest (fun _ ↦ 0) ret) A m')
    (hin : writesIn A = true)
    (hmiss : ∀ w ∈ A.mem, w.r = 0 → w.off + w.n ≤ 8 ∨ 56 ≤ w.off) : Words v m0 n m'.dmem :=
  hw.keep fun o _ ho hon ↦ keepW hwf hm hin (by change o + 8 ≤ 264; omega) fun w hw hr ↦ by
    rcases hmiss w hw hr with hh | hh
    · left; omega
    · right; omega

lemma local_block (h : Input v a s x pt n m0) (hf : Fr v m0 n 8 m) {o rest ret A}
    (hwf : (frameEnv m0 m F rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 m F rest (fun _ ↦ 0) ret) A m')
    (hok : MidOk F o slots A = true) (hmem : ∀ w ∈ A.mem, w.r = 0 ∧ w.off + w.n ≤ F) :
    Fr v m0 n o m' ∧ SameOutside m.dmem m'.dmem (InRange (f m0) F) := by
  have hs := sameOutside_low hwf hm (r := 0) rfl (hi := F) (by omega) hmem
  exact ⟨h.g.block hf hwf hm hok hs fun q hq ↦ .inl (h.g.ctx.inRange_frame hq), hs⟩

lemma quiet (h : Input v a s x pt n m0) {o o' A} (hf : Fr v m0 n o m)
    (hwf : (envB v m0 m ret).WF) (hm : Match (envB v m0 m ret) A m')
    (hok : MidOk F o' slots A = true) (hmem : A.mem = []) : Fr v m0 n o' m' :=
  h.g.block hf hwf hm hok (R := fun _ ↦ False) (fun q _ ↦ congrArg (fun d ↦ d.get? q) (hm.dmem_eq hwf hmem)) (fun _ h ↦ h.elim)

lemma frameClaim (h : Input v a s x pt n m0) {c : EW}
    (hs : SameOutside m.dmem m'.dmem (InRange (f m0) F)) (hc : EWAt m.dmem (cp m0) c) :
    EWAt m'.dmem (cp m0) c :=
  h.g.claim_keep hs (fun q hq ↦ not_inRange_of_apart
    (Apart.symm' (apart_frame h.g.cpOk.2.2.2.2.1 h.g.ctx.spN h.g.ctx.le))
    h.g.ctx.noWrap_frame h.g.cpOk.2.1 (inRange_mono hq (by omega))) hc

lemma pt_keep (h : Input v a s x pt n m0) (hf : Fr v m0 n 8 m) : EWsAt m.dmem (p v m0) pt.toList := by
  refine NativeRustcVm.BytesAt.of_sameOutside h.point hf.same fun j hj hq ↦ ?_
  rw [NativeRustcVm.length_ewsBytes, Array.length_toList] at hj
  have hn : (p v m0).toNat + 24 * pt.size ≤ 2 ^ 64 := h.pNoWrap
  have hin : InRange (p v m0) (24 * pt.size) (p v m0 + BitVec.ofNat 64 j) := inRange_off_self hj (by omega)
  rcases hq with hq | hq | hq | hq
  · exact not_inRange_of_apart h.pStack hn h.g.ctx.noWrap_stack hin (inRange_mono hq (by omega))
  · exact not_inRange_of_apart h.pT hn h.g.ctx.fp.1.2 hin hq
  · exact not_inRange_of_apart h.pSl hn h.g.slOk.2.1 hin hq
  · exact not_inRange_of_apart h.pClaim hn h.g.cpOk.2.1 hin hq

lemma slotArg (h : Input .gkr a s x pt n m0) (hf : Fr .gkr m0 n 8 m) :
    WordAt m.dmem (ap m0) (UInt64.ofBitVec (stackArg m0 0)) := by
  have hr := args_readable h.args (argN_pos .gkr)
  have hn : (ap m0).toNat + 16 ≤ 2 ^ 64 := hr.2
  have hw := stackArg_wordAt h.args (i := 0) (by native_decide)
  rw [Nat.mul_zero, off_zero] at hw
  refine NativeRustcVm.BytesAt.of_sameOutside hw hf.same fun j hj hq ↦ ?_
  rw [NativeRustcVm.length_wordBytes] at hj
  have hi : InRange (ap m0) 16 (ap m0 + BitVec.ofNat 64 j) := inRange_off_self (by omega) (by omega)
  rcases hq with hq | hq | hq | hq
  · exact not_inRange_of_apart (args_apart h.g.ok.1 h.args (argN_pos .gkr) le_rfl)
      h.g.ctx.noWrap_stack hn (inRange_mono hq (by omega)) hi
  · exact not_inRange_of_apart (h.gkrArgs rfl).1 h.g.ctx.fp.1.2 hn hq hi
  · exact not_inRange_of_apart (h.gkrArgs rfl).2 h.g.slOk.2.1 hn hq hi
  · exact not_inRange_of_apart h.claimArgs h.g.cpOk.2.1 hn hq hi

lemma count_eval {rs ret} (w : Words v m0 n m.dmem) :
    ((countSym v).eval (frameEnv m0 m F rs (fun _ ↦ 0) ret)).toNat = count v m0 := by
  cases v
  · rw [show countSym .gkr = .load 0 24 8 from rfl, Sym.eval, load_ofMachine (o := 24) rfl w.extra]
    rfl
  · rfl

lemma slots_eval (h : Input v a s x pt n m0) (hf : Fr v m0 n 8 m) (w : Words v m0 n m.dmem) :
    (slotsSym v).eval (envB v m0 m ret) = sl v m0 := by
  cases v
  · exact load_ofMachine (r := 1) (o := 0) rfl (by rw [off_zero]; exact slotArg h hf)
  · exact load_ofMachine (o := 40) rfl w.extra

lemma span_eval {rs ret} (h : reg m .rax = BitVec.ofNat 64 n) :
    span.eval (frameEnv m0 m F rs (fun _ ↦ 0) ret) = BitVec.ofNat 64 (24 * n) := by
  simp only [span, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
  rw [show m.regs.get64 .rax = _ from h, show shiftCount .W64 (BitVec.ofNat 64 3) = 3 by native_decide]
  change ((BitVec.ofNat 64 n <<< (3 : Nat)) + (BitVec.ofNat 64 n <<< (3 : Nat)) * BitVec.ofNat 64 2) = _
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 3 = BitVec.ofNat 64 8 by native_decide, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega)

end

end NativeRustcVmX64.Sumcheck.Point
