module

public import ProverX64V3Clmul.Runtime.Common
public import NativeRustcX64.KeccakF.Bytes
public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinStringOf
public meta import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinStringOf

/-!
# `memcpy` at a call site: the C shim's `string_of`

`leanvm_prover_pin::string_of(out, src, n)`, ingested as `ProverX64V3Clmul.Prove.LeanvmProverPinStringOf`,
copies the `n` bytes at `src` into a new `String` at `out` (RDI, RSI, RDX). For `n > 0` it allocates
the buffer (`RawVecInner::finish_grow`, its result on the 48-byte frame), then, at
`.LLeanvmProverPinStringOf_3`, puts the buffer and `n` in the frame's `String`, copies the bytes by
`memcpy` through its GOT slot, writes the capacity `n`, the buffer and the length `n` to `out` (kept
in R15), and returns.

`copy_out` proves the path from `.LLeanvmProverPinStringOf_3` to the function's return under
`MemcpySpec` (`Runtime/Libc.lean`), the contract it uses: the buffer holds the `n` bytes from `src`,
`out` the `String`, RBX, R14 and R15 are restored from the frame, the other callee-saved registers
are kept, and memory is unchanged outside the buffer, `out`, the frame's locals and the stack below.
-/

namespace ProverX64V3Clmul.Runtime.StringOfCopy

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Prove.LeanvmProverPinStringOf
open ProverX64V3Clmul.Calib

@[expose] public section

/-- The state at `.LLeanvmProverPinStringOf_3`: region 0 the frame from 8 bytes below RSP (the slot
the `call` pushes) to the return address, 88 bytes; region 1 the 24 bytes at `out` (R15); region 2
`memcpy`'s GOT slot. -/
def copyS : SState :=
  (init [88, 24, 8] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)] [] [] [(.label "memcpy@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "memcpy")

/-- The state at `memcpy`'s return: region 0 the frame at RSP, 80 bytes up to and with the return
address; region 1 `out`. -/
def backS : SState := init [80, 24] [(.rsp, .ptr 0 0), (.r15, .ptr 1 0)]

/-- The callee-saved registers that the function does not use. -/
def keptRegs : List Reg64 := [.rbp, .r12, .r13]

/-- The precondition at `.LLeanvmProverPinStringOf_3`, with a stack budget `S` for `memcpy`: the
frame mapped; `out` (R15) apart from the stack; `memcpy`'s GOT slot; the frame's words: the buffer
`buf` at `RSP + 32`, the saved RBX, R14 and R15 and the return address; `n` (R14) bytes at `buf`
and at `src` (RBX) data memory that does not wrap around, the buffer apart from the source, the
stack and `out`, the source apart from the frame; the direction flag clear. -/
def CopyPre [Kraken.Labels] (S : Nat) (buf rbx0 r140 r150 ra : BitVec 64) (m : MachineData) : Prop :=
  let r := rspOf m; let out := reg m .r15; let src := reg m .rbx; let n := (reg m .r14).toNat
  StackOk m (S + 8) ∧ Mapped m.dmem (r - 8#64) 88 ∧ NoWrap (r - 8#64) 88 ∧
    Mapped m.dmem out 24 ∧ NoWrap out 24 ∧
    Apart out 24 (r - BitVec.ofNat 64 (S + 8)) (S + 88) ∧
    GotAt m (S + 8) [(out, 24), (r - 8#64, 88)] ["memcpy"] ∧
    KeccakF.WordAt m.dmem (r + 32#64) buf ∧ KeccakF.WordAt m.dmem (r + 48#64) rbx0 ∧
    KeccakF.WordAt m.dmem (r + 56#64) r140 ∧ KeccakF.WordAt m.dmem (r + 64#64) r150 ∧
    KeccakF.WordAt m.dmem (r + 72#64) ra ∧
    Mapped m.dmem buf n ∧ Mapped m.dmem src n ∧ NoWrap buf n ∧ NoWrap src n ∧ Apart buf n src n ∧
    Apart buf n (r - BitVec.ofNat 64 (S + 8)) (S + 88) ∧ Apart buf n out 24 ∧
    Apart src n (r - 8#64) 88 ∧ m.df = false

/-- The postcondition at the return: the buffer holds the `n` bytes from `src`; `out` holds the
capacity `n`, the buffer and the length `n`; memory is unchanged outside the buffer, `out`, the
frame's locals and the stack below; RBX, R14 and R15 are restored and the other callee-saved
registers kept. -/
def CopyPost (S : Nat) (buf rbx0 r140 r150 : BitVec 64) (m m' : MachineData) : Prop :=
  let r := rspOf m; let out := reg m .r15; let src := reg m .rbx; let n := (reg m .r14).toNat
  BytesAt m'.dmem buf (NativeRustcX64.bytesOf m.dmem src n) ∧
    KeccakF.WordAt m'.dmem out (reg m .r14) ∧ KeccakF.WordAt m'.dmem (out + 8#64) buf ∧
    KeccakF.WordAt m'.dmem (out + 16#64) (reg m .r14) ∧
    SameOutside m.dmem m'.dmem
      (fun q ↦ InRange buf n q ∨ InRange out 24 q ∨ InRange (r - BitVec.ofNat 64 (S + 8)) (S + 56) q) ∧
    Kept m.dmem m'.dmem ∧ reg m' .rbx = rbx0 ∧ reg m' .r14 = r140 ∧ reg m' .r15 = r150 ∧
    ∀ q ∈ keptRegs, m'.regs.get64 q = m.regs.get64 q

end

set_option Elab.async false

sym_part call := exec b6 copyS
sym_part tail := exec b7 backS
sym_part store := exec b1 tail.out
sym_part back := exec b2 store.out

public section

theorem call_exit : call.exit = .call "memcpy" := by decide +kernel

theorem call_mem : call.out.mem =
    [⟨0, 0, 8, .retAddr⟩, ⟨0, 8, 8, .reg .r14⟩, ⟨0, 16, 8, .load 0 40 8⟩] := by decide +kernel

theorem call_regs : call.out.reg .rsp = some (.ptr 0 0) ∧ call.out.reg .rdi = some (.load 0 40 8) ∧
    call.out.reg .rsi = some (.reg .rbx) ∧ call.out.reg .rdx = some (.reg .r14) ∧
    call.out.reg .r15 = some (.ptr 1 0) ∧
    ∀ q ∈ [Reg64.r14, .rbp, .r12, .r13], call.out.reg q = some (.reg q) := by decide +kernel

theorem tail_exit : tail.exit = .jump label_4 := by decide +kernel

theorem store_exit : store.exit = .fall := by decide +kernel

theorem back_exit : back.exit = .ret (.load 0 72 8) := by decide +kernel

theorem back_mem : back.out.mem = [⟨1, 8, 8, .load 0 8 8⟩, ⟨1, 0, 8, .load 0 0 8⟩,
    ⟨1, 16, 8, .reg .r14⟩, ⟨0, 16, 8, .reg .r14⟩] := by decide +kernel

theorem back_regs : back.out.reg .rsp = some (.ptr 0 80) ∧ back.out.reg .rbx = some (.load 0 48 8) ∧
    back.out.reg .r14 = some (.load 0 56 8) ∧ back.out.reg .r15 = some (.load 0 64 8) ∧
    ∀ q ∈ keptRegs, back.out.reg q = some (.reg q) := by decide +kernel

theorem label_3_eq : label_3Offset = b6Offset := by decide +kernel

theorem label_4_eq : label_4Offset = b1Offset := by decide +kernel

theorem saved_regs : ∀ q ∈ [Reg64.r14, .rbp, .r12, .r13], calleeSaved q = true := by decide

/-- The stack word `S - T + i` below `r - (S + 8)` is word `i` below `r - 8 - T`. -/
theorem stack_shift (r : BitVec 64) {S T i : Nat} (hT : T ≤ S) :
    r - BitVec.ofNat 64 (S + 8) + BitVec.ofNat 64 (S - T + i) =
      r - 8#64 - BitVec.ofNat 64 T + BitVec.ofNat 64 i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hT
  rw [show T + d - T + i = d + i by omega, show T + d + 8 = (T + 8) + d by omega,
    BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add d i]
  generalize BitVec.ofNat 64 T = a; generalize BitVec.ofNat 64 d = b
  generalize BitVec.ofNat 64 i = c
  rw [BitVec.add_comm a, ← BitVec.sub_sub r (8#64 + a) b, ← BitVec.add_assoc, BitVec.sub_add_cancel,
    BitVec.sub_sub r 8#64 a]

theorem sub_add_8 (r : BitVec 64) : r - 8#64 + BitVec.ofNat 64 8 = r := BitVec.sub_add_cancel r 8#64

theorem findWrite_skip {r o i : Nat} {w : Write} {ws : List Write}
    (hw : ¬ (w.r = r ∧ w.off ≤ o + i ∧ o + i < w.off + w.n)) {v : Sym}
    (h : findWrite r (o + i) ws = some (v, i)) : findWrite r (o + i) (w :: ws) = some (v, i) := by
  rw [findWrite_cons]
  split
  · contradiction
  · exact h

end

public section

variable [Host] {k : Nat}

set_option maxHeartbeats 4000000 in
/-- **From `.LLeanvmProverPinStringOf_3` to the function's return**, using `memcpy`'s contract
(`MemcpySpec`). -/
theorem copy_out (hp : Placed code k) (hdk : DfKept) {S : Nat} (hcpy : MemcpySpec S)
    {buf rbx0 r140 r150 ra : BitVec 64} {m : MachineData} (h : CopyPre S buf rbx0 r140 r150 ra m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Int64.ofBitVec ra ∧
      rspOf st.data = rspOf m + 80#64 ∧ CopyPost S buf rbx0 r140 r150 m st.data)
      ⟨m, Kraken.label! label_3⟩ := by
  obtain ⟨hst, hfm, hfnw, hom, honw, hoap, hgot, hbuf, hrbx, hr14, hr15, hra, hbm, hsm, hbnw, hsnw,
    hbs, hbst, hbo, hsf, hdf⟩ := h
  rw [hp.label label_3_at, label_3_eq]
  have hgl : ("memcpy" : Label) ∈ ["memcpy"] := List.mem_singleton_self _
  obtain ⟨-, hgnw, -, hga⟩ := hgot.1 "memcpy" hgl
  have hgo := hga _ (List.mem_cons_self ..)
  have hgf := hga _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hS := hst.1
  have hr := (rspOf m).isLt
  unfold NoWrap at hfnw honw hgnw hbnw hsnw
  have hr8 : (rspOf m - 8#64).toNat = (rspOf m).toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hrS : (rspOf m - BitVec.ofNat 64 (S + 8)).toNat = (rspOf m).toNat - (S + 8) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  dsimp only at hgo hgf
  unfold Apart at hoap hgo hgf hbs hbst hbo hsf
  rw [hrS] at hoap hbst
  rw [hr8] at hgf hfnw hsf
  -- The environment at `.LLeanvmProverPinStringOf_3`.
  let ret1 := (Host.addrOf (k + b6Offset + b6.length)).toBitVec
  let env := Env.ofMachine m [(rspOf m - 8#64, 88), (reg m .r15, 24), (gotAddr "memcpy", 8)]
    (fun _ ↦ 0) ret1
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨hfm, show NoWrap (rspOf m - 8#64) 88 by unfold NoWrap; rw [hr8]; omega⟩,
      ⟨hom, show NoWrap (reg m .r15) 24 by unfold NoWrap; omega⟩,
      ⟨hgot.mapped hgl, show NoWrap (gotAddr "memcpy") 8 by unfold NoWrap; omega⟩, trivial⟩ ?_
    refine .cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    · rcases List.mem_cons.mp he with rfl | he
      · show Apart (rspOf m - 8#64) 88 (reg m .r15) 24
        unfold Apart; rw [hr8]; omega
      · rw [List.mem_singleton] at he; subst he
        show Apart (rspOf m - 8#64) 88 (gotAddr "memcpy") 8
        unfold Apart; rw [hr8]; omega
    · rw [List.mem_singleton] at he; subst he
      show Apart (reg m .r15) 24 (gotAddr "memcpy") 8
      unfold Apart; omega
  have hm : Match env copyS m := by
    have hb := match_ofMachine (m := m)
      (regions := [(rspOf m - 8#64, 88), (reg m .r15, 24), (gotAddr "memcpy", 8)])
      (vars := fun _ ↦ 0) (ret := ret1) (sregions := [88, 24, 8])
      (known := [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]) (labels := []) (bounds := [])
      (aliases := [(.label "memcpy@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨(sub_add_8 _).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial
      ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hb.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "memcpy")
    intro i hi
    simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
      using hgot.byte hgl hi
  have hbufE : env.load 0 40 8 = buf := KeccakF.load_of_wordAt
    (show KeccakF.WordAt m.dmem (rspOf m - 8#64 + BitVec.ofNat 64 40) buf by
      rw [show rspOf m - 8#64 + BitVec.ofNat 64 40 = rspOf m + 32#64 by bv_omega]; exact hbuf)
  have hk6 : b6.IsInfixAt Host.prog (k + b6Offset) := b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_then (R := fun st ↦ Match env call.out st.data ∧
      PcOk env call.exit (Host.addrOf (k + b6Offset + b6.length)) st) hk6 call.run hwf
    (fun _ _ ↦ rfl) hm fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st ⟨hm1, hpc⟩ hdf1 ↦ ?_
  rw [call_exit] at hpc
  obtain ⟨hrsp1, hrdi1, hrsi1, hrdx1, hr151, hkr1⟩ := call_regs
  have ersp : rspOf st.data = rspOf m - 8#64 := by
    show st.data.regs.get64 .rsp = _
    rw [hm1.regs _ _ hrsp1]; exact BitVec.add_zero _
  have erdi : reg st.data .rdi = buf := by
    show st.data.regs.get64 .rdi = _
    rw [hm1.regs _ _ hrdi1]; exact hbufE
  have ersi : reg st.data .rsi = reg m .rbx := by
    show st.data.regs.get64 .rsi = _
    rw [hm1.regs _ _ hrsi1]; rfl
  have erdx : reg st.data .rdx = reg m .r14 := by
    show st.data.regs.get64 .rdx = _
    rw [hm1.regs _ _ hrdx1]; rfl
  have hb0 : env.regions[0]? = some (rspOf m - 8#64, 88) := rfl
  -- What the block writes: the return address and the frame's `String`, from 8 below RSP.
  have hso1 : SameOutside m.dmem st.data.dmem (InRange (rspOf m - 8#64) 24) := by
    intro q hq
    refine hm1.get?_mem0 hwf fun ⟨w, hw, b, sz, hbs', h1, h2⟩ ↦ hq ?_
    rw [call_mem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> cases hbs' <;> unfold InRange <;> simp only at h1 h2 <;> bv_omega
  have hnw : BytesAt st.data.dmem (rspOf m - 8#64 + BitVec.ofNat 64 8)
      ((List.range 8).map (byteOf ((Sym.reg .r14).eval env))) :=
    hm1.bytesAt_write hb0 (by decide) fun i hi ↦ by
      rw [call_mem]
      exact findWrite_skip (by simp only; omega) (findWrite_head hi)
  have hbw : BytesAt st.data.dmem (rspOf m - 8#64 + BitVec.ofNat 64 16)
      ((List.range 8).map (byteOf ((Sym.load 0 40 8).eval env))) :=
    hm1.bytesAt_write hb0 (by decide) fun i hi ↦ by
      rw [call_mem]
      exact findWrite_skip (by simp only; omega) (findWrite_skip (by simp only; omega)
        (findWrite_head hi))
  have hk1m : Kept m.dmem st.data.dmem := hm1.kept hwf
  -- `memcpy`'s precondition.
  have hpre : MemcpyPre st.data ∧ StackOk st.data S := by
    unfold MemcpyPre
    rw [erdi, ersi, erdx, ersp]
    have hstk : ∀ T ≤ S, StackOk st.data T := fun T hT ↦ by
      refine ⟨by rw [ersp, hr8]; omega, by rw [ersp, hr8]; omega, fun i hi ↦ hk1m _ ?_⟩
      have := hst.2.2 (S - T + i) (by omega)
      rw [stack_shift _ hT] at this
      rwa [ersp]
    refine ⟨⟨hstk 0 (Nat.zero_le _), fun i hi ↦ hk1m _ (hbm i hi), fun i hi ↦ hk1m _ (hsm i hi),
      by unfold NoWrap; omega, by unfold NoWrap; omega, by unfold Apart; omega,
      by unfold Apart; rw [hr8]; omega⟩, hstk S (Nat.le_refl _)⟩
  refine call_then hpc hcpy ⟨hpre.1, hpre.2, hdf1.trans hdf⟩
    fun st' hpc' hrsp' ⟨⟨⟨d, ⟨hrax, hbytes, hsod, hsvd⟩, hsc⟩, hkd⟩, _⟩ ↦ ?_
  rw [erdi, ersi, erdx] at hbytes
  rw [erdi, erdx] at hsod
  have ersp' : rspOf st'.data = rspOf m := by rw [hrsp', ersp, sub_add_8]
  -- The memory after `memcpy`: as before outside the buffer and the stack from 8 below RSP down.
  have hso2 : SameOutside m.dmem st'.data.dmem
      (fun q ↦ InRange buf (reg m .r14).toNat q ∨ InRange (rspOf m - BitVec.ofNat 64 (S + 8)) (S + 24) q) := by
    intro q hq
    have hq1 : ¬ InRange (rspOf m - 8#64) 24 q := fun h' ↦ hq (.inr (by
      unfold InRange at h' ⊢; bv_omega))
    have hq2 : ¬ scratch st.data S q := fun h' ↦ hq (.inr (by
      unfold scratch InRange at h'; rw [ersp] at h'; unfold InRange; bv_omega))
    exact (hsc q hq2).trans ((hsod q fun h' ↦ hq (.inl h')).trans (hso1 q hq1))
  -- The frame and `out` at `memcpy`'s return.
  have hfm' : Mapped st'.data.dmem (rspOf m) 80 := fun i hi ↦ hkd _ ((hk1m _ (by
    have := hfm (8 + i) (by omega)
    rwa [show rspOf m - 8#64 + BitVec.ofNat 64 (8 + i) = rspOf m + BitVec.ofNat 64 i by bv_omega]
      at this)))
  let env2 := Env.ofMachine st'.data [(rspOf m, 80), (reg m .r15, 24)]
  have hwf2 : env2.WF := by
    refine Env.wf_of ⟨⟨hfm', show NoWrap (rspOf m) 80 by unfold NoWrap; omega⟩,
      ⟨fun i hi ↦ hkd _ (hk1m _ (hom i hi)), show NoWrap (reg m .r15) 24 by
        unfold NoWrap; omega⟩, trivial⟩
      (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    rw [List.mem_singleton] at he; subst he
    show Apart (rspOf m) 80 (reg m .r15) 24
    unfold Apart; omega
  have er15 : reg st'.data .r15 = reg m .r15 := by
    refine (hsvd.1 .r15 rfl).trans ?_
    show st.data.regs.get64 .r15 = _
    rw [hm1.regs _ _ hr151]; exact BitVec.add_zero _
  have hm2 : Match env2 backS st'.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨by rw [← ersp']; exact (BitVec.add_zero _).symm, er15.trans (BitVec.add_zero _).symm, trivial⟩
      trivial trivial trivial
  have hk7 : b7.IsInfixAt Host.prog (k + b7Offset) := b7_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hpc7 : st'.pc = Host.addrOf (k + b7Offset) := by rw [hpc', Nat.add_assoc, b6_next]
  refine exec_at hk7 tail.run hwf2 (fun _ h ↦ by rw [tail_exit] at h; cases h) hpc7 hm2
    fun s1 hm3 hpc3 ↦ ?_
  rw [tail_exit] at hpc3
  simp only [PcOk] at hpc3
  rw [hp.label label_4_at, label_4_eq] at hpc3
  have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hk1 store.run hwf2 (fun _ h ↦ by rw [store_exit] at h; cases h) hpc3 hm3
    fun s2 hm4 hpc4 ↦ ?_
  rw [store_exit] at hpc4
  simp only [PcOk] at hpc4
  rw [Nat.add_assoc, b1_next] at hpc4
  have hk2 : b2.IsInfixAt Host.prog (k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at hk2 back.run hwf2 (fun _ h ↦ by rw [back_exit] at h; cases h) hpc4 hm4
    fun s3 hm5 hpc5 ↦ .done _ ?_
  rw [back_exit] at hpc5
  obtain ⟨hrsp5, hrbx5, hr145, hr155, hkr5⟩ := back_regs
  have hb1 : env2.regions[1]? = some (reg m .r15, 24) := rfl
  have hb02 : env2.regions[0]? = some (rspOf m, 80) := rfl
  -- What the last blocks write: `out`, and the frame's length word.
  have hso3 : SameOutside st'.data.dmem s3.data.dmem
      (fun q ↦ InRange (reg m .r15) 24 q ∨ InRange (rspOf m + 16#64) 8 q) := by
    intro q hq
    refine hm5.get?_mem0 hwf2 fun ⟨w, hw, b, sz, hbs', h1, h2⟩ ↦ hq ?_
    rw [back_mem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> cases hbs' <;> simp only at h1 h2
    · exact .inl (by unfold InRange; bv_omega)
    · exact .inl (by unfold InRange; bv_omega)
    · exact .inl (by unfold InRange; bv_omega)
    · exact .inr (by unfold InRange; bv_omega)
  -- The frame's words after `memcpy`.
  have haddr : ∀ a i, a + i < 80 →
      (env2.base 0 + BitVec.ofNat 64 a + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + a + i := by
    intro a i h
    -- The unfolded `Apart` facts are disjunctions, which `omega` splits on: each arithmetic step
    -- clears those it does not need.
    clear hoap hgo hgf hbs hbst hbo hsf
    show (rspOf m + BitVec.ofNat 64 a + BitVec.ofNat 64 i).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hrs8 : (rspOf m - 8#64 - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - 8 - S := by
    clear hoap hgo hgf hbs hbst hbo hsf
    rw [BitVec.toNat_sub, hr8, BitVec.toNat_ofNat]
    omega
  have hfr : ∀ q, InRange (rspOf m) 80 q → ¬ InRange (rspOf m - 8#64) 24 q →
      st'.data.dmem.get? q = m.dmem.get? q := fun q h1 h2 ↦ hso2 q fun h' ↦ by
    clear hoap hgo hgf hbs hbo hsf
    rcases h' with h' | h' <;> unfold InRange at h' h1 h2 <;> bv_omega
  have hword : ∀ o w, 24 ≤ o → o + 8 ≤ 80 →
      KeccakF.WordAt m.dmem (rspOf m + BitVec.ofNat 64 o) w → env2.load 0 o 8 = w :=
    fun o w h1 h2 hw ↦ KeccakF.load_of_wordAt (BytesAt.of_same hw fun i hi ↦ by
      simp only [List.length_map, List.length_range] at hi
      exact hfr _ (by rw [inRange_iff (by omega), haddr _ _ (by omega)]; omega)
        (by rw [inRange_iff (by rw [hr8]; omega), hr8, haddr _ _ (by omega)]; omega))
  have hwrote : ∀ o (v : Sym), o ∈ [8, 16] →
      BytesAt st.data.dmem (rspOf m - 8#64 + BitVec.ofNat 64 o) ((List.range 8).map (byteOf (v.eval env))) →
      env2.load 0 (o - 8) 8 = v.eval env := fun o v ho hw ↦ KeccakF.load_of_wordAt
    (BytesAt.of_same (show KeccakF.WordAt st.data.dmem (rspOf m + BitVec.ofNat 64 (o - 8)) _ by
      rw [show rspOf m + BitVec.ofNat 64 (o - 8) = rspOf m - 8#64 + BitVec.ofNat 64 o by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl <;> bv_omega]
      exact hw) fun i hi ↦ by
      simp only [List.length_map, List.length_range] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      refine (hsc _ fun h' ↦ ?_).trans (hsod _ fun h' ↦ ?_)
      · unfold scratch at h'
        rw [ersp, inRange_iff (by rw [hrs8]; omega), hrs8] at h'
        rcases ho with rfl | rfl <;> rw [haddr _ _ (by omega)] at h' <;> omega
      · rw [inRange_iff (by omega)] at h'
        rcases ho with rfl | rfl <;> rw [haddr _ _ (by omega)] at h' <;> omega)
  have hnE : env2.load 0 0 8 = reg m .r14 := hwrote 8 (.reg .r14) (by simp) hnw
  have hbE : env2.load 0 8 8 = buf := (hwrote 16 (.load 0 40 8) (by simp) hbw).trans hbufE
  have er14 : reg st'.data .r14 = reg m .r14 := by
    refine (hsvd.1 .r14 rfl).trans ?_
    show st.data.regs.get64 .r14 = _
    rw [hm1.regs _ _ (hkr1 .r14 (by simp))]; rfl
  have hout : ∀ o (v : Sym), o + 8 ≤ 24 → (∀ i < 8, findWrite 1 (o + i) back.out.mem = some (v, i)) →
      KeccakF.WordAt s3.data.dmem (reg m .r15 + BitVec.ofNat 64 o) (v.eval env2) :=
    fun o v ho h ↦ hm5.bytesAt_write hb1 ho h
  have hsrc : ∀ i < (reg m .r14).toNat, st.data.dmem.get? (reg m .rbx + BitVec.ofNat 64 i) =
      m.dmem.get? (reg m .rbx + BitVec.ofNat 64 i) := fun i hi ↦
    hso1 _ fun h' ↦ by unfold InRange at h'; bv_omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q hq ↦ ?_⟩
  · simp only [PcOk] at hpc5
    rw [hpc5]
    show Int64.ofBitVec (env2.load 0 72 8) = _
    rw [hword 72 ra (by decide) (by decide) hra]
  · show s3.data.regs.get64 .rsp = _
    rw [hm5.regs _ _ hrsp5]
    rfl
  · rw [← bytesOf_congr hsrc]
    refine BytesAt.of_same hbytes fun i hi ↦ ?_
    simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
    refine (hso3 _ fun h' ↦ ?_).trans (hsc _ fun h' ↦ ?_)
    · clear hoap hgo hgf hbs hsf
      rcases h' with h' | h' <;> unfold InRange at h' <;> bv_omega
    · clear hoap hgo hgf hbs hbo hsf
      unfold scratch InRange at h'
      rw [ersp] at h'
      bv_omega
  · have := hout 0 (.load 0 0 8) (by decide) fun i hi ↦ by
      rw [back_mem]
      exact findWrite_skip (by simp only; omega) (findWrite_head hi)
    rw [show reg m .r15 + BitVec.ofNat 64 0 = reg m .r15 from BitVec.add_zero _] at this
    rwa [show (Sym.load 0 0 8).eval env2 = env2.load 0 0 8 from rfl, hnE] at this
  · have := hout 8 (.load 0 8 8) (by decide) fun i hi ↦ by
      rw [back_mem]
      exact findWrite_head hi
    rwa [show (Sym.load 0 8 8).eval env2 = env2.load 0 8 8 from rfl, hbE] at this
  · have := hout 16 (.reg .r14) (by decide) fun i hi ↦ by
      rw [back_mem]
      exact findWrite_skip (by simp only; omega) (findWrite_skip (by simp only; omega)
        (findWrite_head hi))
    rwa [show (Sym.reg .r14).eval env2 = reg st'.data .r14 from rfl, er14] at this
  · intro q hq
    refine (hso3 q fun h' ↦ hq ?_).trans (hso2 q fun h' ↦ hq ?_)
    · rcases h' with h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr (by unfold InRange at h' ⊢; bv_omega))
    · rcases h' with h' | h'
      · exact .inl h'
      · exact .inr (.inr (by unfold InRange at h' ⊢; bv_omega))
  · exact fun q hq ↦ hm5.kept hwf2 _ (hkd _ (hk1m _ hq))
  · show s3.data.regs.get64 .rbx = _
    rw [hm5.regs _ _ hrbx5]
    exact hword 48 rbx0 (by decide) (by decide) hrbx
  · show s3.data.regs.get64 .r14 = _
    rw [hm5.regs _ _ hr145]
    exact hword 56 r140 (by decide) (by decide) hr14
  · show s3.data.regs.get64 .r15 = _
    rw [hm5.regs _ _ hr155]
    exact hword 64 r150 (by decide) (by decide) hr15
  · have hq' : q ∈ [Reg64.r14, .rbp, .r12, .r13] := List.mem_cons_of_mem _ hq
    rw [hm5.regs _ _ (hkr5 q hq)]
    exact (hsvd.1 q (saved_regs q hq')).trans (hm1.regs _ _ (hkr1 q hq'))

end

end ProverX64V3Clmul.Runtime.StringOfCopy
