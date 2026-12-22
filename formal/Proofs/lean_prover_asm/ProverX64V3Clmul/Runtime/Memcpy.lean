module

public import ProverX64V3Clmul.Runtime.Common
public import NativeRustcX64.KeccakF.Bytes
public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverExecute
public meta import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverExecute

/-!
# `memcpy` at a call site: the prover's execute entry returns its result

`leanvm_prover_execute(input, out)`, the pinned shim's C entry, ingested as
`ProverX64V3Clmul.Prove.LeanvmProverExecute`, calls `cpu::execute::execute` into a 296-byte result
on its 352-byte frame, then copies the result to `out` (saved in RBX) by `memcpy`, through its GOT
slot, and returns.

`copy_out` proves the path from the return of `execute` (block `b1`) to the function's return, under
`MemcpySpec` (`Runtime/Libc.lean`), the contract it uses: `out` holds the frame's 296 bytes at
`RSP + 56`, RBX is restored from the frame, the other callee-saved registers are kept, and memory is
unchanged outside `out` and the stack below the frame.
-/

namespace ProverX64V3Clmul.Runtime.ExecuteCopy

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Prove.LeanvmProverExecute
open ProverX64V3Clmul.Calib

@[expose] public section

/-- The state at `b1`: region 0 the frame from 8 bytes below RSP (the slot the `call` pushes) to the
return address, 376 bytes; region 1 the 296 bytes at `out` (RBX); region 2 `memcpy`'s GOT slot. -/
def copyS : SState :=
  (init [376, 296, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] [] [(.gotSlot "memcpy", 2, 0)]).withKnownBytes
    2 0 8 (.label "memcpy")

/-- The state at `b2`: region 0 the frame at RSP, 368 bytes up to and with the return address. -/
def retS : SState := init [368] [(.rsp, .ptr 0 0)]

/-- The callee-saved registers but RBX. -/
def keptRegs : List Reg64 := [.rbp, .r12, .r13, .r14, .r15]

/-- The precondition at `b1`, with a stack budget `S` for `memcpy`: the frame mapped, `out` apart
from the frame and the stack below it, `memcpy`'s GOT slot, and the saved RBX and the return address
in the frame, and the direction flag clear. -/
def CopyPre [Kraken.Labels] (S : Nat) (rbx0 ra : BitVec 64) (m : MachineData) : Prop :=
  let r := rspOf m; let out := reg m .rbx
  StackOk m (S + 8) ∧ Mapped m.dmem (r - 8#64) 376 ∧ NoWrap (r - 8#64) 376 ∧
    Mapped m.dmem out 296 ∧ NoWrap out 296 ∧
    Apart out 296 (r - BitVec.ofNat 64 (S + 8)) (S + 376) ∧
    GotAt m (S + 8) [(out, 296), (r - 8#64, 376)] ["memcpy"] ∧
    KeccakF.WordAt m.dmem (r + 352#64) rbx0 ∧ KeccakF.WordAt m.dmem (r + 360#64) ra ∧
    m.df = false

/-- The postcondition at the return: `out` holds the result, RBX is restored, the other
callee-saved registers are kept, and memory is unchanged outside `out` and the stack below the
frame. -/
def CopyPost (S : Nat) (rbx0 : BitVec 64) (m m' : MachineData) : Prop :=
  let r := rspOf m; let out := reg m .rbx
  BytesAt m'.dmem out (NativeRustcX64.bytesOf m.dmem (r + 56#64) 296) ∧
    SameOutside m.dmem m'.dmem
      (fun q ↦ InRange out 296 q ∨ InRange (r - BitVec.ofNat 64 (S + 8)) (S + 8) q) ∧
    Kept m.dmem m'.dmem ∧ reg m' .rbx = rbx0 ∧
    ∀ q ∈ keptRegs, m'.regs.get64 q = m.regs.get64 q

end

set_option Elab.async false

sym_part call := exec b1 copyS
sym_part back := exec b2 retS

public section

theorem call_exit : call.exit = .call "memcpy" := by decide +kernel

theorem call_mem : call.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel

theorem call_regs : call.out.reg .rsp = some (.ptr 0 0) ∧ call.out.reg .rdi = some (.ptr 1 0) ∧
    call.out.reg .rsi = some (.ptr 0 64) ∧ call.out.reg .rdx = some (.lit 296) ∧
    ∀ q ∈ keptRegs, call.out.reg q = some (.reg q) := by decide +kernel

theorem call_keeps : keeps copyS call.out = true := by decide +kernel

theorem back_exit : back.exit = .ret (.load 0 360 8) := by decide +kernel

theorem back_mem : back.out.mem = [] := by decide +kernel

theorem back_regs : back.out.reg .rsp = some (.ptr 0 368) ∧ back.out.reg .rbx = some (.load 0 352 8) ∧
    ∀ q ∈ keptRegs, back.out.reg q = some (.reg q) := by decide +kernel

end

public section

theorem keptRegs_saved : ∀ q ∈ keptRegs, calleeSaved q = true := by decide

theorem sub_add_8 (r : BitVec 64) : r - 8#64 + BitVec.ofNat 64 8 = r := BitVec.sub_add_cancel r 8#64

variable [Host] {k : Nat}

set_option maxHeartbeats 1000000 in
/-- **From `execute`'s return to the function's return**, using `memcpy`'s contract
(`MemcpySpec`). -/
theorem copy_out (hp : Placed code k) (hdk : DfKept) {S : Nat} (hcpy : MemcpySpec S) {rbx0 ra : BitVec 64}
    {m : MachineData} (h : CopyPre S rbx0 ra m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Int64.ofBitVec ra ∧
      rspOf st.data = rspOf m + 368#64 ∧ CopyPost S rbx0 m st.data)
      ⟨m, Host.addrOf (k + b1Offset)⟩ := by
  obtain ⟨hst, hfm, hfnw, hom, honw, hoap, hgot, hrbx, hra, hdf⟩ := h
  have hgl : ("memcpy" : Label) ∈ ["memcpy"] := List.mem_singleton_self _
  obtain ⟨-, hgnw, -, hga⟩ := hgot.1 "memcpy" hgl
  have hgo := hga _ (List.mem_cons_self ..)
  have hgf := hga _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hS := hst.1
  have hr := (rspOf m).isLt
  unfold NoWrap at hfnw honw hgnw
  have hr8 : (rspOf m - 8#64).toNat = (rspOf m).toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hrS : (rspOf m - BitVec.ofNat 64 (S + 8)).toNat = (rspOf m).toNat - (S + 8) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  dsimp only at hgo hgf
  unfold Apart at hoap hgo hgf
  rw [hrS] at hoap
  rw [hr8] at hgf hfnw
  -- The environment at `b1`.
  let ret1 := (Host.addrOf (k + b1Offset + b1.length)).toBitVec
  let env := Env.ofMachine m [(rspOf m - 8#64, 376), (reg m .rbx, 296), (gotAddr "memcpy", 8)]
    (fun _ ↦ 0) ret1
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨hfm, show NoWrap (rspOf m - 8#64) 376 by unfold NoWrap; rw [hr8]; omega⟩, ⟨hom, by unfold NoWrap; omega⟩,
      ⟨hgot.mapped hgl, by unfold NoWrap; omega⟩, trivial⟩ ?_
    refine .cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    · rcases List.mem_cons.mp he with rfl | he
      · show Apart (rspOf m - 8#64) 376 (reg m .rbx) 296
        unfold Apart; rw [hr8]; omega
      · rw [List.mem_singleton] at he; subst he
        show Apart (rspOf m - 8#64) 376 (gotAddr "memcpy") 8
        unfold Apart; rw [hr8]; omega
    · rw [List.mem_singleton] at he; subst he
      show Apart (reg m .rbx) 296 (gotAddr "memcpy") 8
      unfold Apart; omega
  have hm : Match env copyS m := by
    have hb := match_ofMachine (m := m)
      (regions := [(rspOf m - 8#64, 376), (reg m .rbx, 296), (gotAddr "memcpy", 8)])
      (vars := fun _ ↦ 0) (ret := ret1) (sregions := [376, 296, 8])
      (known := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) (labels := []) (bounds := [])
      (aliases := [(.gotSlot "memcpy", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨(sub_add_8 _).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial
      ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hb.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "memcpy")
    intro i hi
    simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
      using hgot.byte hgl hi
  have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_then (R := fun st ↦ Match env call.out st.data ∧
      PcOk env call.exit (Host.addrOf (k + b1Offset + b1.length)) st) hk1 call.run hwf
    (fun _ _ ↦ rfl) hm fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st ⟨hm1, hpc⟩ hdf1 ↦ ?_
  rw [call_exit] at hpc
  obtain ⟨hrsp1, hrdi1, hrsi1, hrdx1, hkr1⟩ := call_regs
  have ersp : rspOf st.data = rspOf m - 8#64 := by
    show st.data.regs.get64 .rsp = _
    rw [hm1.regs _ _ hrsp1]; exact BitVec.add_zero _
  have erdi : reg st.data .rdi = reg m .rbx := by
    show st.data.regs.get64 .rdi = _
    rw [hm1.regs _ _ hrdi1]; exact BitVec.add_zero _
  have ersi : reg st.data .rsi = rspOf m + 56#64 := by
    show st.data.regs.get64 .rsi = _
    rw [hm1.regs _ _ hrsi1]
    show rspOf m - 8#64 + BitVec.ofInt 64 64 = _
    bv_omega
  have erdx : (reg st.data .rdx).toNat = 296 := by
    show (st.data.regs.get64 .rdx).toNat = _
    rw [hm1.regs _ _ hrdx1]; rfl
  -- What `b1` writes: the return address, below RSP.
  have hso1 : SameOutside m.dmem st.data.dmem (InRange (rspOf m - 8#64) 8) := by
    intro q hq
    refine hm1.get?_mem0 hwf fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [call_mem, List.mem_singleton] at hw
    subst hw
    cases hbs
    unfold InRange
    simp only at h1 h2
    bv_omega
  have hk1m : Kept m.dmem st.data.dmem := hm1.kept hwf
  -- `memcpy`'s precondition.
  have hpre : MemcpyPre st.data ∧ StackOk st.data S := by
    unfold MemcpyPre
    rw [erdi, ersi, erdx, ersp]
    have hsrc : Mapped st.data.dmem (rspOf m + 56#64) 296 := fun i hi ↦ hk1m _ (by
      have := hfm (64 + i) (by omega)
      rwa [show rspOf m - 8#64 + BitVec.ofNat 64 (64 + i) = rspOf m + 56#64 + BitVec.ofNat 64 i by
        bv_omega] at this)
    have hstk : ∀ T ≤ S, StackOk st.data T := fun T hT ↦ by
      refine ⟨by rw [ersp, hr8]; omega, by rw [ersp, hr8]; omega, fun i hi ↦ hk1m _ ?_⟩
      have := hst.2.2 (S - T + i) (by omega)
      rwa [show rspOf m - BitVec.ofNat 64 (S + 8) + BitVec.ofNat 64 (S - T + i) =
        rspOf st.data - BitVec.ofNat 64 T + BitVec.ofNat 64 i by rw [ersp]; bv_omega] at this
    refine ⟨⟨hstk 0 (Nat.zero_le _), fun i hi ↦ hk1m _ (hom i hi), hsrc, by unfold NoWrap; omega,
      by unfold NoWrap; bv_omega, by unfold Apart; bv_omega, by unfold Apart; rw [hr8]; omega⟩,
      hstk S (Nat.le_refl _)⟩
  refine call_then hpc hcpy ⟨hpre.1, hpre.2, hdf1.trans hdf⟩
    fun st' hpc' hrsp' ⟨⟨⟨d, ⟨hrax, hbytes, hsod, hsvd⟩, hsc⟩, hkd⟩, _⟩ ↦ ?_
  rw [erdi, ersi, erdx] at hbytes
  rw [erdi, erdx] at hsod
  have ersp' : rspOf st'.data = rspOf m := by rw [hrsp', ersp, sub_add_8]
  -- The memory after `memcpy`: as before outside `out` and the stack below the frame.
  have hso2 : SameOutside m.dmem st'.data.dmem
      (fun q ↦ InRange (reg m .rbx) 296 q ∨ InRange (rspOf m - BitVec.ofNat 64 (S + 8)) (S + 8) q) := by
    intro q hq
    have hq1 : ¬ InRange (rspOf m - 8#64) 8 q := fun h' ↦ hq (.inr (by unfold InRange at h' ⊢; bv_omega))
    have hq2 : ¬ scratch st.data S q := fun h' ↦ hq (.inr (by
      unfold scratch InRange at h'; rw [ersp] at h'; unfold InRange; bv_omega))
    exact (hsc q hq2).trans ((hsod q fun h' ↦ hq (.inl h')).trans (hso1 q hq1))
  -- `b2` from the return of `memcpy`.
  have hfm' : Mapped st'.data.dmem (rspOf m) 368 := fun i hi ↦ hkd _ ((hk1m _ (by
    have := hfm (8 + i) (by omega)
    rwa [show rspOf m - 8#64 + BitVec.ofNat 64 (8 + i) = rspOf m + BitVec.ofNat 64 i by bv_omega]
      at this)))
  let env2 := Env.ofMachine st'.data [(rspOf m, 368)]
  have hwf2 : env2.WF := Env.wf_of ⟨⟨hfm', show NoWrap (rspOf m) 368 by unfold NoWrap; omega⟩, trivial⟩ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
  have hm2 : Match env2 retS st'.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by rw [← ersp']; exact (BitVec.add_zero _).symm, trivial⟩
      trivial trivial trivial
  have hk2 : b2.IsInfixAt Host.prog (k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hpc2 : st'.pc = Host.addrOf (k + b2Offset) := by rw [hpc', Nat.add_assoc, b1_next]
  refine exec_at hk2 back.run hwf2 (fun _ h ↦ by rw [back_exit] at h; cases h) hpc2 hm2
    fun st'' hm3 hpc3 ↦ .done _ ?_
  rw [back_exit] at hpc3
  obtain ⟨hrsp3, hrbx3, hkr3⟩ := back_regs
  have hd3 : st''.data.dmem = st'.data.dmem := hm3.dmem_eq hwf2 back_mem
  -- The frame's words after `memcpy`: as at `b1`.
  have hb2 : env2.base 0 = rspOf m := rfl
  have hword : ∀ o w, 352 ≤ o → o + 8 ≤ 368 →
      KeccakF.WordAt m.dmem (rspOf m + BitVec.ofNat 64 o) w → env2.load 0 o 8 = w :=
    fun o w h1 h2 hw ↦ KeccakF.load_of_wordAt (BytesAt.of_same hw fun i hi ↦ by
      simp only [List.length_map, List.length_range] at hi
      refine hso2 _ fun h' ↦ ?_
      rcases h' with h' | h' <;> unfold InRange at h' <;> bv_omega)
  have hrbxE := hword 352 rbx0 (by decide) (by decide) hrbx
  have hraE := hword 360 ra (by decide) (by decide) hra
  have hsrc : ∀ i < 296, st.data.dmem.get? (rspOf m + 56#64 + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + 56#64 + BitVec.ofNat 64 i) := fun i hi ↦
    hso1 _ fun h' ↦ by unfold InRange at h'; bv_omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun q hq ↦ ?_⟩
  · simp only [PcOk] at hpc3
    rw [hpc3]
    show Int64.ofBitVec (env2.load 0 360 8) = _
    rw [hraE]
  · show st''.data.regs.get64 .rsp = _
    rw [hm3.regs _ _ hrsp3]
    rfl
  · rw [hd3, ← bytesOf_congr hsrc]
    refine BytesAt.of_same hbytes fun i hi ↦ hsc _ fun h' ↦ ?_
    simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
    unfold scratch InRange at h'
    rw [ersp] at h'
    bv_omega
  · rw [hd3]; exact hso2
  · rw [hd3]; exact fun q hq ↦ hkd _ (hk1m _ hq)
  · show st''.data.regs.get64 .rbx = _
    rw [hm3.regs _ _ hrbx3]
    exact hrbxE
  · rw [hm3.regs _ _ (hkr3 q hq)]
    exact (hsvd.1 q (keptRegs_saved q hq)).trans (hm1.regs _ _ (hkr1 q hq))

end

end ProverX64V3Clmul.Runtime.ExecuteCopy
