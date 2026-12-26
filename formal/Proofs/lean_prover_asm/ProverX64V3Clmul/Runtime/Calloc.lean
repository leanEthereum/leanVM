module

public import ProverX64V3Clmul.Runtime.Common
public import NativeRustcX64.KeccakF.Bytes
public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import Bridge.ProverX64V3Clmul.Code.Witness.TablePadding2
public meta import Bridge.ProverX64V3Clmul.Code.Witness.TablePadding2

/-!
# `calloc` at a call site: a table's padding row

`<DerefTable as Table>::padding`, ingested as `ProverX64V3Clmul.Witness.TablePadding2`, returns a
`Vec` of 15 words, all zero, in the 24 bytes at `out` (RDI): it calls `calloc(120, 1)` through its
GOT slot, and on success writes the capacity `15`, the buffer and the length `15` to `out` and
returns `out`; on failure it calls `alloc::raw_vec::handle_error`, a stop entry.

`padding_spec` proves the whole function under `CallocSpec` (`Runtime/Alloc.lean`), the contract it
uses, as a `SpecOrStop`: it returns with the vector in `out` and `calloc`'s postcondition
(`CallocPost`) between the call's entry `m1` and its return `m2`, or reaches the stop entry.
-/

namespace ProverX64V3Clmul.Runtime.Padding

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Witness.TablePadding2
open ProverX64V3Clmul.Calib

@[expose] public section

/-- The state at entry: region 0 the 16 bytes below RSP and the return address, region 1 the 24
bytes at `out` (RDI), region 2 `calloc`'s GOT slot. -/
def entryS : SState :=
  (init [24, 24, 8] [(.rsp, .ptr 0 16), (.rdi, .ptr 1 0)] [] [] [(.label "calloc@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "calloc")

/-- The state at `calloc`'s return: region 0 as at entry, RSP 8 bytes into it, `out` in RBX. -/
def backS : SState := init [24, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

/-- The callee-saved registers. -/
def savedRegs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- `alloc::raw_vec::handle_error`'s label. -/
def handleError : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"

/-- The precondition, for the runtime `rt` with a stack budget `S` for `calloc` and its state `σ`:
the runtime's precondition with 16 more bytes of stack, the direction flag clear, `out` data memory
apart from the stack and from the runtime's memory, and `calloc`'s GOT slot. -/
def PadPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  let r := rspOf m; let out := reg m .rdi
  RtPre rt (S + 16) σ m ∧ m.df = false ∧ Mapped m.dmem out 24 ∧ NoWrap out 24 ∧
    Apart out 24 (r - BitVec.ofNat 64 (S + 16)) (S + 24) ∧ GotAt m (S + 16) [(out, 24)] ["calloc"] ∧
    ∀ i < 24, ¬ σ.own (out + BitVec.ofNat 64 i)

/-- The postcondition: `calloc(120, 1)` was called in a state `m1` with RSP 16 below the entry's and
memory changed only there, returned in `m2` with `CallocPost` and a nonzero buffer; `out` holds
the capacity `15`, the buffer and the length `15`, memory is `m2`'s elsewhere, RAX is `out` and
the callee-saved registers are the entry's. -/
def PadPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  let out := reg m .rdi
  ∃ m1 m2 : MachineData, reg m1 .rdi = 120#64 ∧ reg m1 .rsi = 1#64 ∧
    rspOf m1 = rspOf m - 16#64 ∧ SameOutside m.dmem m1.dmem (InRange (rspOf m - 16#64) 16) ∧
    CallocPost rt S σ m1 m2 ∧ reg m2 .rax ≠ 0 ∧
    SameOutside m2.dmem m'.dmem (InRange out 24) ∧ KeccakF.WordAt m'.dmem out 15#64 ∧
    KeccakF.WordAt m'.dmem (out + 8#64) (reg m2 .rax) ∧
    KeccakF.WordAt m'.dmem (out + 16#64) 15#64 ∧ reg m' .rax = out ∧
    ∀ q ∈ savedRegs, m'.regs.get64 q = m.regs.get64 q

end

set_option Elab.async false

sym_part head := exec b0 entryS
sym_part tst := exec b1 backS
sym_part fill := exec b2 tst.out
sym_part fail := exec b3 tst.out

public section

theorem head_exit : head.exit = .call "calloc" := by decide +kernel

theorem head_mem : head.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 8, 8, .reg .rbx⟩] := by decide +kernel

theorem head_regs : head.out.reg .rsp = some (.ptr 0 0) ∧ head.out.reg .rdi = some (.lit 120) ∧
    head.out.reg .rsi = some (.lit 1) ∧ head.out.reg .rbx = some (.ptr 1 0) ∧
    ∀ q ∈ savedRegs.tail, head.out.reg q = some (.reg q) := by decide +kernel

theorem tst_exit : tst.exit = .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0))
    label_2 := by decide +kernel

theorem fill_exit : fill.exit = .ret (.load 0 16 8) := by decide +kernel

theorem fill_mem : fill.out.mem =
    [⟨1, 16, 8, .lit 15⟩, ⟨1, 8, 8, .reg .rax⟩, ⟨1, 0, 8, .lit 15⟩] := by decide +kernel

theorem fill_regs : fill.out.reg .rsp = some (.ptr 0 ((16 + 8 : Nat) : Int)) ∧
    fill.out.reg .rax = some (.ptr 1 0) ∧ fill.out.reg .rbx = some (.load 0 8 8) ∧
    ∀ q ∈ savedRegs.tail, fill.out.reg q = some (.reg q) := by decide +kernel

theorem fail_exit : fail.exit = .call handleError := by decide +kernel

theorem tst_eval [Kraken.Labels] (m : MachineData) (regions : List (BitVec 64 × Nat))
    (vars : Nat → BitVec 64) (ret : BitVec 64) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval
      (Env.ofMachine m regions vars ret) = (NativeRustcX64.reg m .rax == 0) := by
  simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Env.ofMachine, NativeRustcX64.reg]

theorem label_2_eq : label_2Offset = b3Offset := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel

theorem savedRegs_saved : ∀ q ∈ savedRegs, calleeSaved q = true := by decide

theorem handleError_stop : handleError ∈ stopEntries := by decide

theorem sub_add_16 (r : BitVec 64) : r - 16#64 + BitVec.ofNat 64 16 = r :=
  BitVec.sub_add_cancel r 16#64

variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- A write that does not cover byte `o + i` of region `r` leaves the newest write there. -/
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

set_option maxHeartbeats 1000000 in
/-- **The padding meets its contract**, using `calloc`'s (`CallocSpec`). -/
theorem padding_spec (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {S : Nat}
    (hcal : CallocSpec rt S) (σ : RtState) :
    SpecOrStop (Kraken.label! entryLabel) (PadPre rt S σ) (PadPost rt S σ) := by
  intro m ⟨hrt, hdf, hom, honw, hoap, hgot, hono⟩
  rw [hp.label entry_at, entry_eq]
  have hst := hrt.1
  have hS := hst.1
  have hr := (rspOf m).isLt
  have hrtop := hst.2.1
  have hst16 : StackOk m 16 := Runtime.StackOk.mono hst (by omega)
  have hgl : ("calloc" : Label) ∈ ["calloc"] := List.mem_singleton_self _
  obtain ⟨-, hgnw, hgs, hga⟩ := hgot.1 "calloc" hgl
  have hgo := hga _ (List.mem_singleton_self _)
  dsimp only at hgo
  unfold NoWrap at honw hgnw
  have hr16 : (rspOf m - 16#64).toNat = (rspOf m).toNat - 16 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hrS : (rspOf m - BitVec.ofNat 64 (S + 16)).toNat = (rspOf m).toNat - (S + 16) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold Apart at hoap hgo hgs
  rw [hrS] at hoap hgs
  have hfm : Mapped m.dmem (rspOf m - 16#64) 24 := fun i hi ↦ by
    have := hst.2.2 (S + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 (S + 16) + BitVec.ofNat 64 (S + i) =
      rspOf m - 16#64 + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega] at this
  -- The environment at entry.
  let ret1 := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  let env := Env.ofMachine m [(rspOf m - 16#64, 24), (reg m .rdi, 24), (gotAddr "calloc", 8)]
    (fun _ ↦ 0) ret1
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨hfm, show NoWrap (rspOf m - 16#64) 24 by unfold NoWrap; rw [hr16]; omega⟩,
      ⟨hom, show NoWrap (reg m .rdi) 24 by unfold NoWrap; omega⟩,
      ⟨hgot.mapped hgl, show NoWrap (gotAddr "calloc") 8 by unfold NoWrap; omega⟩, trivial⟩ ?_
    refine .cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    · rcases List.mem_cons.mp he with rfl | he
      · show Apart (rspOf m - 16#64) 24 (reg m .rdi) 24
        unfold Apart; rw [hr16]; omega
      · rw [List.mem_singleton] at he; subst he
        show Apart (rspOf m - 16#64) 24 (gotAddr "calloc") 8
        unfold Apart; rw [hr16]; omega
    · rw [List.mem_singleton] at he; subst he
      show Apart (reg m .rdi) 24 (gotAddr "calloc") 8
      unfold Apart; omega
  have hm : Match env entryS m := by
    have hb := match_ofMachine (m := m)
      (regions := [(rspOf m - 16#64, 24), (reg m .rdi, 24), (gotAddr "calloc", 8)])
      (vars := fun _ ↦ 0) (ret := ret1) (sregions := [24, 24, 8])
      (known := [(.rsp, .ptr 0 16), (.rdi, .ptr 1 0)]) (labels := []) (bounds := [])
      (aliases := [(.label "calloc@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨(sub_add_16 _).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial
      ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hb.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "calloc")
    intro i hi
    simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
      using hgot.byte hgl hi
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_then (R := fun st ↦ Match env head.out st.data ∧
      PcOk env head.exit (Host.addrOf (k + b0Offset + b0.length)) st) hk0 head.run hwf
    (fun _ _ ↦ rfl) hm fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st ⟨hm1, hpc⟩ hdf1 ↦ ?_
  rw [head_exit] at hpc
  obtain ⟨hrsp1, hrdi1, hrsi1, hrbx1, hkr1⟩ := head_regs
  have ersp : rspOf st.data = rspOf m - 16#64 := by
    show st.data.regs.get64 .rsp = _
    rw [hm1.regs _ _ hrsp1]; exact BitVec.add_zero _
  have erbx : reg st.data .rbx = reg m .rdi := by
    show st.data.regs.get64 .rbx = _
    rw [hm1.regs _ _ hrbx1]; exact BitVec.add_zero _
  have hb0 : env.regions[0]? = some (rspOf m - 16#64, 24) := rfl
  -- What the entry block writes: the saved RBX and the return address, below RSP.
  have hso1 : SameOutside m.dmem st.data.dmem (InRange (rspOf m - 16#64) 16) := by
    intro q hq
    refine hm1.get?_mem0 hwf fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [head_mem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hbs <;> unfold InRange <;> simp only at h1 h2 <;> bv_omega
  have hrbxw : BytesAt st.data.dmem (rspOf m - 16#64 + BitVec.ofNat 64 8)
      ((List.range 8).map (byteOf ((Sym.reg .rbx).eval env))) :=
    hm1.bytesAt_write hb0 (by decide) fun i hi ↦ by
      rw [head_mem]
      exact findWrite_skip (by simp only; omega) (findWrite_head hi)
  have hk1m : Kept m.dmem st.data.dmem := hm1.kept hwf
  have hpre : RtPre rt S σ st.data :=
    RtPre.of_push (j := 16) hrt ersp hk1m hso1
  have erdi : reg st.data .rdi = 120#64 := by
    show st.data.regs.get64 .rdi = _
    rw [hm1.regs _ _ hrdi1]; rfl
  have ersi : reg st.data .rsi = 1#64 := by
    show st.data.regs.get64 .rsi = _
    rw [hm1.regs _ _ hrsi1]; rfl
  refine call_then hpc (hcal σ) ⟨hpre, by rw [erdi, ersi]; decide, hdf1.trans hdf⟩ fun st' hpc' hrsp' ⟨hcp, _⟩ ↦ ?_
  obtain ⟨σ', ⟨⟨hsv, -, -, hso, -⟩, -⟩, -⟩ := id hcp
  have ersp' : rspOf st'.data = rspOf m - 16#64 + 8#64 := by rw [hrsp', ersp]
  -- The frame above `calloc`'s return address is as the entry block left it.
  have hfr : ∀ q, InRange (rspOf m - 8#64) 16 q → st'.data.dmem.get? q = st.data.dmem.get? q := by
    intro q hq
    refine hso q fun h' ↦ ?_
    rcases h' with h' | h' | h' | h'
    · refine hrt.2.2.2.1 q ?_ h'
      unfold scratchRet InRange at hq ⊢
      bv_omega
    · unfold scratch InRange at h' hq
      rw [ersp] at h'
      bv_omega
    · exact h'
    · have hq' : (st.data.dmem.get? q).isSome := by
        by_cases hlo : InRange (rspOf m) 8 q
        · refine hk1m _ ?_
          have := hst.2.2 (S + 16 + (q - rspOf m).toNat) (by unfold InRange at hlo; omega)
          rwa [show rspOf m - BitVec.ofNat 64 (S + 16) +
              BitVec.ofNat 64 (S + 16 + (q - rspOf m).toNat) = q by
            unfold InRange at hlo; bv_omega] at this
        · refine hk1m _ ?_
          have := hfm (8 + (q - (rspOf m - 8#64)).toNat) (by unfold InRange at hq hlo; bv_omega)
          rwa [show rspOf m - 16#64 + BitVec.ofNat 64 (8 + (q - (rspOf m - 8#64)).toNat) = q by
            unfold InRange at hq; bv_omega] at this
      rw [Option.isNone_iff_eq_none] at h'
      rw [h'] at hq'
      exact absurd hq' (by decide)
  -- The environment at `calloc`'s return.
  let ret3 := (Host.addrOf (k + b3Offset + b3.length)).toBitVec
  let env2 := Env.ofMachine st'.data [(stackBelow m 16, 16 + 8), (reg m .rdi, 24)] (fun _ ↦ 0) ret3
  have hkm2 : ∀ q, ¬ σ.own q → (m.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome :=
    fun q ho hq ↦ hsv.2 _ (fun h ↦ h.elim ho False.elim) (hk1m _ hq)
  have hwf2 : env2.WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ hkm2 _ (hrt.2.2.2.1 _ (by
      rw [show (stackBelow m 16, 16 + 8).1 + BitVec.ofNat 64 i = rspOf m - BitVec.ofNat 64 (S + 16) + BitVec.ofNat 64 (S + i) by
        apply BitVec.eq_of_toNat_eq
        simp only [stackBelow, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega]
      exact inRange_add (by omega) (by omega))) (hfm i hi), show NoWrap (rspOf m - 16#64) 24 by
      unfold NoWrap; rw [hr16]; omega⟩, ⟨fun i hi ↦ hkm2 _ (hono i hi) (hom i hi), show NoWrap (reg m .rdi) 24 by
      unfold NoWrap; omega⟩, trivial⟩ (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    rw [List.mem_singleton] at he; subst he
    show Apart (rspOf m - 16#64) 24 (reg m .rdi) 24
    unfold Apart; rw [hr16]; omega
  have erbx' : reg st'.data .rbx = reg m .rdi := (hsv.1 .rbx rfl).trans erbx
  have hm2 : Match env2 backS st'.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨ersp', (erbx'.trans (BitVec.add_zero _).symm), trivial⟩
      trivial trivial trivial
  have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hpc1 : st'.pc = Host.addrOf (k + b1Offset) := by rw [hpc', Nat.add_assoc, b0_next]
  refine exec_at hk1 tst.run hwf2 (fun _ h ↦ by rw [tst_exit] at h; cases h) hpc1 hm2
    fun st2 hm3 hpc2 ↦ ?_
  rw [tst_exit] at hpc2
  simp only [PcOk] at hpc2
  have ht : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env2 =
      (NativeRustcX64.reg st'.data .rax == 0) := tst_eval _ _ _ _
  by_cases hz : reg st'.data .rax = 0
  · -- `calloc` failed: on to `handle_error`.
    replace hpc2 : st2.pc = Host.addrOf (k + b3Offset) := by
      simp only [ht, hz, beq_self_eq_true, ↓reduceIte] at hpc2
      rw [hpc2, hp.label label_2_at, label_2_eq]
    have hk3 : b3.IsInfixAt Host.prog (k + b3Offset) := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine exec_at hk3 fail.run hwf2 (fun _ _ ↦ rfl) hpc2 hm3 fun st3 _ hpc3 ↦ .done _ (.inr ?_)
    rw [fail_exit] at hpc3
    exact ⟨handleError, handleError_stop, hpc3.1⟩
  · -- `calloc` succeeded: fill `out` and return.
    replace hpc2 : st2.pc = Host.addrOf (k + b2Offset) := by
      simp only [ht, beq_iff_eq, hz, ↓reduceIte] at hpc2
      rw [hpc2, Nat.add_assoc, b1_next]
    have hk2 : b2.IsInfixAt Host.prog (k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine exec_at hk2 fill.run hwf2 (fun _ h ↦ by rw [fill_exit] at h; cases h) hpc2 hm3
      fun st3 hm4 hpc3 ↦ .done _ (.inl ?_)
    rw [fill_exit] at hpc3
    obtain ⟨hrsp4, hrax4, hrbx4, hkr4⟩ := fill_regs
    have hb1 : env2.regions[1]? = some (reg m .rdi, 24) := rfl
    have hw : ∀ o (v : Sym), o + 8 ≤ 24 →
        (∀ i < 8, findWrite 1 (o + i) fill.out.mem = some (v, i)) →
        KeccakF.WordAt st3.data.dmem (reg m .rdi + BitVec.ofNat 64 o) (v.eval env2) :=
      fun o v ho h ↦ hm4.bytesAt_write hb1 ho h
    refine ⟨?_, ?_, st.data, st'.data, erdi, ersi, ersp, hso1, hcp, hz, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [PcOk] at hpc3
      rw [hpc3]
      exact load_ret (F := 16) (rest := [(reg m .rdi, 24)]) hst16 fun j hj ↦ by
        rw [hfr _ (by unfold InRange; bv_omega)]
        exact hso1 _ fun h' ↦ by unfold InRange at h'; bv_omega
    · show st3.data.regs.get64 .rsp = _
      rw [hm4.regs _ _ hrsp4]
      exact frame_rsp (m := st'.data) (rest := [(reg m .rdi, 24)]) 16 8
    · intro q hq
      refine hm4.get?_mem0 hwf2 fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
      rw [fill_mem] at hw'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> cases hbs <;> unfold InRange <;> simp only at h1 h2 <;>
        bv_omega
    · have := hw 0 (.lit 15) (by decide) fun i hi ↦ by
        rw [fill_mem]
        exact findWrite_skip (by simp only; omega) (findWrite_skip (by simp only; omega)
          (findWrite_head hi))
      rw [show (Sym.lit 15).eval env2 = 15#64 from rfl] at this
      simpa using this
    · exact hw 8 (.reg .rax) (by decide) fun i hi ↦ by
        rw [fill_mem]
        exact findWrite_skip (by simp only; omega) (findWrite_head hi)
    · exact hw 16 (.lit 15) (by decide) fun i hi ↦ by
        rw [fill_mem]
        exact findWrite_head hi
    · show st3.data.regs.get64 .rax = _
      rw [hm4.regs _ _ hrax4]
      exact BitVec.add_zero _
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · show st3.data.regs.get64 .rbx = _
        rw [hm4.regs _ _ hrbx4]
        refine KeccakF.load_of_wordAt (BytesAt.of_same hrbxw fun i hi ↦ ?_)
        simp only [List.length_map, List.length_range] at hi
        refine hfr _ ?_
        show InRange (rspOf m - 8#64) 16 (rspOf m - 16#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
        rw [show rspOf m - 16#64 + BitVec.ofNat 64 8 + BitVec.ofNat 64 i =
          rspOf m - 8#64 + BitVec.ofNat 64 i by bv_omega]
        exact inRange_add (by decide) (by omega)
      · rw [hm4.regs _ _ (hkr4 q hq')]
        exact (hsv.1 q (savedRegs_saved q hq)).trans (hm1.regs _ _ (hkr1 q hq'))

end

end ProverX64V3Clmul.Runtime.Padding
