module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.ExecE
public import NativeRustcVm.KeccakGkr.Open
public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Exit
public import NativeRustcVmX64.Arrays.Common
public import NativeRustcVm.Top.Same
public meta import NativeRustcVmX64.KeccakGkr.KeccakOpen.ExecE

/-! # The two slot rows of `keccak_open` -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.KeccakOpen NativeRustcVmX64.KeccakGkr
open NativeVm.Model LeanVM.Protocol.Verifier
open NativeRustcVm (Region EWsAt WordAt EWAt InAny)
open NativeRustcVm.KeccakGkr (claimBytes weightsBytes weightsOff eqOff rowsOff wordEqOff outBytes)

@[expose] public section

abbrev rowClaimS (p : Nat) : SState :=
  init [280, 768] [(.rsp, .ptr 0 8)] [] [] [(.load 0 (p + 8) 8, 1, 0)]

end

set_option Elab.async false

sym_block run_b10 := exec b10 midS
sym_block run_b11 := exec b11 (rowClaimS 96)
sym_block run_b12 := exec b12 (rowClaimS 16)
sym_block run_b13 := exec b13 (argsS [] [])
sym_block run_b14 := exec b14 midS

@[expose] public section

/-- Machine state after the slot equality kernel, before the two row calls. -/
structure SlotsInput (a : Region) (inst : Array EW) (x : OpenData) (m0 d : MachineData) : Prop where
  body : Body m0 d
  ts : TStateAt d.dmem (tA m0) a x.state
  out : NativeRustcVm.KeccakGkr.KeccakOutAt d.dmem (oA m0) x.pt x.sl
  ptSize : x.pt.size = inst.size + qkeccakSlotBits
  slotsAt : EWsAt d.dmem (slotsA m0) (x.slotWeights inst).toList
  rbx : reg d .rbx = off (reg m0 .rcx) 288
  rbp : reg d .rbp = x.value.c0.toBitVec
  r12 : reg d .r12 = openScratch m0
  r13 : reg d .r13 = x.value.c1.toBitVec
  r14 : reg d .r14 = slotsA m0
  r15 : reg d .r15 = 1#64
  firstLen : frameWord m0 d 24 1#64
  ptPtr : frameWord m0 d 32 (off (oA m0) 8)
  packSize : frameWord m0 d 48 (BitVec.ofNat 64 (inst.size - 4))
  outPtr : frameWord m0 d 64 (oA m0)
  claimPoint : frameWord m0 d 72 (off (reg m0 .r8) 288)
  gamma1 : frameWord m0 d 80 x.gamma.c1.toBitVec
  gamma0 : frameWord m0 d 88 x.gamma.c0.toBitVec
  claimPtr : frameWord m0 d 96 (reg m0 .r8)
  instSize : frameWord m0 d 104 (BitVec.ofNat 64 inst.size)
  slicesPtr : frameWord m0 d 176 (off (oA m0) 584)
  instPtr : frameWord m0 d 184 (reg m0 .rsi)

end

section
variable [Labels] {m0 d d' : MachineData} {a : Region} {s : TState}
  {inst inputWeights : Array EW} {first claim : KeccakClaimW}

omit [Labels] in
private theorem frame_load {rest : List (BitVec 64 × Nat)} {ret v : BitVec 64} {o : Nat}
    (h : frameWord m0 d o v) :
    (frameEnv m0 d F rest (fun _ ↦ 0) ret).load 0 (o + 8) 8 = v :=
  NativeRustcVmX64.Arrays.load_word h

private theorem frame_word {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} {o : Nat} {x : Sym}
    (hm : Match (frameEnv m0 d F rest (fun _ ↦ 0) ret) S d')
    (hle : o + 16 ≤ 280)
    (hw : ∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (x, i)) :
    frameWord m0 d' o (x.eval (frameEnv m0 d F rest (fun _ ↦ 0) ret)) :=
  wordAt_write hm rfl hle hw

private theorem frameWord_block {rest : List (BitVec 64 × Nat)} {ret v : BitVec 64}
    {S : SState} {o : Nat}
    (hwf : (frameEnv m0 d F rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d F rest (fun _ ↦ 0) ret) S d')
    (hin : writesIn S = true) (hle : o + 16 ≤ 280)
    (hmiss : ∀ w ∈ S.mem, w.r = 0 → w.off + w.n ≤ o + 8 ∨ o + 16 ≤ w.off)
    (h : frameWord m0 d o v) : frameWord m0 d' o v := by
  refine bytesAt_congr h fun i hi ↦ ?_
  rw [NativeRustcVm.length_wordBytes] at hi
  change d'.dmem.get? (off (off (fbA m0) (o + 8)) i) =
    d.dmem.get? (off (off (fbA m0) (o + 8)) i)
  rw [off_off]
  exact hm.get?_mem0 hwf (not_written0 hwf hm hin (by unfold F; omega) fun w hw hr ↦ by
    rcases hmiss w hw hr with hh | hh
    · exact .inl (by omega)
    · exact .inr (by omega))

omit [Labels] in
private theorem frameWord_call {S o : Nat} {v : BitVec 64} {W : BitVec 64 → Prop}
    (hs : StackOk m0 N) (hb : BodyAt m0 0 d) (hle : F + S ≤ N) (ho : o + 16 ≤ 280)
    (hso : NativeRustcVm.SameOutside d.dmem d'.dmem
      (fun q ↦ NativeRustcVm.InRange (stackBelow d S) S q ∨ W q))
    (hW : ∀ q, W q → ¬ NativeRustcVm.InRange (fbA m0) 280 q)
    (h : frameWord m0 d o v) : frameWord m0 d' o v := by
  refine bytesAt_congr h fun i hi ↦ hso _ ?_
  rw [NativeRustcVm.length_wordBytes] at hi
  have hn := frame_noWrap hs (F := F) (by decide)
  have hh : NativeRustcVm.InRange (fbA m0) 280
      (off (fbA m0) (o + 8) + BitVec.ofNat 64 i) := by
    change NativeRustcVm.InRange (fbA m0) 280 (off (off (fbA m0) (o + 8)) i)
    rw [off_off]
    exact inRange_off_self (by omega) (by unfold NativeRustcVm.NoWrap at hn; omega)
  rintro (hc | hw)
  · have hsp : rspOf d = fbA m0 := by simpa only [off_zero] using hb.fr.sp
    exact (inRange_callee hsp hs.2.1 hs.1 hle hc).2 hh
  · exact hW _ hw hh

private theorem regionFromStack {w : Region}
    (h : PreOk a s inst first claim inputWeights m0)
    (hw : w ∈ openWrites m0 ∨ w ∈ reads a inst m0) :
    NativeRustcVm.Apart w.addr w.size (stackBelow m0 N) (N + 8) :=
  hw.elim (Areas.apart_stack h.areas) (fun hr ↦ (Areas.stack_read h.areas hr).symm)

private theorem regionOk {w : Region}
    (h : PreOk a s inst first claim inputWeights m0) (hb : Body m0 d)
    (hw : w ∈ openWrites m0 ∨ w ∈ reads a inst m0) : w.Ok d.dmem := by
  have hh := Areas.ok h.areas (List.mem_append.mpr hw)
  exact ⟨Mapped.keeps hh.1 hb.fr.kept, hh.2⟩

private theorem region_frame_wf {w : Region} {ret : BitVec 64}
    (h : PreOk a s inst first claim inputWeights m0) (hb : Body m0 d)
    (hw : w ∈ openWrites m0 ∨ w ∈ reads a inst m0) :
    (frameEnv m0 d F [(w.addr, w.size)] (fun _ ↦ 0) ret).WF :=
  frame_wf ⟨Mapped.keeps (frame_mapped h.stack (by decide)) hb.fr.kept,
      frame_noWrap (F := F) h.stack (by decide)⟩
    (by intro z hz; rcases List.mem_singleton.mp hz with rfl; exact regionOk h hb hw)
    (List.pairwise_pair.mpr (apart_frame (regionFromStack h hw) h.stack.1 (by decide)).symm)

private theorem block_same {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {S : SState} {w : Region}
    (h : PreOk a s inst first claim inputWeights m0)
    (hw : w ∈ openWrites m0 ∨ w ∈ reads a inst m0)
    (hwf : (frameEnv m0 d F rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d F rest (fun _ ↦ 0) ret) S d')
    (honly : FrameOnly S) : NativeRustcVm.Layout.Same d.dmem d'.dmem w.addr w.size := by
  have hop := Areas.ok h.areas (List.mem_append.mpr hw)
  have hap := apart_frame (regionFromStack h hw) h.stack.1 (show F ≤ N by decide)
  intro i hi
  apply hm.get?_mem0 hwf
  intro hW
  have hf := written_frame hwf honly hW
  exact not_inRange_of_apart hap hop.2 (frame_noWrap (F := F) h.stack (by decide))
    (inRange_off_self hi (by have hn := hop.2; unfold NativeRustcVm.NoWrap at hn; omega)) (inRange_mono hf (by decide))

private theorem region_not_of_stack {w : Region} {q : BitVec 64}
    (h : PreOk a s inst first claim inputWeights m0)
    (hw : w ∈ openWrites m0 ∨ w ∈ reads a inst m0) (hq : w.Holds q) :
    ¬NativeRustcVm.InRange (stackBelow m0 N) N q := by
  have hn := (Areas.ok h.areas (List.mem_append.mpr hw)).2
  intro hs
  exact not_inRange_of_apart (regionFromStack h hw).symm (noWrap_stackBelow h.stack) hn
    (inRange_mono hs (Nat.le_add_right N 8)) hq

private theorem keptRead (h : PreOk a s inst first claim inputWeights m0) (hb : Body m0 d)
    {r : Region} (hr : r ∈ reads a inst m0) : NativeRustcVm.Layout.Same m0.dmem d.dmem r.addr r.size := by
  intro i hi
  have hn := (Areas.ok h.areas (List.mem_append_right _ hr)).2
  exact read_kept h hb.same hr (inRange_off_self hi
    (by unfold NativeRustcVm.NoWrap at hn; omega))

private theorem claimLength {c : KeccakClaimW} {p : BitVec 64}
    (h : PreOk a s inst first claim inputWeights m0) (hb : Body m0 d)
    (hp : (⟨p, claimBytes⟩ : Region) ∈ reads a inst m0)
    (hc : NativeRustcVm.KeccakGkr.ClaimAt m0.dmem p c) :
    WordAt d.dmem (off p 280) c.point.size.toUInt64 := by
  have hw := hc.2.2.2.1
  rw [Array.length_toList] at hw
  exact NativeRustcVm.Layout.WordAt.of_same hw ((keptRead h hb hp).sub (o := 280) (k := 8) (by change 280 + 8 ≤ claimBytes; decide)) (by decide)

private theorem claim_match {p : BitVec 64} {o : Nat}
    (hb : Body m0 d) (hp : frameWord m0 d o p) :
    Match (frameEnv m0 d F [(p, claimBytes)] (fun _ ↦ 0) 0) (rowClaimS o) d := by
  refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial ⟨?_, trivial⟩
  simp only [Sym.eval, frame_load hp, Env.base_ofMachine_eq, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some]
  change p = p + 0#64
  rw [BitVec.add_zero]

omit [Labels] in
private theorem point_length {p : BitVec 64} {n : Nat}
    (hw : WordAt d.dmem (off p 280) n.toUInt64) :
    (frameEnv m0 d F [(p, claimBytes)] (fun _ ↦ 0) 0).load 1 280 8 = BitVec.ofNat 64 n :=
  NativeRustcVmX64.Arrays.load_word hw

omit [Labels] in
private theorem plus_negFour {n : Nat} (h : 4 ≤ n) :
    BitVec.ofNat 64 n + 18446744073709551612#64 = BitVec.ofNat 64 (n - 4) := by
  have h' : n - 4 + 4 = n := by omega
  rw [← h', BitVec.ofNat_add]
  have hcancel : (4#64 : BitVec 64) + 18446744073709551612#64 = 0 := by decide
  rw [BitVec.add_assoc, hcancel, Nat.add_sub_cancel]
  exact BitVec.add_zero _

omit [Labels] in
private theorem sub_pack {n : Nat} :
    BitVec.ofNat 64 (n - 4 + 1) - BitVec.ofNat 64 (n - 4) = 1#64 := by
  rw [BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]

omit [Labels] in
private theorem shift_point (n : Nat) :
    (BitVec.ofNat 64 n <<< 4) = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

omit [Labels] in
private theorem suffix_at {w : BitVec 64} {xs : Array EW} (h : EWsAt d.dmem w xs.toList) (i : Nat) :
    EWsAt d.dmem (off w (16 * i)) (xs.extract i xs.size).toList := by
  rw [Array.toList_extract, List.extract_eq_take_drop]
  have hlen : (xs.toList.drop i).length = xs.size - i := by simp
  rw [← hlen, List.take_length]
  exact h.drop i


omit [Labels] in
private theorem keptTs {x : OpenData} (ht : TStateAt d.dmem (tA m0) a x.state)
    (hk : Keeps d.dmem d'.dmem)
    (hs : NativeRustcVm.Layout.Same d.dmem d'.dmem (tA m0) tstateBytes)
    (hp : NativeRustcVm.Layout.Same d.dmem d'.dmem a.addr a.size) :
    TStateAt d'.dmem (tA m0) a x.state := by
  apply ht.frame hk (R := fun q ↦
    ¬NativeRustcVm.InRange (tA m0) tstateBytes q ∧ ¬a.Holds q) (fun _ h ↦ h)
  intro q hq
  by_cases ht : NativeRustcVm.InRange (tA m0) tstateBytes q
  · obtain ⟨i, hi, rfl⟩ := NativeRustcVm.InRange.exists ht
    exact hs i hi
  · have ha : a.Holds q := by by_contra hn; exact hq ⟨ht, hn⟩
    obtain ⟨i, hi, rfl⟩ := NativeRustcVm.InRange.exists ha
    exact hp i hi

private structure ClaimSetup (a : Region) (inst : Array EW) (x : OpenData) (m0 d : MachineData) :
    Prop where
  body : Body m0 d
  ts : TStateAt d.dmem (tA m0) a x.state
  out : NativeRustcVm.KeccakGkr.KeccakOutAt d.dmem (oA m0) x.pt x.sl
  ptSize : x.pt.size = inst.size + qkeccakSlotBits
  rbx : reg d .rbx = BitVec.ofNat 64 inst.size
  rbp : reg d .rbp = x.value.c0.toBitVec
  rax : reg d .rax = BitVec.ofNat 64 (inst.size - 4 + 1)
  rcx : reg d .rcx = BitVec.ofNat 64 (inst.size - 4)
  rdx : reg d .rdx = 1#64
  r13 : reg d .r13 = x.value.c1.toBitVec
  r15 : reg d .r15 = 1#64
  firstPtr : frameWord m0 d 16 (reg m0 .rcx)
  ptPtr : frameWord m0 d 32 (off (oA m0) 8)
  outPtr : frameWord m0 d 64 (oA m0)
  claimPoint : frameWord m0 d 72 (off (reg m0 .r8) 288)
  gamma1 : frameWord m0 d 80 x.gamma.c1.toBitVec
  gamma0 : frameWord m0 d 88 x.gamma.c0.toBitVec
  claimPtr : frameWord m0 d 96 (reg m0 .r8)
  instSize : frameWord m0 d 104 (BitVec.ofNat 64 inst.size)
  slicesPtr : frameWord m0 d 176 (off (oA m0) 584)
  instPtr : frameWord m0 d 184 (reg m0 .rsi)

end

section
variable [Host] {k : Nat}
variable {m0 : MachineData} {a : Region} {s : TState} {inst inputWeights : Array EW}
  {first claim : KeccakClaimW}

omit [Host] in
private theorem get64_reg {d : MachineData} {r : Reg64} : d.regs.get64 r = reg d r := rfl

omit [Host] in
private theorem mem_word {d d' : MachineData} {j : Nat} {w : BitVec 64}
    (he : d'.dmem = d.dmem) (hw : frameWord m0 d j w) : frameWord m0 d' j w :=
    by unfold frameWord at hw ⊢; rw [he]; exact hw

private theorem claim_checks (hp : Placed code k) (h : PreOk a s inst first claim inputWeights m0)
    {x : OpenData} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b10Offset))
    (hI : RowsInput a inst x m0 st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b13Offset) ∧
      ClaimSetup a inst x m0 u.data) st := by
  have hmin := h.instMin
  have hmax := h.instMax
  have hlen : BitVec.ofNat 64 (inst.size - 4 + 1) < 31#64 := by
    rw [BitVec.lt_def, toNat_ofNat_lt (by omega), show (31#64).toNat = 31 by decide]
    omega
  have hfit : BitVec.ofNat 64 (inst.size - 4) ≤ BitVec.ofNat 64 (inst.size - 4 + 1) := by
    rw [BitVec.le_def, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    omega
  have hf10 := frame_only_wf h.stack hI.body.fr.kept (vs := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b10_in_code (by simp [b10]) hp) run_b10 hf10 nofun hpc
    (mid_match hI.body) fun u hu hpu ↦ ?_
  have hb10 : Body m0 u.data := hI.body.frameBlock h.stack hf10 hu (by decide +kernel) (by decide +kernel)
  have hd10 := hu.dmem_eq hf10 (by decide +kernel)
  have hr10 (r : Reg64) : reg u.data r = reg st.data r := by
    have he : ∀ r : Reg64, (after b10 midS).reg r = some (.reg r) ∨ r = .rsp := by
      intro r; cases r <;> decide +kernel
    by_cases hsp : r = .rsp
    · subst r
      exact hb10.fr.sp.trans hI.body.fr.sp.symm
    · exact hu.regs r (.reg r) ((he r).resolve_right hsp)
  have hbx : reg u.data .rbx = BitVec.ofNat 64 inst.size := (hr10 _).trans hI.rbx
  have hlen10 : ¬ (BitVec.ofNat 64 inst.size).toNat < (4#64).toNat := by
    rw [toNat_ofNat_lt (by omega), show (4#64).toNat = 4 by decide]
    omega
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs,
    hI.rbx, BitVec.ult_eq_decide, decide_eq_false hlen10, Bool.false_eq_true, ↓reduceIte] at hpu
  have hpc11 : u.pc = Host.addrOf (k + b11Offset) := by
    rw [hpu, Nat.add_assoc, b10_next]
  have hq : (⟨reg m0 .r8, claimBytes⟩ : Region) ∈ reads a inst m0 := by simp
  have hf : (⟨reg m0 .rcx, claimBytes⟩ : Region) ∈ reads a inst m0 := by simp
  have hcp : frameWord m0 u.data 96 (reg m0 .r8) := by
    unfold frameWord
    rw [show u.data.dmem = st.data.dmem from hd10]
    exact hI.claimPtr
  have hwf11 := region_frame_wf h hb10 (.inr hq) (ret := 0)
  have hqLen := point_length (m0 := m0) (claimLength h hb10 hq h.claimAt)
  rw [h.claimSize] at hqLen
  refine exec_at (infix_of b11_in_code (by simp [b11]) hp) run_b11 hwf11 nofun hpc11
    (claim_match hb10 hcp) fun v hv hpv ↦ ?_
  have frame11 : FrameOnly (after b11 (rowClaimS 96)) := by unfold FrameOnly; decide +kernel
  have hb11 : Body m0 v.data := hb10.frameBlock h.stack hwf11 hv (by decide +kernel) frame11
  have hkeep {o : Nat} {w : BitVec 64} (ho : o ∈ [16, 32, 80, 88, 96, 104, 184])
      (hw : frameWord m0 st.data o w) : frameWord m0 v.data o w := by
    have hmiss : ∀ o ∈ [16, 32, 80, 88, 96, 104, 184],
        ∀ w ∈ (after b11 (rowClaimS 96)).mem, w.r = 0 →
          w.off + w.n ≤ o + 8 ∨ o + 16 ≤ w.off := by decide +kernel
    refine frameWord_block hwf11 hv (by decide +kernel) (by simp at ho; omega) (hmiss o ho) ?_
    unfold frameWord at hw ⊢
    rw [show u.data.dmem = st.data.dmem from hd10]
    exact hw
  have hqSmall : (BitVec.ofNat 64 (inst.size - 4 + 1)).ult 31#64 = true :=
    by rw [BitVec.ult_eq_decide, decide_eq_true_iff]; exact hlen
  have hnoBorrow : (BitVec.ofNat 64 (inst.size - 4 + 1)).ult
      (BitVec.ofNat 64 (inst.size - 4)) = false := by
    rw [BitVec.ult_eq_decide]; exact decide_eq_false (not_lt_of_ge hfit)
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs,
    hqLen, hbx, plus_negFour hmin, hqSmall, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hnoBorrow] at hpv
  have hpc12 : v.pc = Host.addrOf (k + b12Offset) := by
    rw [hpv, Nat.add_assoc, b11_next]
  have hx13 : reg v.data .r13 = x.value.c1.toBitVec :=
    (hv.regs .r13 (.reg .r12) (by decide +kernel)).trans ((hr10 _).trans hI.r12)
  have hx15 : reg v.data .r15 = 1#64 := by
    rw [NativeRustcX64.reg, hv.regs .r15 _ rfl]
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs,
      hbx, plus_negFour hmin, hqLen, hqSmall, Bool.not_true, Bool.false_eq_true, ↓reduceIte, sub_pack]
  have hcx : reg v.data .rcx = BitVec.ofNat 64 (inst.size - 4) := by
    rw [NativeRustcX64.reg, hv.regs .rcx _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, hbx, plus_negFour hmin]
  have hw72 : frameWord m0 v.data 72 (off (reg m0 .r8) 288) := by
    have hw := frame_word hv (o := 72) (x := (.ite (.cmp .ult .W64 (.load 1 280 8) (.lit 31))
          (.bin .add .W64 (.lit 288) (.load 0 104 8)) (.lit 8)))
      (by decide) (by decide +kernel)
    simpa only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hqLen, hqSmall,
      Bool.true_eq, ↓reduceIte, frame_load hcp, BitVec.add_comm] using hw
  have hw64 : frameWord m0 v.data 64 (oA m0) := by
    have hw := frame_word hv (o := 64) (x := (.reg .r14))
      (by decide) (by decide +kernel)
    exact ((hr10 .r14).trans hI.r14) ▸ hw
  have hw176 : frameWord m0 v.data 176 (off (oA m0) 584) := by
    have hw := frame_word hv (o := 176) (x := (.reg .r15))
      (by decide) (by decide +kernel)
    exact ((hr10 .r15).trans hI.r15) ▸ hw
  have hwf12 := region_frame_wf h hb11 (.inr hf) (ret := 0)
  have hfLen := point_length (m0 := m0) (claimLength h hb11 hf h.firstAt)
  rw [h.firstSize] at hfLen
  refine exec_at (infix_of b12_in_code (by simp [b12]) hp) run_b12 hwf12 nofun hpc12
    (claim_match hb11 (hkeep (by simp) hI.firstPtr)) fun z hz hpz ↦ ?_
  have hb12 : Body m0 z.data := hb11.frameBlock h.stack hwf12 hz (by decide +kernel) (by decide +kernel)
  have hd12 : z.data.dmem = v.data.dmem := hz.dmem_eq hwf12 (by decide +kernel)
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs,
    hfLen, hcx, hqSmall, ↓reduceIte, hnoBorrow, Bool.false_eq_true] at hpz
  have hpc13 : z.pc = Host.addrOf (k + b13Offset) := by rw [hpz, Nat.add_assoc, b12_next]
  have hout := NativeRustcVm.Top.KeccakOutAt.of_same ((show u.data.dmem = st.data.dmem from hd10).symm ▸ hI.out)
    (block_same h (w := ⟨oA m0, outBytes⟩) (.inl (.tail _ (.head _))) hwf11 hv frame11)
  have hts := keptTs (x := x) ((show u.data.dmem = st.data.dmem from hd10).symm ▸ hI.ts) (hv.kept hwf11)
    (block_same h (w := ⟨tA m0, tstateBytes⟩) (.inl (.head _)) hwf11 hv frame11)
    (block_same h (w := a) (.inr (.head _)) hwf11 hv frame11)
  refine .done _ ⟨hpc13, ⟨hb12, (show z.data.dmem = v.data.dmem from hd12).symm ▸ hts, (show z.data.dmem = v.data.dmem from hd12).symm ▸ hout, hI.ptSize, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    mem_word hd12 (hkeep (by simp) hI.firstPtr), mem_word hd12 (hkeep (by simp) hI.ptPtr), mem_word hd12 (hw64), mem_word hd12 (hw72),
    mem_word hd12 (hkeep (by simp) hI.gamma1), mem_word hd12 (hkeep (by simp) hI.gamma0),
    mem_word hd12 (hkeep (by simp) hI.claimPtr), mem_word hd12 (hkeep (by simp) hI.instSize),
    mem_word hd12 (hw176), mem_word hd12 (hkeep (by simp) hI.instPtr)⟩⟩
  · exact (hz.regs .rbx _ rfl).trans ((hv.regs .rbx _ rfl).trans hbx)
  · exact (hz.regs .rbp _ rfl).trans
      ((hv.regs .rbp _ rfl).trans ((hr10 _).trans hI.rbp))
  · exact (hz.regs .rax _ rfl).trans hfLen
  · exact (hz.regs .rcx _ rfl).trans hcx
  · rw [NativeRustcX64.reg, hz.regs .rdx _ rfl]
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs,
      hcx, hfLen, hqSmall, ↓reduceIte, sub_pack]
  · exact (hz.regs .r13 _ rfl).trans hx13
  · exact (hz.regs .r15 _ rfl).trans hx15

private theorem args_match {d : MachineData} {ret : BitVec 64} (hb : Body m0 d) :
    Match (frameEnv m0 d F [((argsRegion m0 5).addr, 40)] (fun _ ↦ 0) ret) (argsS [] []) d := by
  unfold argsS
  refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial ?_
  change AllOf _ (_ :: _ :: _ :: _ :: _ :: [])
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals
    dsimp only
    rw [eval_ptr0]
    have aux (i : Nat) : off (stackBelow m0 F) (280 + 8*i) = rspOf m0 + (8#64 + BitVec.ofInt 64 (↑(8*i) : Int)) := by
      rw [show 280 + 8*i = F + (8 + 8*i) by change 280 + 8*i = 272 + (8 + 8*i); omega, frame_add, BitVec.ofInt_natCast, BitVec.ofNat_add]
    simp only [argsRegion, Env.base_ofMachine_eq, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some, Option.getD_some]
    rw [BitVec.add_assoc]
    exact aux _

private theorem args_scratch {d : MachineData} {ret : BitVec 64}
    (h : PreOk a s inst first claim inputWeights m0) (hb : Body m0 d) :
    (frameEnv m0 d F [((argsRegion m0 5).addr, 40)] (fun _ ↦ 0) ret).load 1 24 8 =
      openScratch m0 := by
  have hr : argsRegion m0 5 ∈ reads a inst m0 := by simp
  have hw : WordAt m0.dmem (off (argsRegion m0 5).addr 24) (UInt64.ofBitVec (openScratch m0)) := by
    unfold WordAt openScratch stackArg
    rw [UInt64.ofBitVec_toBitVec]
    change NativeRustcVm.BytesAt m0.dmem (off (argsRegion m0 5).addr 24)
      (NativeRustcVm.wordBytes (NativeRustcVm.wordOf m0.dmem (rspOf m0 + 32#64)))
    have hm := (Areas.ok h.areas (List.mem_append_right _ hr)).1
    have e : off (argsRegion m0 5).addr 24 = rspOf m0 + 32#64 := by
      change (rspOf m0 + 8#64) + 24#64 = _
      rw [BitVec.add_assoc]; rfl
    exact e ▸ NativeRustcVm.wordAt_of_mapped (mapped_off (o := 24) (k := 8) hm (by change 24 + 8 ≤ 40; decide))
  exact NativeRustcVmX64.Arrays.load_word
    (NativeRustcVm.Layout.WordAt.of_same hw ((keptRead h hb hr).sub (o := 24) (k := 8) (by change 24 + 8 ≤ 40; decide)) (by decide))

private theorem kernel_same {d d' : MachineData} {w : Region}
    (h : PreOk a s inst first claim inputWeights m0) (hb : BodyAt m0 0 d)
    (hw : w ∈ openWrites m0 ∨ w ∈ reads a inst m0)
    (hs : Changes d d' eqKernelStack (slotsA m0) 1024)
    (hap : NativeRustcVm.Apart (slotsA m0) 1024 w.addr w.size) :
    NativeRustcVm.Layout.Same d.dmem d'.dmem w.addr w.size := by
  have hsreg : ewsRegion (slotsA m0) 64 ∈ openWrites m0 := .tail _ (.tail _ (.head _))
  have hsn := (Areas.ok h.areas (List.mem_append_left _ hsreg)).2
  have hwn := (Areas.ok h.areas (List.mem_append.mpr hw)).2
  have hsp : rspOf d = fbA m0 := by simpa only [off_zero] using hb.fr.sp
  intro i hi
  have hp : w.Holds (off w.addr i) := inRange_off_self hi (by unfold NativeRustcVm.NoWrap at hwn; omega)
  refine hs _ ?_
  rintro (hr | hk)
  · exact not_inRange_of_apart hap hsn hwn hr hp
  · exact region_not_of_stack h hw hp
      (inRange_callee hsp h.stack.2.1 h.stack.1 (by decide) hk).1

set_option maxRecDepth 8192 in
private theorem slot_kernel (hp : Placed code k) (h : PreOk a s inst first claim inputWeights m0)
    (heq : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    {x : OpenData} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b13Offset))
    (hI : ClaimSetup a inst x m0 st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b15Offset) ∧
      SlotsInput a inst x m0 u.data) st := by
  have ha : argsRegion m0 5 ∈ reads a inst m0 := by simp
  let ret := (Host.addrOf (k + b13Offset + b13.length)).toBitVec
  have hwf := region_frame_wf h hI.body (.inr ha) (ret := ret)
  refine exec_at (infix_of b13_in_code (by simp [b13]) hp) run_b13 hwf (fun _ _ ↦ rfl) hpc
    (args_match hI.body) fun u hu hpu ↦ ?_
  have hF : FrameOnly (after b13 (argsS [] [])) := by unfold FrameOnly; decide +kernel
  have hb : BodyAt m0 0 u.data := hI.body.frameBlock h.stack hwf hu (by decide +kernel) hF
  have keepW {j : Nat} {v : BitVec 64} (hj : j ∈ [32, 64, 72, 80, 88, 96, 104, 176, 184])
      (hw : frameWord m0 st.data j v) : frameWord m0 u.data j v := by
    have cert : ∀ j ∈ [32, 64, 72, 80, 88, 96, 104, 176, 184],
        ∀ w ∈ (after b13 (argsS [] [])).mem, w.r = 0 →
          w.off + w.n ≤ j + 8 ∨ j + 16 ≤ w.off := by decide +kernel
    exact frameWord_block hwf hu (by decide +kernel) (by simp at hj; omega) (cert j hj) hw
  have hlen : (BitVec.ofNat 64 (inst.size - 4 + 1)).ult 31#64 = true := by
    rw [BitVec.ult_eq_decide, decide_eq_true_iff, toNat_ofNat_lt (by have := h.instMax; omega),
      show (31#64).toNat = 31 by decide]
    have := h.instMax
    omega
  have hsc := args_scratch (ret := ret) h hI.body
  have hx12 : reg u.data .r12 = openScratch m0 := (hu.regs .r12 _ rfl).trans hsc
  have hx14 : reg u.data .r14 = slotsA m0 := by
    calc
      _ = (frameEnv m0 st.data F [((argsRegion m0 5).addr, 40)] (fun _ ↦ 0) ret).load 1 24 8 + 107520#64 := hu.regs .r14 (.bin .add .W64 (.load 1 24 8) (.lit 107520)) (by decide +kernel)
      _ = _ := congrArg (· + 107520#64) hsc
  have hxdi : reg u.data .rdi = off (oA m0) (8 + 16 * inst.size) := by
    rw [NativeRustcX64.reg, hu.regs .rdi _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, hI.rbx, frame_load hI.ptPtr, ← off_off]
    rw [show shiftCount .W64 4#64 = 4 by decide, shift_point]
  have hxsi : reg u.data .rsi = 6#64 := hu.regs .rsi _ rfl
  have hxdx : reg u.data .rdx = slotsA m0 := by
    calc
      _ = (frameEnv m0 st.data F [((argsRegion m0 5).addr, 40)] (fun _ ↦ 0) ret).load 1 24 8 + 107520#64 := hu.regs .rdx (.bin .add .W64 (.load 1 24 8) (.lit 107520)) (by decide +kernel)
      _ = _ := congrArg (· + 107520#64) hsc
  have hxcx : reg u.data .rcx = 64#64 := hu.regs .rcx _ rfl
  have hxbx : reg u.data .rbx = off (reg m0 .rcx) 288 := by
    rw [NativeRustcX64.reg, hu.regs .rbx _ rfl]
    simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      Env.ofMachine_regs, hI.rax, hlen, ↓reduceIte, frame_load hI.firstPtr, BitVec.add_comm]
  have h24 : frameWord m0 u.data 24 1#64 :=
    by simpa only [Sym.eval, Env.ofMachine_regs, get64_reg, hI.rdx] using
      (frame_word hu (o := 24) (x := .reg .rdx) (by decide) (by decide +kernel))
  have h48 : frameWord m0 u.data 48 (BitVec.ofNat 64 (inst.size - 4)) :=
    by simpa only [Sym.eval, Env.ofMachine_regs, get64_reg, hI.rcx] using
      (frame_word hu (o := 48) (x := .reg .rcx) (by decide) (by decide +kernel))
  have hout : NativeRustcVm.KeccakGkr.KeccakOutAt u.data.dmem (oA m0) x.pt x.sl :=
    NativeRustcVm.Top.KeccakOutAt.of_same hI.out
      (block_same h (w := ⟨oA m0, outBytes⟩) (.inl (.tail _ (.head _))) hwf hu hF)
  have hts := keptTs (x := x) hI.ts (hu.kept hwf)
    (block_same h (w := ⟨tA m0, tstateBytes⟩) (.inl (.head _)) hwf hu hF)
    (block_same h (w := a) (.inr (.head _)) hwf hu hF)
  have houtReg : (⟨oA m0, outBytes⟩ : Region) ∈ openWrites m0 := .tail _ (.head _)
  have hslotReg : ewsRegion (slotsA m0) 64 ∈ openWrites m0 := .tail _ (.tail _ (.head _))
  have htReg : (⟨tA m0, tstateBytes⟩ : Region) ∈ openWrites m0 := .head _
  have ho := Areas.ok h.areas (List.mem_append_left _ houtReg)
  have hs := Areas.ok h.areas (List.mem_append_left _ hslotReg)
  have hsub : 8 + 16 * inst.size + 96 ≤ outBytes := by
    have := h.instMax
    unfold outBytes
    omega
  have hpos : (off (oA m0) (8 + 16 * inst.size)).toNat =
      (oA m0).toNat + (8 + 16 * inst.size) :=
    toNat_off (by have hn : (oA m0).toNat + outBytes ≤ 2^64 := ho.2; omega)
  have hmono {p : BitVec 64} {size : Nat} (hap : NativeRustcVm.Apart p size (oA m0) outBytes) :
      NativeRustcVm.Apart p size (off (oA m0) (8 + 16 * inst.size)) 96 :=
    hap.mono_right (by rw [hpos]; omega) (by rw [hpos]; omega)
  have hsout : NativeRustcVm.Apart (slotsA m0) 1024 (oA m0) outBytes :=
    h.areas.2.1.apart (i := 3) (j := 2) (by change _ < 5; decide) (by change _ < 5; decide) (by decide)
  have hst : NativeRustcVm.Apart (slotsA m0) 1024 (tA m0) tstateBytes :=
    h.areas.2.1.apart (i := 3) (j := 1) (by change _ < 5; decide) (by change _ < 5; decide) (by decide)
  have hsp : rspOf u.data = fbA m0 := by simpa only [off_zero] using hb.fr.sp
  have hstk := hb.callStack h.stack (show F + eqKernelStack ≤ N by decide)
  have hpre : EqKernelPre u.data := by
    refine ⟨hstk, by rw [hxsi]; decide, ?_, ?_, ?_⟩
    · rw [hxdi, hxsi]
      refine ⟨⟨mapped_off (Mapped.keeps ho.1 hb.fr.kept) hsub, NativeRustcVm.NoWrap.sub ho.2 hsub⟩, ?_⟩
      exact (hmono (apart_callee (Areas.apart_stack h.areas houtReg) hsp h.stack.1
        (show F + eqKernelStack ≤ N by decide)).symm).symm
    · rw [hxdx, hxcx]
      exact ⟨⟨Mapped.keeps hs.1 hb.fr.kept, hs.2⟩,
        apart_callee (Areas.apart_stack h.areas hslotReg) hsp h.stack.1 (by decide)⟩
    · rw [hxdi, hxsi, hxdx, hxcx]
      exact (hmono hsout).symm
  have hpt : slice u.data (reg u.data .rdi) (reg u.data .rsi) = x.pt.extract inst.size x.pt.size := by
    have he := suffix_at hout.1.2.2 inst.size
    have hsize : (x.pt.extract inst.size x.pt.size).size = 6 := by
      rw [Array.size_extract, Nat.min_self, hI.ptSize]
      change inst.size + 6 - inst.size = 6
      omega
    rw [off_off] at he
    rw [hxdi, hxsi, slice]
    change (NativeRustcVm.ewsOf u.data.dmem _ 6).toArray = _
    rw [← hsize]
    have heq := congrArg List.toArray (NativeRustcVm.ewsOf_of_ewsAt he)
    simpa only [Array.length_toList, Array.toArray_toList] using heq
  refine call_then hpu heq hpre fun v hpv hspv hpost ↦ ?_
  obtain ⟨hgot, hchanges, hsv⟩ := hpost
  rw [hxsi, hxcx, ite_eq_left (show 2 ^ (6#64).toNat ≤ (64#64).toNat by decide)] at hgot
  obtain ⟨hvax, -, hvrow⟩ := hgot
  rw [hxdx] at hvrow
  have hvslots : EWsAt v.data.dmem (slotsA m0) (x.slotWeights inst).toList := by
    change EWsAt _ _ (eqKernel (slice u.data (reg u.data .rdi) 6#64)).toList at hvrow
    rw [show slice u.data (reg u.data .rdi) 6#64 = _ by simpa only [hxsi] using hpt] at hvrow
    exact hvrow
  rw [hxdx, hxcx] at hchanges
  change Changes u.data v.data eqKernelStack (slotsA m0) 1024 at hchanges
  have hW : ∀ q, NativeRustcVm.InRange (slotsA m0) 1024 q →
      ¬NativeRustcVm.InRange (fbA m0) 280 q := fun q hq ↦
    not_inRange_of_apart (apart_frame (F := F) (Areas.apart_stack h.areas hslotReg) h.stack.1 (by decide))
      hs.2 (frame_noWrap (F := F) h.stack (by decide)) hq
  have hSO : NativeRustcVm.SameOutside u.data.dmem v.data.dmem
      (fun q ↦ NativeRustcVm.InRange (stackBelow u.data eqKernelStack) eqKernelStack q ∨
        NativeRustcVm.InRange (slotsA m0) 1024 q) := fun q hq ↦ hchanges q (by intro hn; exact hq (hn.elim Or.inr Or.inl))
  have hvbody : Body m0 v.data := hb.call h.stack (show F + eqKernelStack ≤ N by decide) hsv hspv hSO
    (fun q hq ↦ ⟨⟨ewsRegion (slotsA m0) 64, .tail _ hslotReg, hq⟩, fun hh ↦
      hW q hq (inRange_of_off (frame_noWrap (F := F) h.stack (by decide)) (show 224 + 56 ≤ 280 by decide) hh)⟩)
  have hvout : NativeRustcVm.KeccakGkr.KeccakOutAt v.data.dmem (oA m0) x.pt x.sl := NativeRustcVm.Top.KeccakOutAt.of_same hout
    (kernel_same (w := ⟨oA m0, outBytes⟩) h hb (.inl houtReg) hchanges hsout)
  have hproof : NativeRustcVm.Apart (slotsA m0) 1024 a.addr a.size :=
    h.areas.2.2 (ewsRegion (slotsA m0) 64) (.tail _ hslotReg) a (.head _)
  have hvts : TStateAt v.data.dmem (tA m0) a x.state := keptTs (x := x) hts hsv.2 (kernel_same (w := ⟨tA m0, tstateBytes⟩) h hb (.inl htReg) hchanges hst)
    (kernel_same h hb (w := a) (.inr (.head _)) hchanges hproof)
  have hvW {j : Nat} {v' : BitVec 64} (hj : j + 16 ≤ 280)
      (hw : frameWord m0 u.data j v') : frameWord m0 v.data j v' :=
    frameWord_call h.stack hb (show F + eqKernelStack ≤ N by decide) hj hSO hW hw
  have hpc14 : v.pc = Host.addrOf (k + b14Offset) := by rw [hpv, Nat.add_assoc, b13_next]
  have hwf14 := frame_only_wf h.stack hvbody.fr.kept (vs := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b14_in_code (by simp [b14]) hp) run_b14 hwf14 nofun hpc14
    (mid_match hvbody) fun z hz hpz ↦ ?_
  have hb14 : Body m0 z.data := hvbody.frameBlock h.stack hwf14 hz (by decide +kernel) (by decide +kernel)
  have hd : z.data.dmem = v.data.dmem := hz.dmem_eq hwf14 (by decide +kernel)
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs, hvax] at hpz
  have hzpc : z.pc = Host.addrOf (k + b15Offset) := by
    rw [hpz, Nat.add_assoc, b14_next]
    rfl
  refine .done _ ⟨hzpc, ⟨hb14, hd.symm ▸ hvts, hd.symm ▸ hvout, hI.ptSize, hd.symm ▸ hvslots,
    ?_, ?_, ?_, ?_, ?_, ?_, mem_word hd (hvW (by decide) h24),
    mem_word hd (hvW (by decide) (keepW (by simp) hI.ptPtr)), mem_word hd (hvW (by decide) h48),
    mem_word hd (hvW (by decide) (keepW (by simp) hI.outPtr)),
    mem_word hd (hvW (by decide) (keepW (by simp) hI.claimPoint)),
    mem_word hd (hvW (by decide) (keepW (by simp) hI.gamma1)),
    mem_word hd (hvW (by decide) (keepW (by simp) hI.gamma0)),
    mem_word hd (hvW (by decide) (keepW (by simp) hI.claimPtr)),
    mem_word hd (hvW (by decide) (keepW (by simp) hI.instSize)),
    mem_word hd (hvW (by decide) (keepW (by simp) hI.slicesPtr)),
    mem_word hd (hvW (by decide) (keepW (by simp) hI.instPtr))⟩⟩
  · exact (hz.regs .rbx _ rfl).trans ((hsv.1 .rbx rfl).trans hxbx)
  · exact (hz.regs .rbp _ rfl).trans ((hsv.1 .rbp rfl).trans
      ((hu.regs .rbp (.reg .rbp) (by decide +kernel)).trans hI.rbp))
  · exact (hz.regs .r12 _ rfl).trans ((hsv.1 .r12 rfl).trans hx12)
  · exact (hz.regs .r13 _ rfl).trans ((hsv.1 .r13 rfl).trans
      ((hu.regs .r13 (.reg .r13) (by decide +kernel)).trans hI.r13))
  · exact (hz.regs .r14 _ rfl).trans ((hsv.1 .r14 rfl).trans hx14)
  · exact (hz.regs .r15 _ rfl).trans ((hsv.1 .r15 rfl).trans
      ((hu.regs .r15 (.reg .r15) (by decide +kernel)).trans hI.r15))

/-- Construct the slot equality weights and establish both row calls' shared inputs. -/
public theorem rows_prepare (hp : Placed code k) (h : PreOk a s inst first claim inputWeights m0)
    (heq : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    {x : OpenData} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b10Offset))
    (hi : RowsInput a inst x m0 st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b15Offset) ∧
      SlotsInput a inst x m0 u.data) st :=
  Eventually.bind (claim_checks hp h hpc hi) fun _ ⟨hc, hI⟩ ↦ slot_kernel hp h heq hc hI

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
