module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.EntrySqueeze
public import NativeRustcVm.Top.Same
public meta import NativeRustcVmX64.KeccakGkr.KeccakOpen.ExecE
public meta import Bridge.NativeRustcVmX64.Code.Vm.KeccakOpen

/-! Check the claim suffixes and expand the six slot coordinates before the two row calls. -/
namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.KeccakOpen NativeRustcVmX64.KeccakGkr
open NativeVm.Model LeanVM.Protocol.Verifier
open NativeRustcVm (Region EWsAt WordAt EWAt InAny)
open NativeRustcVm.KeccakGkr (claimBytes outBytes)

@[expose] public section

/-- At the first row call (`b12`), after expanding the slot equality weights. -/
structure SlotsInput (a : Region) (inst : Array EW) (x : OpenData) (m0 d : MachineData) : Prop where
  body : Body m0 d
  ts : TStateAt d.dmem (tA m0) a x.state
  out : NativeRustcVm.KeccakGkr.KeccakOutAt d.dmem (oA m0) x.pt x.sl
  ptSize : x.pt.size = inst.size + qkeccakSlotBits
  slotsAt : EWsAt d.dmem (slotsA m0) (x.slotWeights inst).toList
  r15 : reg d .r15 = BitVec.ofNat 64 inst.size
  r14 : reg d .r14 = x.value.c0.toBitVec
  r13 : reg d .r13 = x.value.c2.toBitVec
  r12 : reg d .r12 = 1#64
  rbp : reg d .rbp = 1#64
  rbx : reg d .rbx = off (reg m0 .rcx) 424
  claimPoint : frameWord m0 d 112 (off (reg m0 .r8) 424)
  packSize : frameWord m0 d 192 (BitVec.ofNat 64 (inst.size - 4))
  claimPtr : frameWord m0 d 128 (reg m0 .r8)
  instSize : frameWord m0 d 136 (BitVec.ofNat 64 inst.size)
  value1 : frameWord m0 d 232 x.value.c1.toBitVec
  slicesPtr : frameWord m0 d 224 (off (oA m0) 872)
  ptPtr : frameWord m0 d 120 (off (oA m0) 8)
  instPtr : frameWord m0 d 240 (reg m0 .rsi)
  outPtr : frameWord m0 d 104 (oA m0)
  slotsPtr : frameWord m0 d 64 (slotsA m0)
  gamma : EWAt d.dmem (off (fbA m0) 256) x.gamma

abbrev rowClaimS (p : Nat) : SState := init [456, 1144] [(.rsp, .ptr 0 8)] [] [] [(.load 0 (p + 8) 8, 1, 0)]

end

set_option Elab.async false
set_option linter.concreteInstances false

sym_block run_rows7 := exec b7 (rowClaimS 128)
sym_block run_rows8 := exec b8 (after b7 (rowClaimS 128))
sym_block run_rows9 := exec b9 (rowClaimS 8)
sym_block run_rows10 := exec b10 (argsS [] [])
sym_block run_rows11 := exec b11 midS

section
variable [Labels] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m0 d d' : MachineData}

private theorem claim_wf (h : PreOk a s inst first claim iw m0) (hb : Body m0 d)
    {p : BitVec 64} (hp : (⟨p, claimBytes⟩ : Region) ∈ reads a inst m0) :
    (frameEnv m0 d F [(p, claimBytes)] (fun _ ↦ 0) 0).WF := by
  have hr := Areas.ok h.areas (List.mem_append_right _ hp)
  exact frame_wf ⟨Mapped.keeps (frame_mapped h.stack (by decide)) hb.fr.kept, frame_noWrap h.stack (by decide)⟩
    (fun z hz ↦ List.mem_singleton.mp hz ▸ ⟨Mapped.keeps hr.1 hb.fr.kept, hr.2⟩)
    (List.pairwise_pair.mpr (apart_frame (Areas.stack_read h.areas hp).symm h.stack.1 (by decide)).symm)

private theorem claim_match {p : BitVec 64} {o : Nat} (hb : Body m0 d) (hp : frameWord m0 d o p) :
    Match (frameEnv m0 d F [(p, claimBytes)] (fun _ ↦ 0) 0) (rowClaimS o) d := by
  refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial ⟨?_, trivial⟩
  simp only [Sym.eval, frame_load hp, Env.base_ofMachine_eq, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some]
  change p = p + 0#64
  rw [BitVec.add_zero]

private theorem claim_length (h : PreOk a s inst first claim iw m0) (hb : Body m0 d)
    {p : BitVec 64} {c : KeccakClaimW} (hp : (⟨p, claimBytes⟩ : Region) ∈ reads a inst m0)
    (hc : NativeRustcVm.KeccakGkr.ClaimAt m0.dmem p c) (hs : c.point.size = inst.size - 4 + 1) :
    (frameEnv m0 d F [(p, claimBytes)] (fun _ ↦ 0) 0).load 1 416 8 =
      BitVec.ofNat 64 (inst.size - 4 + 1) := by
  have hw := hc.2.2.2.1
  rw [Array.length_toList, hs] at hw
  have hn := (Areas.ok h.areas (List.mem_append_right _ hp)).2
  have same : NativeRustcVm.Layout.Same m0.dmem d.dmem p claimBytes := by
    intro j hj
    exact read_kept h hb.same hp (inRange_off_self hj (by unfold NativeRustcVm.NoWrap at hn; omega))
  exact NativeRustcVmX64.Arrays.load_word
    (NativeRustcVm.Layout.WordAt.of_same hw (same.sub (o := 416) (k := 8) (by decide)) (by decide))

omit [Labels] in
private theorem pack_eq {n : Nat} (h : 4 ≤ n) :
    BitVec.ofNat 64 n + 18446744073709551612#64 = BitVec.ofNat 64 (n - 4) := by
  rw [show n = n - 4 + 4 by omega, BitVec.ofNat_add, BitVec.add_assoc,
    show (4#64 : BitVec 64) + 18446744073709551612#64 = 0 by decide, Nat.add_sub_cancel]
  exact BitVec.add_zero _

omit [Labels] in
private theorem seg_eq (n : Nat) :
    BitVec.ofNat 64 (n - 4 + 1) - BitVec.ofNat 64 (n - 4) = 1#64 := by
  rw [BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem branch_lengths (h : PreOk a s inst first claim iw m0) :
    (BitVec.ofNat 64 (inst.size - 4 + 1)).ult 31#64 = true ∧
    (BitVec.ofNat 64 (inst.size - 4 + 1)).ult (BitVec.ofNat 64 (inst.size - 4)) = false := by
  have hmax := h.instMax
  constructor
  · rw [BitVec.ult_eq_decide, decide_eq_true_iff, toNat_ofNat_lt (by omega), show (31#64).toNat = 31 by decide]
    omega
  · rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    omega

private theorem keep_region (h : PreOk a s inst first claim iw m0) {w : Region}
    (hw : w ∈ openWrites m0 ∨ w ∈ reads a inst m0)
    (he : ∀ q, w.Holds q → d'.dmem.get? q = d.dmem.get? q) :
    NativeRustcVm.Layout.Same d.dmem d'.dmem w.addr w.size := by
  have hn := (Areas.ok h.areas (List.mem_append.mpr hw)).2
  intro j hj
  exact he _ (inRange_off_self hj (by unfold NativeRustcVm.NoWrap at hn; omega))

private theorem region_apart_stack (h : PreOk a s inst first claim iw m0) {w : Region}
    (hw : w ∈ openWrites m0 ∨ w ∈ reads a inst m0) :
    NativeRustcVm.Apart w.addr w.size (stackBelow m0 N) (N + 8) :=
  hw.elim (Areas.apart_stack h.areas) (fun hr ↦ (Areas.stack_read h.areas hr).symm)

private theorem block_same (h : PreOk a s inst first claim iw m0) {w : Region}
    (hw : w ∈ openWrites m0 ∨ w ∈ reads a inst m0)
    {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    (wf : (frameEnv m0 d F rest (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d F rest (fun _ ↦ 0) ret) S d') (hf : FrameOnly S) :
    NativeRustcVm.Layout.Same d.dmem d'.dmem w.addr w.size :=
  keep_region h hw fun _ hq ↦ hm.get?_mem0 wf fun hW ↦
    not_inRange_of_apart (apart_frame (region_apart_stack h hw) h.stack.1 (by decide))
      (Areas.ok h.areas (List.mem_append.mpr hw)).2 (frame_noWrap h.stack (by decide))
      hq (inRange_mono (written_frame wf hf hW) (by decide))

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

end

section
variable [Host] {k : Nat} {m0 : MachineData} {a : Region} {s : TState} {inst iw : Array EW}
  {first claim : KeccakClaimW}

omit [Host] in
private theorem suffix_at {d : MachineData} {w : BitVec 64} {xs : Array EW}
    (h : EWsAt d.dmem w xs.toList) (i : Nat) :
    EWsAt d.dmem (off w (24 * i)) (xs.extract i xs.size).toList := by
  rw [Array.toList_extract, List.extract_eq_take_drop]
  have hlen : (xs.toList.drop i).length = xs.size - i := by simp
  rw [← hlen, List.take_length]
  exact h.drop i

omit [Host] in
private theorem triple (n : Nat) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 n * 2#64) * 8#64 = BitVec.ofNat 64 (24 * n) := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1
  omega

omit [Host] in
private theorem get64_reg {d : MachineData} {r : Reg64} : d.regs.get64 r = reg d r := rfl

private theorem rows_return (hp : Placed code k) (hs : StackOk m0 N)
    {x : OpenData} {v : MachineState} (pv : v.pc = Host.addrOf (k + b11Offset))
    (hvax : reg v.data .rax = 1#64) (hv : SlotsInput a inst x m0 v.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b12Offset) ∧ SlotsInput a inst x m0 u.data) v := by
  have wf := frame_only_wf hs hv.body.fr.kept (vs := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b11_in_code (by simp [b11]) hp) run_rows11 wf nofun pv
    (mid_match hv.body) fun z mz pz ↦ ?_
  have hb : Body m0 z.data := hv.body.frameBlock hs wf mz (by decide +kernel) (by decide +kernel)
  have hd : z.data.dmem = v.data.dmem := mz.dmem_eq wf (by decide +kernel)
  have hpz : z.pc = Host.addrOf (k + b12Offset) := by
    simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs, hvax] at pz
    rw [pz, Nat.add_assoc, b11_next]; rfl
  have keep {o : Nat} {w : BitVec 64} (hw : frameWord m0 v.data o w) : frameWord m0 z.data o w := by
    rw [frameWord, hd]; exact hw
  exact .done _ ⟨hpz, ⟨hb, hd.symm ▸ hv.ts, hd.symm ▸ hv.out, hv.ptSize, hd.symm ▸ hv.slotsAt,
    (mz.regs .r15 _ rfl).trans hv.r15, (mz.regs .r14 _ rfl).trans hv.r14,
    (mz.regs .r13 _ rfl).trans hv.r13, (mz.regs .r12 _ rfl).trans hv.r12,
    (mz.regs .rbp _ rfl).trans hv.rbp, (mz.regs .rbx _ rfl).trans hv.rbx,
    keep hv.claimPoint, keep hv.packSize, keep hv.claimPtr, keep hv.instSize,
    keep hv.value1, keep hv.slicesPtr, keep hv.ptPtr, keep hv.instPtr, keep hv.outPtr, keep hv.slotsPtr,
    hd.symm ▸ hv.gamma⟩⟩

private structure KernelInput (a : Region) (inst : Array EW) (x : OpenData) (m0 d : MachineData) : Prop where
  body : BodyAt m0 0 d
  ts : TStateAt d.dmem (tA m0) a x.state
  out : NativeRustcVm.KeccakGkr.KeccakOutAt d.dmem (oA m0) x.pt x.sl
  ptSize : x.pt.size = inst.size + qkeccakSlotBits
  rdi : reg d .rdi = off (oA m0) (8 + 24 * inst.size)
  rsi : reg d .rsi = 6#64
  rdx : reg d .rdx = slotsA m0
  rcx : reg d .rcx = 64#64
  r15 : reg d .r15 = BitVec.ofNat 64 inst.size
  r14 : reg d .r14 = x.value.c0.toBitVec
  r13 : reg d .r13 = x.value.c2.toBitVec
  r12 : reg d .r12 = 1#64
  rbp : reg d .rbp = 1#64
  rbx : reg d .rbx = off (reg m0 .rcx) 424
  claimPoint : frameWord m0 d 112 (off (reg m0 .r8) 424)
  packSize : frameWord m0 d 192 (BitVec.ofNat 64 (inst.size - 4))
  claimPtr : frameWord m0 d 128 (reg m0 .r8)
  instSize : frameWord m0 d 136 (BitVec.ofNat 64 inst.size)
  value1 : frameWord m0 d 232 x.value.c1.toBitVec
  slicesPtr : frameWord m0 d 224 (off (oA m0) 872)
  ptPtr : frameWord m0 d 120 (off (oA m0) 8)
  instPtr : frameWord m0 d 240 (reg m0 .rsi)
  outPtr : frameWord m0 d 104 (oA m0)
  slotsPtr : frameWord m0 d 64 (slotsA m0)
  gamma : EWAt d.dmem (off (fbA m0) 256) x.gamma

set_option maxRecDepth 8192 in
private theorem call_kernel (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (heq : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    {x : OpenData} {u : MachineState}
    (hpc : u.pc = Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel)
    (hret : retOf u.data = Host.addrOf (k + b11Offset))
    (hi : KernelInput a inst x m0 u.data) :
    Eventually (step1 Host.exe) (fun z ↦ z.pc = Host.addrOf (k + b12Offset) ∧ SlotsInput a inst x m0 z.data) u := by
  have hslot : ewsRegion (slotsA m0) 64 ∈ openWrites m0 := .tail _ (.tail _ (.head _))
  have ho := Areas.ok h.areas (List.mem_append_left _ (o_mem (m0 := m0)))
  have hs := Areas.ok h.areas (List.mem_append_left _ hslot)
  have hsout : NativeRustcVm.Apart (slotsA m0) 1536 (oA m0) outBytes :=
    h.areas.2.1.apart (i := 3) (j := 2) (by change _ < 5; decide) (by change _ < 5; decide) (by decide)
  have hst : NativeRustcVm.Apart (slotsA m0) 1536 (tA m0) tstateBytes :=
    h.areas.2.1.apart (i := 3) (j := 1) (by change _ < 5; decide) (by change _ < 5; decide) (by decide)
  have hsa : NativeRustcVm.Apart (slotsA m0) 1536 a.addr a.size := by
    change NativeRustcVm.Apart (ewsRegion (slotsA m0) 64).addr (ewsRegion (slotsA m0) 64).size a.addr a.size
    exact Areas.apart_read h.areas hslot (r := a) (.head _)
  have hsp : rspOf u.data = fbA m0 := by simpa only [off_zero] using hi.body.fr.sp
  have hSc : F + eqKernelStack ≤ N := by decide
  have hsub : 8 + 24 * inst.size + 144 ≤ outBytes := by
    have := h.instMax
    unfold outBytes
    omega
  have hpos : (off (oA m0) (8 + 24 * inst.size)).toNat = (oA m0).toNat + (8 + 24 * inst.size) :=
    toNat_off (by have hn : (oA m0).toNat + outBytes ≤ 2 ^ 64 := ho.2; omega)
  have hmono {p : BitVec 64} {size : Nat} (hap : NativeRustcVm.Apart p size (oA m0) outBytes) :
      NativeRustcVm.Apart p size (off (oA m0) (8 + 24 * inst.size)) 144 :=
    hap.mono_right (by rw [hpos]; omega) (by rw [hpos]; omega)
  have hpre : EqKernelPre u.data := by
    refine ⟨hi.body.callStack h.stack hSc, by rw [hi.rsi]; decide, ?_, ?_, ?_⟩
    · rw [hi.rdi, hi.rsi]
      exact ⟨⟨mapped_off (Mapped.keeps ho.1 hi.body.fr.kept) hsub, NativeRustcVm.NoWrap.sub ho.2 hsub⟩,
        (hmono (apart_callee (Areas.apart_stack h.areas o_mem) hsp h.stack.1 hSc).symm).symm⟩
    · rw [hi.rdx, hi.rcx]
      exact ⟨⟨Mapped.keeps hs.1 hi.body.fr.kept, hs.2⟩,
        apart_callee (Areas.apart_stack h.areas hslot) hsp h.stack.1 hSc⟩
    · rw [hi.rdi, hi.rsi, hi.rdx, hi.rcx]; exact (hmono hsout).symm
  have hpt : slice u.data (reg u.data .rdi) (reg u.data .rsi) = x.pt.extract inst.size x.pt.size := by
    have he := suffix_at hi.out.1.2.2 inst.size
    have hsize : (x.pt.extract inst.size x.pt.size).size = 6 := by
      rw [Array.size_extract, Nat.min_self, hi.ptSize]
      change inst.size + 6 - inst.size = 6
      omega
    rw [off_off] at he
    rw [hi.rdi, hi.rsi, slice]
    change (NativeRustcVm.ewsOf u.data.dmem _ 6).toArray = _
    rw [← hsize]
    simpa only [Array.length_toList, Array.toArray_toList] using
      congrArg List.toArray (NativeRustcVm.ewsOf_of_ewsAt he)
  refine (Spec.apply heq hpc hpre).bind ?_
  · intro v ⟨pv, spv, hgot, hchanges, hsv⟩
    rw [hi.rsi, hi.rcx, ite_eq_left (show 2 ^ (6#64).toNat ≤ (64#64).toNat by decide)] at hgot
    obtain ⟨hvax, -, hvrow⟩ := hgot
    rw [← hi.rsi, hpt, hi.rdx] at hvrow
    rw [hi.rdx, hi.rcx] at hchanges
    have hSO : NativeRustcVm.SameOutside u.data.dmem v.data.dmem
        (fun q ↦ NativeRustcVm.InRange (stackBelow u.data eqKernelStack) eqKernelStack q ∨
          NativeRustcVm.InRange (slotsA m0) 1536 q) :=
      fun q hq ↦ hchanges q (fun hn ↦ hq (hn.elim Or.inr Or.inl))
    have hext := fun q (hq : NativeRustcVm.InRange (slotsA m0) 1536 q) ↦ external_out h hslot hq
    have bv : Body m0 v.data := call_external h hi.body hSc hsv spv hSO hext
    have callSame {w : Region} (hw : w ∈ openWrites m0 ∨ w ∈ reads a inst m0)
        (ha : NativeRustcVm.Apart (slotsA m0) 1536 w.addr w.size) :
        NativeRustcVm.Layout.Same u.data.dmem v.data.dmem w.addr w.size := by
      have hn := (Areas.ok h.areas (List.mem_append.mpr hw)).2
      intro j hj
      have hq : w.Holds (off w.addr j) := inRange_off_self hj (by unfold NativeRustcVm.NoWrap at hn; omega)
      refine hSO _ ?_
      rintro (hc | hc)
      · exact not_inRange_of_apart (region_apart_stack h hw) hn (noWrap_stackBelow h.stack) hq
          (inRange_mono (inRange_callee hsp h.stack.2.1 h.stack.1 hSc hc).1 (Nat.le_add_right N 8))
      · exact not_inRange_of_apart ha hs.2 hn hc hq
    have hn : (fbA m0).toNat + (F + 8) ≤ 2 ^ 64 := frame_noWrap h.stack (by decide)
    have keepFrame {j : Nat} (hj : j < F + 8) := fun hc ↦
      (hc : NativeRustcVm.InRange (stackBelow u.data eqKernelStack) eqKernelStack (off (fbA m0) j) ∨
        NativeRustcVm.InRange (slotsA m0) 1536 (off (fbA m0) j)).elim
        (fun hc ↦ (inRange_callee hsp h.stack.2.1 h.stack.1 hSc hc).2 (inRange_off_self hj (by omega)))
        (fun hc ↦ (hext _ hc).2 (inRange_off_self hj (by omega)))
    have keepV {j : Nat} {w : BitVec 64} (hj : j + 16 ≤ F + 8)
        (hw : frameWord m0 u.data j w) : frameWord m0 v.data j w :=
      frame_keep hw fun _ _ hj' ↦ hSO _ (keepFrame (by omega))
    have gammaV : EWAt v.data.dmem (off (fbA m0) 256) x.gamma := by
      refine bytesAt_congr hi.gamma fun j hj ↦ ?_
      rw [NativeRustcVm.length_ewBytes] at hj
      rw [off_add]
      exact hSO _ (keepFrame (by change 256 + j < 456; omega))
    exact rows_return hp h.stack (pv.trans hret) hvax
      ⟨bv, keptTs hi.ts hsv.2 (callSame (.inl t_mem) hst) (callSame (.inr (.head _)) hsa),
       NativeRustcVm.Top.KeccakOutAt.of_same hi.out (callSame (.inl o_mem) hsout), hi.ptSize, hvrow,
       (hsv.1 .r15 rfl).trans hi.r15, (hsv.1 .r14 rfl).trans hi.r14,
       (hsv.1 .r13 rfl).trans hi.r13, (hsv.1 .r12 rfl).trans hi.r12,
       (hsv.1 .rbp rfl).trans hi.rbp, (hsv.1 .rbx rfl).trans hi.rbx,
       keepV (by decide) hi.claimPoint, keepV (by decide) hi.packSize, keepV (by decide) hi.claimPtr,
       keepV (by decide) hi.instSize, keepV (by decide) hi.value1, keepV (by decide) hi.slicesPtr,
       keepV (by decide) hi.ptPtr, keepV (by decide) hi.instPtr, keepV (by decide) hi.outPtr,
       keepV (by decide) hi.slotsPtr, gammaV⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 600000 in
/-- Check both claim point lengths and expand the slot equality weights. -/
public theorem rows_prepare (hp : Placed code k) (h : PreOk a s inst first claim iw m0)
    (heq : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    {x : OpenData} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b7Offset))
    (hi : RowsInput a inst x m0 st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b12Offset) ∧ SlotsInput a inst x m0 u.data) st := by
  have hqRead : (⟨reg m0 .r8, claimBytes⟩ : Region) ∈ reads a inst m0 := by simp [reads]
  have hfRead : (⟨reg m0 .rcx, claimBytes⟩ : Region) ∈ reads a inst m0 := by simp [reads]
  have hW7 := claim_wf h hi.body hqRead
  have hlenQ := claim_length h hi.body hqRead h.claimAt h.claimSize
  obtain ⟨hl31, hlPack⟩ := branch_lengths h
  have hn4 : (BitVec.ofNat 64 inst.size).ult 4#64 = false := by
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, toNat_ofNat_lt (by have := h.instMax; omega)]
    exact Nat.not_lt.mpr h.instMin
  refine exec_at (infix_of b7_in_code (by simp [b7]) hp) run_rows7 hW7 nofun hpc
    (claim_match hi.body hi.claimPtr) fun u7 m7 p7 ↦ ?_
  have p8 : u7.pc = Host.addrOf (k + b8Offset) := by
    simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs,
      hi.r15, hn4, Bool.false_eq_true, ↓reduceIte] at p7
    rw [p7, Nat.add_assoc, b7_next]
  refine exec_at (infix_of b8_in_code (by simp [b8]) hp) run_rows8 hW7 nofun p8 m7
    fun u8 m8 p8 ↦ ?_
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs,
    hi.r15, hlenQ, hl31, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    pack_eq h.instMin, hlPack] at p8
  have p9 : u8.pc = Host.addrOf (k + b9Offset) := by rw [p8, Nat.add_assoc, b8_next]
  have only8 : FrameOnly (after b8 (after b7 (rowClaimS 128))) := by
    rw [after_eq run_rows8]; unfold FrameOnly; decide +kernel
  have mid8 : MidOk F 8 slots (after b8 (after b7 (rowClaimS 128))) = true := by
    rw [after_eq run_rows8]; decide +kernel
  have writes8 : writesIn (after b8 (after b7 (rowClaimS 128))) = true := by
    rw [after_eq run_rows8]; decide +kernel
  have b8' : Body m0 u8.data := hi.body.frameBlock h.stack hW7 m8 mid8 only8
  have keep8 {j : Nat} {v : BitVec 64} (hj : j ∈ [8, 120, 128, 136, 232, 240])
      (hw : frameWord m0 st.data j v) : frameWord m0 u8.data j v := by
    have cert : ∀ j ∈ [8, 120, 128, 136, 232, 240],
        ∀ w ∈ (after b8 (after b7 (rowClaimS 128))).mem, w.r = 0 →
          w.off + w.n ≤ j + 8 ∨ j + 16 ≤ w.off := by rw [after_eq run_rows8]; decide +kernel
    exact frame_block_keep hW7 m8 writes8 (by simp [F] at hj ⊢; omega) (cert j hj) hw
  have hv8 : frameWord m0 u8.data 224 (off (oA m0) 872) := by
    simpa only [Sym.eval, Env.ofMachine_regs, get64_reg, hi.r12] using
      frame_store m8 (o := 224) (by decide) (.reg .r12) (by decide +kernel)
  have hpack8 : reg u8.data .rdx = BitVec.ofNat 64 (inst.size - 4) := by
    rw [NativeRustcX64.reg, m8.regs .rdx _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, hi.r15, pack_eq h.instMin]
  have hq8 : reg u8.data .rsi = off (reg m0 .r8) 424 := by
    rw [NativeRustcX64.reg, m8.regs .rsi _ rfl]
    simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hlenQ, hl31,
      ↓reduceIte, frame_load hi.claimPtr]
  have hseg8 : reg u8.data .r12 = 1#64 := by
    rw [NativeRustcX64.reg, m8.regs .r12 _ rfl]
    simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs,
      hi.r15, hlenQ, hl31, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pack_eq h.instMin, seg_eq]
  have hW9 := claim_wf h b8' hfRead
  have hlenF := claim_length h b8' hfRead h.firstAt h.firstSize
  refine exec_at (infix_of b9_in_code (by simp [b9]) hp) run_rows9 hW9 nofun p9
    (claim_match b8' (keep8 (by simp) hi.firstPtr)) fun u9 m9 p9' ↦ ?_
  simp only [PcOk, SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs, hlenF,
    hl31, ↓reduceIte, hpack8, hlPack, Bool.false_eq_true] at p9'
  have p10 : u9.pc = Host.addrOf (k + b10Offset) := by rw [p9', Nat.add_assoc, b9_next]
  have hd9 : u9.data.dmem = u8.data.dmem := m9.dmem_eq hW9 (by decide +kernel)
  have b9' : Body m0 u9.data := b8'.frameBlock h.stack hW9 m9 (by decide +kernel) (by decide +kernel)
  have hseg9 : reg u9.data .rbp = 1#64 := by
    rw [NativeRustcX64.reg, m9.regs .rbp _ rfl]
    simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs,
      hlenF, hl31, ↓reduceIte, hpack8, seg_eq]
  have hf31 : (reg u9.data .rcx).ult 31#64 = true := by
    rw [show reg u9.data .rcx = _ from m9.regs .rcx _ rfl]
    simpa only [Sym.eval, hlenF] using hl31
  let ret := (Host.addrOf (k + b10Offset + b10.length)).toBitVec
  have hW10 := args_wf h b9' (ret := ret)
  refine exec_at (infix_of b10_in_code (by simp [b10]) hp) run_rows10 hW10 (fun _ _ ↦ rfl) p10
    (args_match b9') fun u10 m10 p10' ↦ ?_
  have only10 : FrameOnly (after b10 (argsS [] [])) := by
    rw [after_eq run_rows10]; unfold FrameOnly; decide +kernel
  have mid10 : MidOk F 0 slots (after b10 (argsS [] [])) = true := by
    rw [after_eq run_rows10]; decide +kernel
  have writes10 : writesIn (after b10 (argsS [] [])) = true := by
    rw [after_eq run_rows10]; decide +kernel
  have b10' : BodyAt m0 0 u10.data := b9'.frameBlock h.stack hW10 m10 mid10 only10
  have keep10 {j : Nat} {v : BitVec 64} (hj : j ∈ [120, 128, 136, 224, 232, 240])
      (hw : frameWord m0 u8.data j v) : frameWord m0 u10.data j v := by
    have cert : ∀ j ∈ [120, 128, 136, 224, 232, 240],
        ∀ w ∈ (after b10 (argsS [] [])).mem, w.r = 0 →
          w.off + w.n ≤ j + 8 ∨ j + 16 ≤ w.off := by rw [after_eq run_rows10]; decide +kernel
    exact frame_block_keep hW10 m10 writes10 (by simp [F] at hj ⊢; omega) (cert j hj)
      (by rw [frameWord, hd9]; exact hw)
  have hpoint9 : frameWord m0 u9.data 120 (off (oA m0) 8) := by
    rw [frameWord, hd9]; exact keep8 (by simp) hi.ptPtr
  have hfirst9 : frameWord m0 u9.data 8 (reg m0 .rcx) := by
    rw [frameWord, hd9]; exact keep8 (by simp) hi.firstPtr
  have hinst9 : reg u9.data .r15 = BitVec.ofNat 64 inst.size :=
    (m9.regs .r15 _ rfl).trans ((m8.regs .r15 _ rfl).trans hi.r15)
  have hout9 : reg u9.data .rbx = oA m0 :=
    (m9.regs .rbx _ rfl).trans ((m8.regs .rbx _ rfl).trans hi.rbx)
  have hscratch : (frameEnv m0 u9.data F (argPairs m0) (fun _ ↦ 0) ret).load 1 8 8 = openScratch m0 :=
    args_load h b9' rfl rfl (i := 1) (by decide)
  have hdi : reg u10.data .rdi = off (oA m0) (8 + 24 * inst.size) := by
    rw [NativeRustcX64.reg, m10.regs .rdi _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, hinst9, frame_load hpoint9, triple]
    rw [off, off, BitVec.ofNat_add 8, BitVec.add_assoc]
  have hsi : reg u10.data .rsi = 6#64 := m10.regs .rsi _ rfl
  have hdx : reg u10.data .rdx = slotsA m0 := by
    rw [NativeRustcX64.reg, m10.regs .rdx _ rfl]
    change (frameEnv m0 u9.data F (argPairs m0) (fun _ ↦ 0) ret).load 1 8 8 + 161280#64 = _
    rw [hscratch]; rfl
  have hcx : reg u10.data .rcx = 64#64 := m10.regs .rcx _ rfl
  have hbx : reg u10.data .rbx = off (reg m0 .rcx) 424 := by
    rw [NativeRustcX64.reg, m10.regs .rbx _ rfl]
    simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs,
      get64_reg, hf31, ↓reduceIte, frame_load hfirst9]
    exact BitVec.add_comm _ _
  have hq10 : frameWord m0 u10.data 112 (off (reg m0 .r8) 424) := by
    simpa only [Sym.eval, Env.ofMachine_regs, get64_reg,
      show reg u9.data .rsi = _ from (m9.regs .rsi _ rfl).trans hq8] using
      frame_store m10 (o := 112) (by decide) (.reg .rsi) (by decide +kernel)
  have hpack10 : frameWord m0 u10.data 192 (BitVec.ofNat 64 (inst.size - 4)) := by
    simpa only [Sym.eval, Env.ofMachine_regs, get64_reg,
      show reg u9.data .rdx = _ from (m9.regs .rdx _ rfl).trans hpack8] using
      frame_store m10 (o := 192) (by decide) (.reg .rdx) (by decide +kernel)
  have ho10 : frameWord m0 u10.data 104 (oA m0) := by
    simpa only [Sym.eval, Env.ofMachine_regs, get64_reg, hout9] using
      frame_store m10 (o := 104) (by decide) (.reg .rbx) (by decide +kernel)
  have hs10 : frameWord m0 u10.data 64 (slotsA m0) := by
    have hh := frame_store m10 (o := 64) (by decide) (.bin .add .W64 (.load 1 8 8) (.lit 161280)) (by decide +kernel)
    change frameWord m0 u10.data 64
      ((frameEnv m0 u9.data F (argPairs m0) (fun _ ↦ 0) ret).load 1 8 8 + 161280#64) at hh
    rwa [hscratch] at hh
  have preSame {w : Region} (hw : w ∈ openWrites m0 ∨ w ∈ reads a inst m0) :
      NativeRustcVm.Layout.Same st.data.dmem u10.data.dmem w.addr w.size := by
    intro j hj
    exact (block_same h hw hW10 m10 only10 j hj).trans
      ((congrArg (fun mem ↦ mem.get? (off w.addr j)) hd9).trans (block_same h hw hW7 m8 only8 j hj))
  have out10 := NativeRustcVm.Top.KeccakOutAt.of_same hi.out (preSame (.inl o_mem))
  have ts10 := keptTs (x := x) hi.ts
    (fun p hp ↦ m10.kept hW10 p (m9.kept hW9 p (m8.kept hW7 p hp)))
    (preSame (.inl t_mem)) (preSame (w := a) (.inr (.head _)))
  have gamma10 : EWAt u10.data.dmem (off (fbA m0) 256) x.gamma := by
    refine bytesAt_congr hi.gamma fun j hj ↦ ?_
    rw [NativeRustcVm.length_ewBytes] at hj
    rw [off_add]
    have hj' : 256 + j < F + 8 := by change 256 + j < 456; omega
    have clear8 : ∀ w ∈ (after b8 (after b7 (rowClaimS 128))).mem, w.r = 0 →
        w.off + w.n ≤ 256 ∨ 280 ≤ w.off := by rw [after_eq run_rows8]; decide +kernel
    have clear10 : ∀ w ∈ (after b10 (argsS [] [])).mem, w.r = 0 →
        w.off + w.n ≤ 256 ∨ 280 ≤ w.off := by rw [after_eq run_rows10]; decide +kernel
    refine (m10.get?_mem0 hW10 (not_written0 hW10 m10 writes10 hj' (fun w hw hr ↦ ?_))).trans ?_
    · exact (clear10 w hw hr).elim (fun h ↦ .inl (by omega)) (fun h ↦ .inr (by omega))
    · change u9.data.dmem.get? _ = _
      rw [hd9]
      exact m8.get?_mem0 hW7 (not_written0 hW7 m8 writes8 hj' (fun w hw hr ↦
        (clear8 w hw hr).elim (fun h ↦ .inl (by omega)) (fun h ↦ .inr (by omega))))
  have hret : retOf u10.data = Host.addrOf (k + b11Offset) := by
    have he := p10'.2
    rw [Nat.add_assoc, b10_next] at he
    exact he
  exact call_kernel hp h heq p10'.1 hret
    ⟨b10', ts10, out10, hi.ptSize, hdi, hsi, hdx, hcx, (m10.regs .r15 _ rfl).trans hinst9,
      (m10.regs .r14 _ rfl).trans ((m9.regs .r14 _ rfl).trans ((m8.regs .r14 _ rfl).trans hi.r14)),
      (m10.regs .r13 _ rfl).trans ((m9.regs .r13 _ rfl).trans ((m8.regs .r13 _ rfl).trans hi.r13)),
      (m10.regs .r12 _ rfl).trans ((m9.regs .r12 _ rfl).trans hseg8), (m10.regs .rbp _ rfl).trans hseg9,
      hbx, hq10, hpack10, keep10 (by simp) (keep8 (by simp) hi.claimPtr),
      keep10 (by simp) (keep8 (by simp) hi.instSize), keep10 (by simp) (keep8 (by simp) hi.value1),
      keep10 (by simp) hv8, keep10 (by simp) (keep8 (by simp) hi.ptPtr),
      keep10 (by simp) (keep8 (by simp) hi.instPtr), ho10, hs10, gamma10⟩

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
