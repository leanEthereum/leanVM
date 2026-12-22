module

public import NativeRustcVmArm.Bus.GkrStep.Values

/-! Copy one old point coordinate at a time after the new prefix. -/

namespace NativeRustcVmArm.Bus.GkrStep

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.GkrStep
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVmArm.Bus.Gkr
open NativeRustcVm (EWAt EWsAt WordAt)

set_option linter.concreteInstances false

public section

abbrev tailOff (y : Array EW) (i : Nat) := 80 + 24 * (y.size + i)
abbrev srcOff (i : Nat) := 32 + 24 * i

/-- The state with all old coordinates copied, just before setting the success flag. -/
structure Copied [Labels] (a : NativeRustcVm.Region) (s0 : TState) (g0 : GkrStateW) (m0 : MachineData)
    (xs y vs : Array EW) (s : TState) (m : MachineData) : Prop where
  fr : SFr m0 m
  stateAt : GkrStateWAt m.dmem m0.regs.X2.toBitVec ⟨vs, y ++ xs⟩
  ts : TStateAt m.dmem m0.regs.X0.toBitVec a s
  run : run0 s0 g0 m0 = some (⟨vs, y ++ xs⟩, s)

end

section
variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData}

private theorem wf_copy (h : GkrStepPre a s0 g0 m0) {m : MachineData} (hf : SFr m0 m)
    {o p : Nat} (ho : o + 24 ≤ 2096) (hp : p + 24 ≤ 1592) :
    (Env.ofMachine m [(loc m0 o, 24), (dst m0 p, 24)]).WF := by
  have c := ctx h
  have hg := pre_gk h
  have hn : m0.regs.X2.toBitVec.toNat + 1592 ≤ 2 ^ 64 := hg.2.1
  have he : (dst m0 p).toNat = m0.regs.X2.toBitVec.toNat + p := NativeRustcVm.toNat_add_ofNat (by omega)
  have he' : (loc m0 o).toNat = m0.regs.SP.toNat - 2096 + o := c.frame_toNat (by omega)
  refine Env.wf_of ⟨⟨fun i hi ↦ hf.kept _ (c.mapped_frame0 (o := o) (n := 24) ho i hi),
    NativeRustcVm.NoWrap.sub c.noWrap_fr ho⟩,
    ⟨fun i hi ↦ hf.kept _ (by rw [add_dst]; exact hg.1 _ (by change p+i < 1592; omega)),
      NativeRustcVm.NoWrap.sub hg.2.1 hp⟩, trivial⟩ ?_
  refine .cons ?_ (List.pairwise_singleton _ _)
  simp only [List.mem_singleton, forall_eq]
  have ha := apart_frame h.1.2.1 N_ge hg.2.2.2.2.1
  change (m0.regs.X2.toBitVec.toNat + 1592 ≤ (base m0 2096).toNat ∨
    (base m0 2096).toNat + 2096 ≤ m0.regs.X2.toBitVec.toNat) at ha
  rw [base_toNat (N_ge.trans h.1.2.1)] at ha
  unfold Apart
  rw [he, he']
  omega

private structure Prefix (a : NativeRustcVm.Region) (m0 : MachineData) (xs y vs : Array EW)
    (s : TState) (i : Nat) (m : MachineData) : Prop where
  fr : SFr m0 m
  hxs : EWsAt m.dmem (loc m0 32) xs.toList
  vals : EWsAt m.dmem m0.regs.X2.toBitVec vs.toList
  count : WordAt m.dmem (dst m0 72) (y.size + xs.size).toUInt64
  ys : EWsAt m.dmem (dst m0 80) (y.toList ++ xs.toList.take i)
  ts : TStateAt m.dmem m0.regs.X0.toBitVec a s

private structure CopyInv (a : NativeRustcVm.Region) (m0 : MachineData) (xs y vs : Array EW)
    (s : TState) (i : Nat) (m : MachineData) : Prop where
  dataAt : Prefix a m0 xs y vs s i m
  lt : i < xs.size
  src : (m.regs.getXReg .X9).toBitVec = loc m0 (srcOff i)
  dst : (m.regs.getXReg .X8).toBitVec = GkrStep.dst m0 (tailOff y i)
  left : (m.regs.getXReg .X22).toNat = xs.size - i

private theorem Prefix.start {xs y vs : Array EW} {s : TState} {m m' : MachineData}
    (hi : AtCopy a s0 g0 m0 xs y vs s m) (hf : SFr m0 m') (hd : m'.dmem = m.dmem) :
    Prefix a m0 xs y vs s 0 m' := by
  refine ⟨hf, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hd]
  · exact hi.hxs
  · exact hi.vals
  · exact hi.count
  · simpa only [List.take_zero, List.append_nil] using hi.ys
  · exact hi.ts

private theorem Prefix.done {xs y vs : Array EW} {s : TState} {m m' : MachineData}
    (hi : AtCopy a s0 g0 m0 xs y vs s m') (cp : Prefix a m0 xs y vs s xs.size m) :
    Copied a s0 g0 m0 xs y vs s m := by
  have hn : y.size + xs.size ≤ busPointCap := by rw [hi.ysize]; exact Nat.add_comm _ _ ▸ hi.size
  refine ⟨cp.fr, ⟨hi.vsize, cp.vals, ?_⟩, cp.ts, hi.run⟩
  refine ⟨by simpa using hn, ?_, ?_⟩
  · simpa only [Array.toList_append, List.length_append, Array.length_toList, dst, off] using cp.count
  · have hy := cp.ys
    rw [List.take_of_length_le (by rw [Array.length_toList])] at hy
    change EWsAt m.dmem (dst m0 72 + BitVec.ofNat 64 8) (y ++ xs).toList
    rw [add_dst, Array.toList_append]
    exact hy

end

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData} {k : Nat}

private theorem copy_one (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    {xs y vs : Array EW} {s : TState} {i : Nat} {m m0' : MachineData}
    (cp : AtCopy a s0 g0 m0 xs y vs s m0') (hi : CopyInv a m0 xs y vs s i m) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k+b28Offset) ∧ Copied a s0 g0 m0 xs y vs s st.data) ∨
      (st.pc = Host.addrOf (k+b27Offset) ∧ CopyInv a m0 xs y vs s (i+1) st.data))
      ⟨m, Host.addrOf (k+b27Offset)⟩ := by
  have hsz : xs.size + y.size ≤ 63 := by rw [cp.ysize]; exact cp.size
  have hY := cp.ysize
  have hV := cp.vsize
  have hy : 0 < y.size := by have := pre_step h; omega
  have hlt := hi.lt
  have ho : srcOff i + 24 ≤ 2096 := by unfold srcOff; omega
  have hd : tailOff y i + 24 ≤ 1592 := by unfold tailOff; omega
  let rs := [(loc m0 (srcOff i), 24), (dst m0 (tailOff y i), 24)]
  let e := Env.ofMachine m rs
  have wf : e.WF := wf_copy h hi.dataAt.fr ho hd
  have hm : Match e copyS m := by
    refine match_ofMachine ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · change (m.regs.getXReg .X9).toBitVec = loc m0 (srcOff i) + 0#64
      rw [BitVec.add_zero]; exact hi.src
    · change (m.regs.getXReg .X8).toBitVec = dst m0 (tailOff y i) + 0#64
      rw [BitVec.add_zero]; exact hi.dst
  refine exec_then (b27_in_code.trans hp.1 (by native_decide)) run_b27 wf hm fun st hm' pc ↦ ?_
  have hs : SameOutside m.dmem st.data.dmem (InRange (dst m0 (tailOff y i)) 24) :=
    NativeRustcVm.SameOutside.mono (hm'.sameOutside wf) fun _ hw ↦
      Written.inRange (r := 1) rfl (wf.noWrap 1 _ _ rfl) (by native_decide) hw
  obtain ⟨hf, ht⟩ := out_step h hi.dataAt.fr hd (Match.sp_eq hm hm' rfl) (hm'.kept wf) hs
  have hindex : i < xs.toList.length := by simpa using hlt
  have vx : EWAt m.dmem (loc m0 (srcOff i)) xs.toList[i] := by
    simpa only [srcOff, add_loc] using NativeRustcVm.ewsAt_getElem hi.dataAt.hxs hindex
  have vn : EWAt st.data.dmem (dst m0 (tailOff y i)) xs.toList[i] := by
    have hl := load_ew (e := e) (r := 0) (o := 0) (x := xs.toList[i])
      (by change EWAt m.dmem (loc m0 (srcOff i) + BitVec.ofNat 64 0) _; rw [NativeRustcVm.addr_add_zero]; exact vx)
    have hw := write_ew (r := 1) (o := 0) (v0 := .load 0 0 8) (v1 := .load 0 8 8) (v2 := .load 0 16 8)
      hm' rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    simp only [Sym.eval, hl.1, hl.2.1, hl.2.2, UInt64.ofBitVec_toBitVec, NativeRustcVm.addr_add_zero] at hw
    exact hw
  have hkx : EWsAt st.data.dmem (loc m0 32) xs.toList :=
    out_keep_loc h hd (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; omega) hi.dataAt.hxs hs
  have hkv : EWsAt st.data.dmem m0.regs.X2.toBitVec vs.toList := by
    have hv : EWsAt m.dmem (dst m0 0) vs.toList := by simpa [dst] using hi.dataAt.vals
    have hw : EWsAt st.data.dmem (dst m0 0) vs.toList :=
      out_keep h hd (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hV]; native_decide)
        (Or.inl (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hV]; unfold tailOff; omega)) hv hs
    simpa [dst] using hw
  have hkc := out_keep h hd (by rw [NativeRustcVm.length_wordBytes]; native_decide)
    (Or.inl (by rw [NativeRustcVm.length_wordBytes]; unfold tailOff; omega)) hi.dataAt.count hs
  have hl : (y.toList ++ xs.toList.take i).length = y.size+i := by simp; omega
  have hky : EWsAt st.data.dmem (dst m0 80) (y.toList ++ xs.toList.take i) :=
    out_keep h hd (by rw [NativeRustcVm.length_ewsBytes, hl]; unfold tailOff at hd; omega)
      (Or.inl (by rw [NativeRustcVm.length_ewsBytes, hl])) hi.dataAt.ys hs
  have hpfx : Prefix a m0 xs y vs s (i+1) st.data := by
    refine ⟨hf, hkx, hkv, hkc, ?_, ht s hi.dataAt.ts⟩
    rw [List.take_succ_eq_append_getElem hindex, ← List.append_assoc, NativeRustcVm.ewsAt_append,
      hl, NativeRustcVm.ewsAt_singleton, add_dst]
    exact ⟨hky,vn⟩
  have test : SBool.eval e (.not (.cmp .eq .W64 (.reg .X22) (.lit 1))) =
      !(decide (xs.size - i = 1)) := by
    simp only [SBool.eval, Sym.eval, e, Env.ofMachine_regs, CmpOp.apply, low_W64]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, UInt64.toNat_toBitVec, hi.left]
    rfl
  simp only [PcOk, test, Nat.add_assoc, b27_next] at pc
  by_cases hlast : i+1 = xs.size
  · have hlast' : xs.size - i = 1 := by omega
    simp only [hlast', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at pc
    exact .done _ (Or.inl ⟨pc, Prefix.done cp (hlast ▸ hpfx)⟩)
  · have hlast' : xs.size - i ≠ 1 := by omega
    simp only [decide_eq_false hlast', Bool.not_false, ↓reduceIte] at pc
    refine .done _ (Or.inr ⟨pc.trans (hp.label (j := b27Offset) label_12_at), hpfx, by omega, ?_, ?_, ?_⟩)
    · have he := hm'.regs .X9 _ rfl
      change (st.data.regs.getXReg .X9).toBitVec = loc m0 (srcOff i) + BitVec.ofNat 64 24 at he
      rw [he, add_loc]
      rfl
    · have he := hm'.regs .X8 _ rfl
      change (st.data.regs.getXReg .X8).toBitVec = dst m0 (tailOff y i) + BitVec.ofNat 64 24 at he
      rw [he, add_dst]
      congr 1
    · have he := congrArg BitVec.toNat (hm'.regs .X22 _ rfl)
      sym_simp at he
      change (st.data.regs.getXReg .X22).toNat =
        ((m.regs.getXReg .X22).toBitVec - 1#64).toNat at he
      simp only [BitVec.toNat_sub, UInt64.toNat_toBitVec, hi.left] at he
      rw [he]
      change ((2^64 - 1 + (xs.size-i)) % 2^64) = xs.size-(i+1)
      omega

/-- Dispatch on the old point length, then copy that many coordinates. -/
public theorem copy_spec (hp : Placed code k) (h : GkrStepPre a s0 g0 m0) {xs y vs : Array EW}
    {s : TState} {m : MachineData} (cp : AtCopy a s0 g0 m0 xs y vs s m)
    (done_ : ∀ m', Copied a s0 g0 m0 xs y vs s m' →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m', Host.addrOf (k+b28Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m, Host.addrOf (k+b25Offset)⟩ := by
  refine Bus.Gkr.Fr.runBlock h.1 N_ge rfl cp.fr (b25_in_code.trans hp.1 (by native_decide)) run_b25 rfl rfl
    (by native_decide) (by native_decide) fun st hf hd hm pc ↦ ?_
  have cmp : SBool.eval (envF m0 m) (.cmp .eq .W64 (.reg .X22) (.lit 0)) = decide (xs.size = 0) := by
    change CmpOp.eq.apply .W64 (m.regs.getXReg .X22).toBitVec 0#64 = _
    simp only [CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, UInt64.toNat_toBitVec, cp.args.count]
    rfl
  simp only [PcOk, cmp, Nat.add_assoc, b25_next] at pc
  by_cases h0 : xs.size = 0
  · simp only [h0, decide_true, ↓reduceIte] at pc
    have hz : Prefix a m0 xs y vs s xs.size st.data := h0 ▸ Prefix.start cp hf hd
    exact at_pc (pc.trans (hp.label (j := b28Offset) label_13_at)) (done_ _ (Prefix.done cp hz))
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at pc
    have hargs := cp.args.block hm (by native_decide)
    refine at_pc pc (Bus.Gkr.Fr.runBlock h.1 N_ge rfl hf (b26_in_code.trans hp.1 (by native_decide)) run_b26 rfl rfl
      (by native_decide) (by native_decide) fun st' hf' hd' hm' pc' ↦ ?_)
    simp only [PcOk, Nat.add_assoc, b26_next] at pc'
    have hstart : CopyInv a m0 xs y vs s 0 st'.data := by
      refine ⟨Prefix.start cp hf' (hd'.trans hd), Nat.pos_of_ne_zero h0, reg_loc hm' rfl, ?_, ?_⟩
      · rw [hm'.regs .X8 _ rfl]
        sym_simp
        change (st.data.regs.getXReg .X19).toBitVec * 24#64 + (st.data.regs.getXReg .X24).toBitVec = _
        rw [hargs.step, hargs.point, BitVec.add_comm, BitVec.mul_comm, ← add_dst]
        have hsz : m0.regs.X1.toBitVec = BitVec.ofNat 64 y.size := by
          apply BitVec.eq_of_toNat_eq
          rw [UInt64.toNat_toBitVec, cp.ysize, BitVec.toNat_ofNat, Nat.mod_eq_of_lt m0.regs.X1.toNat_lt]
        rw [hsz, ← BitVec.ofNat_mul]
        rfl
      · have he := reg_of hm' (r := .X22) (r' := .X22) rfl
        rw [he, hargs.count, Nat.sub_zero]
    refine at_pc pc' (Sym.loop (fun n st ↦ st.pc = Host.addrOf (k+b27Offset) ∧ ∃ i,
      xs.size-i = n ∧ CopyInv a m0 xs y vs s i st.data) (fun n st ⟨pc, i, hn, hi⟩ ↦ ?_)
      ⟨rfl, 0, Nat.sub_zero _, hstart⟩)
    refine (at_pc pc (copy_one hp h cp hi)).bind fun st' hq ↦ ?_
    rcases hq with ⟨p, hd⟩ | ⟨p, hn'⟩
    · exact (at_pc p (done_ _ hd)).mono fun _ hz ↦ Or.inl hz
    · exact .done _ (Or.inr ⟨xs.size-(i+1), by have := hn'.lt; omega, p, i+1, rfl, hn'⟩)

end NativeRustcVmArm.Bus.GkrStep
