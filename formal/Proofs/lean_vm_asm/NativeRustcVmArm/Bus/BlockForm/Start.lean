module

public import NativeRustcVmArm.Bus.BlockForm.Span
public import Bridge.NativeRustcVmArm.Code.Vm.Memcpy.Names

namespace NativeRustcVmArm.Bus.BlockForm

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.BlockForm
open NativeRustcVmArm.Layout (infix_of)
open NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm.Transcript (off)

set_option linter.concreteInstances false
public section
variable [Host] {k : Nat}

abbrev Copy := Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost

omit [Host] in
private theorem slice_readable {m : MachineData} {a : BitVec 64} {N o n : Nat}
    (hr : Readable m a N) (hn : 0 < n) (ho : o + n ≤ N) : Readable m (off a o) n := by
  have hw : a.toNat + N ≤ 2 ^ 64 := hr.2
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · change (m.dmem.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome = true
    rw [NativeRustcVm.addr_add_add]; exact hr.1 _ (by omega)
  · change (a + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64
    rw [NativeRustcVm.toNat_add_ofNat (by omega)]; omega

omit [Host] in
private theorem copy_transfer {m m' : MachineData} {dst src : BitVec 64} {n : Nat}
    (h : MemcpyPost m m') (hd : m.regs.X0.toBitVec = dst) (hs : m.regs.X1.toBitVec = src)
    (hn : m.regs.X2.toNat = n) :
    ∀ i < n, ∀ x, m.dmem.get? (src + BitVec.ofNat 64 i) = some x →
      m'.dmem.get? (dst + BitVec.ofNat 64 i) = some x := by
  have hb := h.2.1
  rw [hd, hs, hn] at hb
  intro i hi x hx
  have he := hb i (by simpa [NativeRustcArm.bytesOf] using hi)
  simpa only [NativeRustcArm.bytesOf, List.getElem_map, List.getElem_range, hx, Option.getD_some] using he

omit [Host] in
private theorem copy_pre {st : MachineData} {dst src : BitVec 64} {n : Nat}
    (hd : st.regs.X0.toBitVec = dst) (hs : st.regs.X1.toBitVec = src) (hn : st.regs.X2.toNat = n)
    (hrd : Readable st dst n) (hrs : Readable st src n) (hap : Apart dst n src n) : MemcpyPre st := by
  unfold MemcpyPre
  rw [hd, hs, hn]
  exact ⟨hrd.1, hrs.1, hrd.2, hrs.2, hap⟩

private theorem match_output {m st : MachineData} (hS : StackOk m blockFormStack)
    (hf : Frame m st) (hx : (st.regs.getXReg .X19).toBitVec = output m) :
    Match (Env.ofMachine st [(base m 96, 96), (output m, formBufBytes)]) s1 st :=
  match_ofMachine ⟨rfl, fun _ ↦ Bus.base_aligned hS frame_le rfl, rfl, nofun, trivial⟩
    (by simpa [Sym.eval] using hf.sp) ⟨by simpa [Sym.eval] using hx, trivial⟩ trivial trivial trivial

omit [Host] in
private theorem output_write {m st : MachineData} (h : Readable m (output m) formBufBytes)
    {w : Write} (hw : w.r = 1 ∧ w.off + w.n ≤ formBufBytes) :
    WriteOk (Env.ofMachine st [(base m 96, 96), (output m, formBufBytes)]) 96 slots (outs m) w :=
  writeOk_two' (fun _ hi ↦ NativeRustcVm.inRange_add hi (by
    have hn : (output m).toNat + formBufBytes ≤ 2 ^ 64 := h.2; omega)) (.inr hw)

/-- Initialize the count and packed constant term, copying the entire 24-byte coefficient. -/
theorem start (hp : Placed code k) (hmcp : Copy) {m : MachineData} (hpre : BlockFormPre m)
    {R : MachineState → Prop}
    (next : ∀ st, st.pc = Host.addrOf (k + b9Offset) → Inv m 0 st.data → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Labels.label entryLabel⟩ := by
  have ⟨hS, _, htu, _, hFo, _, _, hBeta⟩ := hpre
  have hN := hS.2.1
  have hwf0 := Bus.wf_frame hS frame_le (fun _ h ↦ h)
  have hm0 : Match (Env.ofMachine m [(base m 96, 96)]) s0 m :=
    match_ofMachine ⟨rfl, fun _ ↦ Bus.base_aligned hS frame_le rfl, trivial⟩
      (by simp only [Sym.eval, Env.base_ofMachine_eq, List.getElem?_cons_zero, Option.map_some, Option.getD_some];
          exact base_add_eq.symm) trivial trivial trivial trivial
  rw [show Labels.label entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf0 hm0 fun st1 hm1 hpc1 ↦ ?_
  have hf1 : Frame m st1.data := Fr.ofPrologue hN frame_le hm1 hwf0 rfl (by native_decide) slots_le (by native_decide) (by native_decide)
  have k19 : st1.data.regs.getXReg .X19 = m.regs.X4 := mov_reg hm1 (r' := .X4) rfl
  have k20 : st1.data.regs.getXReg .X20 = m.regs.X2 := mov_reg hm1 (r' := .X2) rfl
  have k21 : st1.data.regs.getXReg .X21 = m.regs.X1 := mov_reg hm1 (r' := .X1) rfl
  have k22 : st1.data.regs.getXReg .X22 = m.regs.X0 := mov_reg hm1 (r' := .X0) rfl
  have d1 : st1.data.regs.X0.toBitVec = localAddr m 2 := by
    change (st1.data.regs.getXReg .X0).toBitVec = _
    simpa [Sym.eval, localAddr] using hm1.regs .X0 _ rfl
  have s1' : st1.data.regs.X1.toBitVec = m.regs.X3.toBitVec := congrArg UInt64.toBitVec (mov_reg hm1 (r := .X1) (r' := .X3) rfl)
  have n1 : st1.data.regs.X2.toNat = 24 := by
    rw [← UInt64.toNat_toBitVec, show st1.data.regs.X2.toBitVec = 24#64 from hm1.regs .X2 _ rfl]; rfl
  have hr1 := local_readable hS hf1 (o := 2) (n := 24) (by native_decide)
  have hb : Readable m m.regs.X3.toBitVec 24 := hBeta.1
  have hba : OffStack m m.regs.X3.toBitVec 24 blockFormStack := hBeta.2
  have ha1 : Apart (localAddr m 2) 24 m.regs.X3.toBitVec 24 := by
    have hb' := base_toNat (m0 := m) (F := 96) (frame_le.trans hN)
    have hsp := m.regs.SP.toNat_lt
    have hv : (localAddr m 2).toNat = (base m 96).toNat + 2 := NativeRustcVm.toNat_add_ofNat (by omega)
    exact (NativeRustcVm.Apart.mono_right (apart_frame hN frame_le hba) (by omega) (by omega)).symm
  have hP1 := copy_pre d1 s1' n1 hr1 (Bus.Fr.readable hf1 hb) ha1
  have hb1 : NativeRustcVm.EWAt st1.data.dmem m.regs.X3.toBitVec (NativeRustcVm.ewOf m.dmem m.regs.X3.toBitVec) := by
    apply NativeRustcVm.Layout.EWAt.of_same (NativeRustcVm.ewAt_of_mapped hb.1) _ le_rfl
    intro i hi
    apply hm1.get?_mem0 hwf0
    intro hq
    have hr := Bus.frame_mapped hS frame_le
    have hlocal : InRange (base m 96) 96 (m.regs.X3.toBitVec + BitVec.ofNat 64 i) := by
      obtain ⟨w, hw, b, sz, he, hlo, hhi⟩ := hq
      have hw0 : w.r = 0 := (show ∀ w ∈ (after b0 s0).mem, w.r = 0 by native_decide) w hw
      rw [hw0] at he
      cases he
      rw [Sym.inRange_iff hr.2]
      have hw1 := (show ∀ w ∈ (after b0 s0).mem, w.off + w.n ≤ 96 by native_decide) w hw
      omega
    exact NativeRustcVm.Apart.not_inRange_add (apart_frame hN frame_le hba)
      hb.2 (Bus.frame_mapped hS frame_le).2 hi hlocal
  refine Fr.callW hf1 keep_callee hmcp (W := InRange (localAddr m 2) 24)
    (fun m' h ↦ ⟨by simpa only [d1, n1] using h.2.2.1, h.2.2.2⟩)
    (fun _ h ↦ .inl (inRange_local hN frame_le (by decide : 2 + 24 ≤ 96) h))
    (fun p hp i hi ↦ slot_not_local (frame_le.trans hN) (by have := slots_ge p hp; omega)
      (by have := slots_le p hp; omega)) hpc1 hP1 fun m2 hf2 hq2 cs2 ↦ ?_
  have htr1 := copy_transfer hq2 d1 s1' n1
  have h19 : m2.regs.getXReg .X19 = m.regs.X4 := (cs2 _ rfl).trans k19
  have ho : (m2.regs.getXReg .X19).toBitVec = output m := congrArg UInt64.toBitVec h19
  have hwf2 := Bus.wf_frame2 hS frame_le hf2.kept hFo.1 hFo.2
  have hm2 := match_output hS hf2 ho
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 hwf2 rfl hm2 fun st3 hm3 hpc3 ↦ ?_
  have hf3 := Fr.ofBlockW hf2 hm2 hm3 hwf2 rfl rfl (ofBlock_keep (by native_decide)) rfl frame_le hN slots_le
    (fun w h ↦ output_write hFo.1 ((show ∀ w ∈ (after b1 s1).mem, w.r = 1 ∧ w.off + w.n ≤ formBufBytes by native_decide) w h))
  have K3 : KeepRegs [.X19, .X20, .X21, .X22] m2 st3.data := KeepRegs.of_block' hm2 hm3 rfl
  have d3 : st3.data.regs.X0.toBitVec = off (output m) 14 := by
    change (st3.data.regs.getXReg .X0).toBitVec = _
    simpa [off, Sym.eval] using hm3.regs .X0 _ rfl
  have s3' : st3.data.regs.X1.toBitVec = base m 96 := by
    change (st3.data.regs.getXReg .X1).toBitVec = _
    simpa [Sym.eval] using hm3.regs .X1 _ rfl
  have n3 : st3.data.regs.X2.toNat = 26 := by
    rw [← UInt64.toNat_toBitVec, show st3.data.regs.X2.toBitVec = 26#64 from hm3.regs .X2 _ rfl]; rfl
  have hsrc3 : Readable st3.data (base m 96) 26 := by simpa using local_readable hS hf3 (o := 0) (n := 26) (by native_decide)
  have hdest3 := slice_readable (Bus.Fr.readable hf3 hFo.1) (by decide : 0 < 26) (by decide : 14 + 26 ≤ formBufBytes)
  have hroom : 40 ≤ formBufBytes := by native_decide
  have hnout : (output m).toNat + formBufBytes ≤ 2 ^ 64 := hFo.1.2
  have hnout' : NoWrap (output m) formBufBytes := hFo.1.2
  have houtNat : (off (output m) 14).toNat = (output m).toNat + 14 := by
    exact NativeRustcVm.toNat_add_ofNat (by omega)
  have hap3 : Apart (off (output m) 14) 26 (base m 96) 26 :=
    NativeRustcVm.Apart.mono (out_frame hpre) (by omega) (by omega) le_rfl (by omega)
  have hP3 := copy_pre d3 s3' n3 hdest3 hsrc3 hap3
  have hout3 : ∀ q, InRange (off (output m) 14) 26 q → outs m q := by
    intro q hq
    change InRange (output m) formBufBytes q
    rw [Sym.inRange_iff hdest3.2] at hq
    change (off (output m) 14).toNat ≤ q.toNat ∧ q.toNat < (off (output m) 14).toNat + 26 at hq
    rw [houtNat] at hq
    apply (Sym.inRange_iff (a := q) hnout').mpr
    omega
  refine Fr.callW hf3 keep_callee hmcp (W := InRange (off (output m) 14) 26)
    (fun m' h ↦ ⟨by simpa only [d3, n3] using h.2.2.1, h.2.2.2⟩) (fun q h ↦ .inr (hout3 q h))
    (fun p hp i hi hq ↦ outs_frame hpre _ (hout3 _ hq) (by
      rw [NativeRustcVm.addr_add_add]; apply NativeRustcVm.inRange_add (by have := slots_le p hp; omega)
      have := (Bus.frame_mapped hS frame_le).2
      change (base m 96).toNat + 96 ≤ 2 ^ 64 at this
      have := slots_le p hp; omega)) hpc3 hP3 fun m4 hf4 hq4 cs4 ↦ ?_
  have htr2 := copy_transfer hq4 d3 s3' n3
  have K4 : KeepRegs [.X19, .X20, .X21, .X22] m2 m4 := K3.trans (KeepRegs.of_call cs4 rfl)
  have hwf4 := Bus.wf_frame2 hS frame_le hf4.kept hFo.1 hFo.2
  have hm4 : Match (Env.ofMachine m4 [(base m 96, 96), (output m, formBufBytes)]) s2 m4 :=
    match_output hS hf4 (by rw [K4 _ (by simp), ho])
  refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwf4 rfl hm4 fun st5 hm5 hpc5 ↦ ?_
  have hf5 := Fr.ofBlockW hf4 hm4 hm5 hwf4 rfl rfl (ofBlock_keep (by native_decide)) rfl frame_le hN slots_le
    (fun w h ↦ output_write hFo.1 ((show ∀ w ∈ (after b2 s2).mem, w.r = 1 ∧ w.off + w.n ≤ formBufBytes by native_decide) w h))
  have K5 : KeepRegs [.X19, .X20, .X21, .X22] m2 st5.data := K4.trans (KeepRegs.of_block' hm4 hm5 rfl)
  have hx22 : m4.regs.getXReg .X22 = m.regs.X0 := by rw [K4 _ (by simp), cs2 _ rfl, k22]
  have hpc5' := (pc_of_cond hpc5).2 (by
    sym_simp
    simp only [Env.ofMachine_regs, ult_toNat, beq_toNat, UInt64.toNat_toBitVec, BitVec.toNat_ofNat, hx22]
    have ht : m.regs.X0.toNat < 161 := tuples_length ▸ htu
    simp_all only [Nat.reducePow, Nat.reduceMod, decide_eq_true_eq,
      Bool.and_eq_false_iff, Bool.not_eq_false']; omega)
  refine span hp hpre hpc5' hf5 ((K5 _ (by simp)).trans h19) ?_ ?_ ?_ ?_ next
  · rw [K5 _ (by simp), cs2 _ rfl, k20]
  · rw [K5 _ (by simp), cs2 _ rfl, k21]
  · rw [K5 _ (by simp), cs2 _ rfl, k22]
  · have hs3 : SameOutside m2.dmem st3.data.dmem (InRange (off (output m) 8) 6) :=
      same_of_writes_in hm3 hwf2 (r := 1) (lo := 8) (hi := 14) rfl hFo.1.2
        (by native_decide) (by native_decide) (by native_decide)
    have hs5 : SameOutside m4.dmem st5.data.dmem (InRange (off (output m) 0) 8) :=
      same_of_writes_in hm5 hwf4 (r := 1) (lo := 0) (hi := 8) rfl hFo.1.2
        (by native_decide) (by native_decide) (by native_decide)
    have h8 : (off (output m) 8).toNat = (output m).toNat + 8 :=
      NativeRustcVm.toNat_add_ofNat (by omega)
    have hc : NativeRustcVm.EWAt st5.data.dmem (off (output m) 16)
        (NativeRustcVm.ewOf m.dmem m.regs.X3.toBitVec) := by
      have hmove : ∀ i < 24, ∀ x, st1.data.dmem.get? (m.regs.X3.toBitVec + BitVec.ofNat 64 i) = some x →
          st5.data.dmem.get? (off (output m) 16 + BitVec.ofNat 64 i) = some x := by
        intro i hi x hx
        have h1 := htr1 i hi x hx
        have h3 : st3.data.dmem.get? (localAddr m 2 + BitVec.ofNat 64 i) = some x := by
          rw [hs3 _ (by
            intro hq
            apply outs_frame hpre (localAddr m 2 + BitVec.ofNat 64 i)
            · change InRange (output m) formBufBytes _
              apply (Sym.inRange_iff (a := localAddr m 2 + BitVec.ofNat 64 i) hnout').mpr
              rw [Sym.inRange_iff (by omega : (off (output m) 8).toNat + 6 ≤ 2 ^ 64)] at hq
              change (off (output m) 8).toNat ≤ _ ∧ _ < (off (output m) 8).toNat + 6 at hq
              rw [h8] at hq
              omega
            · apply inRange_local (F := 96) (N := 96) (o := 2) (n := 24)
                (frame_le.trans hN) le_rfl (by native_decide)
              apply NativeRustcVm.inRange_add hi
              have hh : (localAddr m 2).toNat + 24 ≤ 2 ^ 64 := hr1.2
              omega)]
          exact h1
        have h4 := htr2 (2 + i) (by omega) x (by simpa [localAddr, NativeRustcVm.addr_add_add] using h3)
        rw [show off (output m) 14 + BitVec.ofNat 64 (2 + i) = off (output m) 16 + BitVec.ofNat 64 i by
          simp only [off, NativeRustcVm.addr_add_add]
          rw [show 14 + (2 + i) = 16 + i by omega]] at h4
        rw [hs5 _ (by
          intro hq
          have hq' : InRange (output m) 8 (output m + BitVec.ofNat 64 (16 + i)) := by
            simpa [off, NativeRustcVm.addr_add_add] using hq
          rw [Sym.inRange_iff (by omega : (output m).toNat + 8 ≤ 2 ^ 64),
            NativeRustcVm.toNat_add_ofNat (by omega)] at hq'
          omega)]
        exact h4
      rw [NativeRustcVm.ewAt_iff] at hb1 ⊢
      exact ⟨by simpa using wordAt_transfer hmove (o := 0) (by native_decide) (by simpa using hb1.1),
        by simpa [off, NativeRustcVm.addr_add_add] using wordAt_transfer hmove (o := 8) (by native_decide) hb1.2.1,
        by simpa [off, NativeRustcVm.addr_add_add] using wordAt_transfer hmove (o := 16) (by native_decide) hb1.2.2⟩
    have hdeg : NativeRustcVm.BytesAt st3.data.dmem (off (output m) 8) (NativeRustcVm.shortBytes 0) := by
      have h := hm3.bytesAt_write (r := 1) (o := 8) (n := 2) (v := .lit 0) rfl (by native_decide) (by native_decide)
      simp only [Sym.eval] at h
      change NativeRustcVm.BytesAt _ _ ((List.range 2).map (byteOf (0 : BitVec 64))) at h
      rwa [show (List.range 2).map (byteOf (0 : BitVec 64)) = NativeRustcVm.shortBytes 0 by native_decide] at h
    have hdegN : NativeRustcVm.NoWrap (off (output m) 8) (NativeRustcVm.shortBytes 0).length := by
      change (off (output m) 8).toNat + 2 ≤ 2 ^ 64
      omega
    have hdeg4 := NativeRustcVm.BytesAt.of_sameOutside_apart hdeg hq4.2.2.1
      (by rw [d3, n3]; left; change (off (output m) 8).toNat + 2 ≤ (off (output m) 14).toNat
          rw [h8, houtNat]; omega)
      hdegN (by rw [d3, n3]; exact hdest3.2)
    have hdeg5 := NativeRustcVm.BytesAt.of_sameOutside_apart hdeg4 hs5
      (by right; change (output m + BitVec.ofNat 64 0).toNat + 8 ≤ (off (output m) 8).toNat
          rw [add_zero', h8])
      hdegN (by change (output m + BitVec.ofNat 64 0).toNat + 8 ≤ 2 ^ 64
                rw [add_zero']; omega)
    rw [show g m 0 = FormW.const (NativeRustcVm.ewOf m.dmem m.regs.X3.toBitVec) from bf_zero _ _ _]
    refine ⟨show 1 ≤ formCap by native_decide, ?_, fun i hi ↦ ?_⟩
    · change NativeRustcVm.WordAt st5.data.dmem (output m) 1
      simpa [Sym.eval] using wordAt_write hm5 (r := 1) (o := 0) (v := .lit 1) rfl (by native_decide) (by native_decide)
    · have h : i = 0 := by simpa [FormW.const] using hi
      subst i
      exact ⟨show 0 ≤ 2 by native_decide, by simpa [off, FormW.const] using hdeg5, nofun, nofun,
        by simpa [off, NativeRustcVm.addr_add_add, FormW.const] using hc⟩

end
end NativeRustcVmArm.Bus.BlockForm
