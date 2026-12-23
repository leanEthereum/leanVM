module

public import NativeRustcVmArm.Whir.EachRowOfNextLevel.Mid
public import Bridge.NativeRustcVmArm.Code.Vm.Memset

namespace NativeRustcVmArm.Whir.EachRowOfNextLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmArm.Vm.EachRowOfNextLevel NativeVm.Model
open NativeRustcVm (Region EWAt wordOf)

public section

variable [Host] {k : Nat} {m0 d : MachineData} {a : Region} {q : BitVec 64} {rows : RowsW}

abbrev atBlock (k j : Nat) (m : MachineData) : MachineState := ⟨m, Host.addrOf (k + j)⟩

theorem atBlock_eq {s : MachineState} {k j : Nat} (h : s.pc = Host.addrOf (k + j)) :
    atBlock k j s.data = s := by cases s; cases h; rfl

omit [Host] in
/-- Read the closure word from the original argument bytes. -/
theorem closureLoad (h : Ctx a q rows m0) (f : FR m0 d) (i : Nat) (hi : i < 3) :
    (envAt m0 d [(rg m0 .X6, 24)]).load 1 (8 * i) 8 = (eachRowEnv m0 i).toBitVec := by
  have hs := inputSame h f ⟨rg m0 .X6, 24⟩ (by simp [Inputs]) h.env
  rw [load8_eq]
  change (wordOf d.dmem (off (rg m0 .X6) (8 * i))).toBitVec = _
  apply congrArg UInt64.toBitVec
  apply NativeRustcVm.wordOf_congr
  intro j hj
  simpa only [off_add] using hs (8 * i + j) (by change 8 * i + j < 24; omega)

/-- The prologue zeros its leaf and lane scratch. It only loads the closure if the input slice
is nonempty, and enters the loop with one byte-count increment of eight per query. -/
theorem enter (hp : Placed code k) (hmset : Spec (label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (h : Ctx a q rows m0) {R : MachineState → Prop}
    (empty : ∀ st, FR m0 st → Acc m0 st 0 1 → nr m0 = 0 →
      Eventually (step1 Host.exe) R (atBlock k b10Offset st))
    (loop : ∀ st, Inv rows m0 0 st 0 1 → Eventually (step1 Host.exe) R (atBlock k b3Offset st)) :
    Eventually (step1 Host.exe) R (atBlock k b0Offset m0) := by
  have h0 : Match (envAt m0 m0) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.stk frame_le (by native_decide), trivial⟩
      (by change m0.regs.SP.toBitVec = (m0.regs.SP.toBitVec - 2240#64) + 2240#64; bv_omega)
      trivial trivial trivial trivial
  have w0 : (envAt m0 m0).WF := wfFrame h.stk (fun _ hx ↦ hx)
  refine exec_then (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) run_b0 w0 h0 fun st1 h1 pc1 ↦ ?_
  have f1 : FR m0 st1.data := Frame.of_entry h.stk frame_le w0 h1 rfl (by native_decide)
    (fun _ hr ↦ by
      have hh : freeRegs keptSlots = [] := by native_decide
      exact (List.not_mem_nil (hh ▸ hr)).elim)
    (by native_decide)
  have out1 : st1.data.regs.X0.toBitVec = leafAddr m0 := h1.regs .X0 _ rfl
  have n1 : st1.data.regs.X2.toNat = 512 := congrArg BitVec.toNat (h1.regs .X2 (.lit 512) rfl)
  have prologueWrites := same_region h1 w0 (r := 0) (b := fb m0) (sz := F) rfl (by native_decide)
  have acc1 : Acc m0 st1.data 0 1 := h.init.keepStack h
    (NativeRustcVm.SameOutside.mono prologueWrites (fun _ hx ↦ inRange_frame hx frame_le h.stk.2.1))
  have hpre : MemsetPre st1.data := by
    change Mapped st1.data.dmem st1.data.regs.X0.toBitVec st1.data.regs.X2.toNat ∧
      NoWrap st1.data.regs.X0.toBitVec st1.data.regs.X2.toNat
    rw [out1, n1]
    exact Readable.sub (EachRow.frameRead f1 h.stk frame_le) (by decide : 40 + 512 ≤ F)
  · refine call_then pc1 hmset hpre fun ⟨d2, pc2⟩ hpc2 ⟨_, _, hc, hsv⟩ ↦ ?_
    simp only at hpc2
    subst pc2
    rw [out1, n1] at hc
    have hc' : ChangesIn st1.data d2 0 [⟨leafAddr m0, 512⟩] :=
      fun p hx ↦ hc p (fun hy ↦ hx (.inl ⟨_, .head _, hy⟩))
    obtain ⟨f2, mem2⟩ := callTemp (o := 40) (n := 512) (s := 0) h.stk f1 (by native_decide) (by native_decide)
      (by native_decide) hc' hsv
    have acc2 := acc1.keepStack h mem2
    have e21 : rg d2 .X21 = rg m0 .X3 := (savedBits hsv .X21 rfl).trans (h1.regs .X21 _ rfl)
    have e22 : rg d2 .X22 = rg m0 .X1 := (savedBits hsv .X22 rfl).trans (h1.regs .X22 _ rfl)
    have e24 : rg d2 .X24 = rg m0 .X6 := (savedBits hsv .X24 rfl).trans (h1.regs .X24 _ rfl)
    have e25 : rg d2 .X25 = rg m0 .X2 := (savedBits hsv .X25 rfl).trans (h1.regs .X25 _ rfl)
    have w2 := EachRow.frameWf f2 h.stk frame_le
    have m2 := frameMatch h.stk f2
    change Eventually (step1 Host.exe) R ⟨d2, Host.addrOf (k + (b0Offset + b0.length))⟩
    rw [b0_next]
    refine exec_then (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) run_b1 w2 m2 fun st3 m3 pc3 ↦ ?_
    obtain ⟨f3, mem3⟩ := blockTemps h.stk f2 w2 m2 m3 rfl (by native_decide)
    have acc3 := acc2.keepStack h mem3
    have g21 : rg st3.data .X21 = rg m0 .X3 := (m3.regs .X21 _ rfl).trans e21
    have g22 : rg st3.data .X22 = rg m0 .X1 := (m3.regs .X22 _ rfl).trans e22
    have g24 : rg st3.data .X24 = rg m0 .X6 := (m3.regs .X24 _ rfl).trans e24
    have g25 : rg st3.data .X25 = rg m0 .X2 := (m3.regs .X25 _ rfl).trans e25
    have pc3' : st3.pc = if rg m0 .X2 = 0#64 then Labels.label label_4 else Host.addrOf (k + b2Offset) := by
      simpa only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, Sym.low_W64, show (envAt m0 d2).regs .X25 = rg d2 .X25 from rfl,
        e25, Nat.add_assoc, b1_next, beq_iff_eq] using pc3
    by_cases hz : rg m0 .X2 = 0#64
    · have hpc : st3.pc = Host.addrOf (k + b10Offset) := by
        simpa only [pc3', hz, ↓reduceIte] using hp.label (j := b10Offset) label_4_at
      have hn : nr m0 = 0 := congrArg BitVec.toNat hz
      rw [← atBlock_eq hpc]
      exact empty _ f3 acc3 hn
    · have hpc : st3.pc = Host.addrOf (k + b2Offset) := by simp only [pc3', hz, ↓reduceIte]
      obtain ⟨d3, pc'⟩ := st3
      change pc' = _ at hpc
      subst pc'
      have w3 := wfInput h.stk f3 h.env
      have hm3 : Match (envAt m0 d3 [(rg m0 .X6, 24)]) setupS d3 := oneMatch h.stk f3 g24
      refine exec_then (b2_in_code.trans hp.1 (List.cons_ne_nil _ _)) run_b2 w3 hm3 fun st4 hm4 pc4 ↦ ?_
      have f4 : FR m0 st4.data := f3.of_regs hm3 hm4 w3 rfl (by native_decide) rfl
      have eq4 : st4.data.dmem = d3.dmem := hm4.dmem_eq w3 rfl
      have p4 : Ptrs m0 st4.data :=
        ⟨(hm4.regs .X21 _ rfl).trans g21, (hm4.regs .X24 _ rfl).trans (closureLoad h f3 2 (by native_decide)),
         (hm4.regs .X25 _ rfl).trans (closureLoad h f3 1 (by native_decide)),
         (hm4.regs .X28 _ rfl).trans (closureLoad h f3 0 (by native_decide)), by
           exact (hm4.regs .X29 (.ptr 0 2088) rfl).trans (show (Sym.ptr 0 2088).eval (envAt m0 d3 [(rg m0 .X6, 24)]) = _ from rfl)⟩
      have q4 : rg st4.data .X22 = queryAddr m0 0 := by
        refine (hm4.regs .X22 (.reg .X22) rfl).trans ?_
        change rg d3 .X22 = off (rg m0 .X1) 0
        rwa [off_zero]
      have l4 : rg st4.data .X27 = BitVec.ofNat 64 (8 * (nr m0 - 0)) := by
        refine (hm4.regs .X27 (.un (.ubfm 61 60) .W64 (.reg .X25)) rfl).trans ?_
        change UnOp.apply (.ubfm 61 60) .W64 (rg d3 .X25) = _
        rw [EachRow.lsl3, g25]
        rfl
      have hn : 0 < nr m0 := by
        by_contra hn
        exact hz (BitVec.eq_of_toNat_eq (by change nr m0 = 0; omega))
      have hpc4 : st4.pc = Host.addrOf (k + b3Offset) := by simpa only [PcOk, Nat.add_assoc, b2_next] using pc4
      have hi : Inv rows m0 0 st4.data 0 1 := ⟨f4, p4, q4, l4, hn, ⟨eq4 ▸ acc3.batAt, eq4 ▸ acc3.powAt⟩, rfl⟩
      exact (atBlock_eq hpc4) ▸ loop st4.data hi

end
end NativeRustcVmArm.Whir.EachRowOfNextLevel
