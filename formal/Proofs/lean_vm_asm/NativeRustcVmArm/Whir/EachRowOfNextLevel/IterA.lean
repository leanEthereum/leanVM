module

public import NativeRustcVmArm.Whir.EachRowOfNextLevel.Entry
public import NativeRustcVm.Transcript.RowsLeaf
public import Bridge.NativeRustcVmArm.Code.Vm.RowsLeaf

namespace NativeRustcVmArm.Whir.EachRowOfNextLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmArm.Vm.EachRowOfNextLevel NativeVm.Model
open NativeRustcVm (Region EWAt WordsAt wordOf)

@[expose] public section

structure Cursor (m0 d : MachineData) (j : Nat) : Prop where
  ptrs : Ptrs m0 d
  x22 : rg d .X22 = queryAddr m0 (j + 1)
  x27 : rg d .X27 = BitVec.ofNat 64 (8 * (nr m0 - j))

structure Ready (m0 d : MachineData) (j : Nat) (b w : EW) : Prop where
  frame : FR m0 d
  cur : Cursor m0 d j
  acc : Acc m0 d b w

end

public section

variable {k j : Nat} {m0 d d' : MachineData} {a : Region} {q : BitVec 64} {rows : RowsW}

theorem apartFrameSub (hs : StackOk m0 N) {p : BitVec 64} {n o k' : Nat}
    (ha : OffStack m0 p n N) (hk : o + k' ≤ F) : Apart p n (loc m0 o) k' := by
  have hf : (fb m0).toNat + F < 2 ^ 64 := by
    have he : (fb m0).toNat = m0.regs.SP.toNat - F := Frame.fb_toNat hs frame_le
    rw [he, Nat.sub_add_cancel (Nat.le_trans frame_le hs.2.1)]
    exact m0.regs.SP.toNat_lt
  have hap := frameApart hs ha
  unfold Apart at hap ⊢
  rw [toNat_off (by omega)]
  omega

theorem Cursor.keep (c : Cursor m0 d j) (h : ∀ r ∈ [XReg.X21, .X22, .X24, .X25, .X27, .X28, .X29],
    rg d' r = rg d r) : Cursor m0 d' j :=
  ⟨⟨(h .X21 (by simp)).trans c.ptrs.x21, (h .X24 (by simp)).trans c.ptrs.x24,
    (h .X25 (by simp)).trans c.ptrs.x25, (h .X28 (by simp)).trans c.ptrs.x28,
    (h .X29 (by simp)).trans c.ptrs.x29⟩, (h .X22 (by simp)).trans c.x22,
    (h .X27 (by simp)).trans c.x27⟩

theorem Cursor.call (c : Cursor m0 d j) (h : Saved d d') : Cursor m0 d' j :=
  c.keep fun r hr ↦ savedBits h r ((show ∀ r ∈ [XReg.X21, .X22, .X24, .X25, .X27, .X28, .X29],
    calleeSaved r = true by native_decide) r hr)

theorem queryIn (h : Ctx a q rows m0) (hj : j < nr m0) : WhirIn m0 (queryAddr m0 j) 8 N := by
  exact WhirIn.sub h.qin (by omega)

theorem queryLoad (h : Ctx a q rows m0) (f : FR m0 d) (hj : j < (qsOf m0).size) :
    (envAt m0 d [(queryAddr m0 j, 8)]).load 1 0 8 = (qsOf m0)[j].toBitVec := by
  have hj' : j < nr m0 := by
    change j < m0.regs.X2.toNat
    rwa [qs_size] at hj
  have hs : NativeRustcVm.Layout.Same m0.dmem d.dmem m0.regs.X1.toBitVec (8 * nr m0) :=
    inputSame h f ⟨rg m0 .X1, 8 * nr m0⟩ (by simp [Inputs]) h.qin
  have hw : wordOf d.dmem (queryAddr m0 j) = (qsOf m0)[j] := by
    simp only [qsOf, wordSlice, List.getElem_toArray, NativeRustcVm.getElem_wordsOf]
    apply NativeRustcVm.wordOf_congr
    intro i hi
    change d.dmem.get? (off (off m0.regs.X1.toBitVec (8 * j)) i) =
      m0.dmem.get? (off (off m0.regs.X1.toBitVec (8 * j)) i)
    rw [off_off]
    exact hs (8 * j + i) (by omega)
  rw [load8_eq, show (envAt m0 d [(queryAddr m0 j, 8)]).base 1 = queryAddr m0 j from rfl, BitVec.add_zero]
  exact congrArg UInt64.toBitVec hw

theorem leafLimit (h : Ctx a q rows m0) {ws : Array UInt64} {x : UInt64} (hw : rows.leaf x = some ws) :
    ws.size ≤ maxLeafWords := by
  unfold RowsW.leaf at hw
  cases hf : rows.positions.findIdx? (· == x) <;> rw [hf] at hw
  · cases hw
  · cases hw
    rw [NativeRustcVm.Transcript.RowsLeaf.leafAt_size]
    exact h.row.width_le

variable [Host]


theorem Cursor.block {env : Env} {s s' : SState} (c : Cursor m0 d j)
    (h0 : Match env s d) (h1 : Match env s' d') (hk : keepsRegs s s'
      [.X21, .X22, .X24, .X25, .X27, .X28, .X29] = true) : Cursor m0 d' j := by
  simp only [keepsRegs, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hk
  refine c.keep fun r hr ↦ ?_
  obtain ⟨hv, he⟩ := hk.1 r hr
  obtain ⟨v, h⟩ := Option.isSome_iff_exists.mp hv
  exact congrArg UInt64.toBitVec (Match.reg_eq h0 h1 h (he.trans h))

omit [Host] in
theorem emptyWf (d : MachineData) : (Env.ofMachine d []).WF :=
  Env.wf_of trivial .nil

theorem regsMatch (d : MachineData) : Match (Env.ofMachine d []) regsS d :=
  match_ofMachine trivial rfl trivial trivial trivial trivial

abbrev leafSpec (a : Region) (q : BitVec 64) (rows : RowsW) :=
  Spec (Labels.label NativeRustcVmArm.Vm.RowsLeaf.entryLabel) (RowsLeafPre a q rows) (RowsLeafPost rows)

/-- Read the next query, authenticate that row with `Rows::leaf`, and branch on exactly its
option tag. On success the next block also has the exact width and initialized words. -/
theorem openRow (hp : Placed code k) (hleaf : leafSpec a q rows) (h : Ctx a q rows m0)
    {b w : EW} (hi : Inv rows m0 j d b w) {R : MachineState → Prop}
    (fail : ∀ st, FR m0 st → remaining rows m0 0 (0, 1) = none →
      Eventually (step1 Host.exe) R (atBlock k b11Offset st))
    (next : ∀ st ws, Ready m0 st j b w → st.regs.X1.toNat = ws.size → ws.size ≤ maxLeafWords →
      WordsAt st.dmem (leafAddr m0) ws.toList →
      remaining rows m0 (j + 1) (rowStep m0 (b, w) ws) = remaining rows m0 0 (0, 1) →
      Eventually (step1 Host.exe) R (atBlock k b5Offset st)) :
    Eventually (step1 Host.exe) R (atBlock k b3Offset d) := by
  have hqin := queryIn h hi.lt
  have w0 := wfInput h.stk hi.frame hqin
  have m0' : Match (envAt m0 d [(queryAddr m0 j, 8)]) queryS d := oneMatch h.stk hi.frame hi.x22
  have hj : j < (qsOf m0).size := qs_size.symm ▸ hi.lt
  let x := (qsOf m0)[j]
  refine exec_then (b3_in_code.trans hp.1 (List.cons_ne_nil _ _)) run_b3 w0 m0' fun s1 mm1 pc1 ↦ ?_
  have f1 : FR m0 s1.data := hi.frame.of_regs m0' mm1 w0 rfl (by native_decide) rfl
  have mem1 : s1.data.dmem = d.dmem := mm1.dmem_eq w0 rfl
  have x0 : s1.data.regs.X0.toBitVec = rg m0 .X3 := (mm1.regs .X0 _ rfl).trans hi.ptrs.x21
  have x1 : s1.data.regs.X1 = x := UInt64.toBitVec_inj.mp ((mm1.regs .X1 _ rfl).trans (queryLoad h hi.frame hj))
  have x2 : s1.data.regs.X2.toBitVec = leafAddr m0 := mm1.regs .X2 _ rfl
  have c1 : Cursor m0 s1.data j :=
    ⟨⟨(mm1.regs .X21 _ rfl).trans hi.ptrs.x21, (mm1.regs .X24 _ rfl).trans hi.ptrs.x24,
      (mm1.regs .X25 _ rfl).trans hi.ptrs.x25, (mm1.regs .X28 _ rfl).trans hi.ptrs.x28,
      (mm1.regs .X29 _ rfl).trans hi.ptrs.x29⟩,
     (mm1.regs .X22 (.ptr 1 8) rfl).trans (by change off (queryAddr m0 j) 8 = _; rw [off_off]; congr 2),
     (mm1.regs .X27 _ rfl).trans hi.x27⟩
  have pre : RowsLeafPre a q rows s1.data := by
    change StackOk _ rowsLeafStack ∧ RowsAt _ s1.data.regs.X0.toBitVec a q rows ∧ _
    rw [x0, x2]
    have ow := Readable.sub (EachRow.frameRead f1 h.stk frame_le) (by decide : 40 + 8 * maxLeafWords ≤ F)
    refine ⟨f1.stackOk h.stk (by native_decide) (by native_decide), rowsKeep h f1, h.rin.1.2, h.pin.1.2, h.ain.1.2,
      ow.1, ow.2, ?_, ?_, ?_⟩
    all_goals
      apply NativeRustcVmArm.Transcript.Apart.symm'
      apply apartFrameSub h.stk (by first | exact h.rin.2 | exact h.ain.2 | exact h.pin.2)
      native_decide
  refine call_then pc1 hleaf pre fun ⟨d2, pc2⟩ hpc2 ⟨tag, vals, hc, hsv⟩ ↦ ?_
  simp only at hpc2
  subst pc2
  rw [x1] at tag vals
  rw [x2] at vals hc
  have hc' : ChangesIn s1.data d2 0 [⟨leafAddr m0, 512⟩] :=
    fun p hx ↦ hc p (fun hy ↦ hx (.inl ⟨_, .head _, hy⟩))
  obtain ⟨f2, mem2⟩ := callTemp (o := 40) (n := 512) (s := 0) h.stk f1 (by native_decide) (by native_decide) (by native_decide) hc' hsv
  have c2 := c1.call hsv
  have a2 : Acc m0 d2 b w := (show Acc m0 s1.data b w from ⟨mem1 ▸ hi.acc.batAt, mem1 ▸ hi.acc.powAt⟩).keepStack h mem2
  have w2 := emptyWf d2
  have m2 := regsMatch d2
  change Eventually (step1 Host.exe) R ⟨d2, Host.addrOf (k + (b3Offset + b3.length))⟩
  rw [b3_next]
  refine exec_then (b4_in_code.trans hp.1 (List.cons_ne_nil _ _)) run_b4 w2 m2 fun s3 mm3 pc3 ↦ ?_
  have m3 : s3.data.dmem = d2.dmem := mm3.dmem_eq w2 rfl
  have f3 : FR m0 s3.data := f2.change (R := fun _ ↦ False) (fun _ _ ↦ by rw [m3]) (fun _ hx ↦ hx.elim)
    (fun _ _ _ _ hn ↦ hn) (fun _ hr hn ↦ absurd (noFree hr) hn) (mm3.sp_eq m2 rfl).symm (mm3.kept w2)
  have pc : s3.pc = if rg d2 .X0 = 1#64 then Host.addrOf (k + b5Offset) else Labels.label label_5 := by
    simpa [PcOk, SBool.eval, Sym.eval, CmpOp.apply, Sym.low_W64, Nat.add_assoc, b4_next, Env.ofMachine, rg] using pc3
  have xt : rg d2 .X0 = (okWord (rows.leaf x).isSome).toBitVec := congrArg UInt64.toBitVec tag
  have hmodel := (remaining_succ (rows := rows) hj (b, w)).symm.trans hi.model
  cases hl : rows.leaf x with
  | none =>
    have hpc : s3.pc = Host.addrOf (k + b11Offset) := by
      rw [pc, xt, hl]; exact hp.label (j := b11Offset) label_5_at
    rw [← atBlock_eq hpc]
    exact fail _ f3 (by change (rows.leaf x).bind _ = _ at hmodel; rw [hl] at hmodel; exact hmodel.symm)
  | some ws =>
    have hpc : s3.pc = Host.addrOf (k + b5Offset) := by rw [pc, xt, hl]; rfl
    rw [← atBlock_eq hpc]
    have c3 := c2.block m2 mm3 (by native_decide)
    have ⟨hn, hw⟩ := vals ws hl
    have x1' : s3.data.regs.X1 = d2.regs.X1 := UInt64.toBitVec_inj.mp (mm3.regs .X1 _ rfl)
    refine next _ ws ⟨f3, c3, ⟨m3 ▸ a2.batAt, m3 ▸ a2.powAt⟩⟩ (x1' ▸ hn) (leafLimit h hl) (m3 ▸ hw) ?_
    change (rows.leaf x).bind _ = _ at hmodel
    rw [hl] at hmodel
    exact hmodel

end
end NativeRustcVmArm.Whir.EachRowOfNextLevel
