module

public import NativeRustcVmArm.Sumcheck.QueryOpenings.Frame
import NativeRustcVm.Transcript.Update
import NativeVm.Equiv.Opening
public meta import NativeRustcVmArm.Transcript.FrameRun
public meta import NativeRustcVmArm.Transcript.Glue

/-! The root checks and frame setup of AArch64 `TState::query_openings`. -/

namespace NativeRustcVmArm.Sumcheck.QueryOpenings

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateQueryOpenings
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region WordAt WordsAt)

public section

/-- The selected root and the inputs that the sort and row phases receive. -/
structure EntryAt (a : Region) (s : TState) (Q : Array UInt64) (m0 : MachineData)
    (root : RootW) (d : MachineData) : Prop where
  body : BodyAt m0 d
  get : s.roots[m0.regs.X2.toNat]? = some root
  row : root.row ≤ root.width
  width : root.width ≤ maxLeafWords
  ts : TStateAt d.dmem (transcript m0) a s
  qs : WordsAt d.dmem m0.regs.X3.toBitVec Q.toList
  x3 : d.regs.X3 = m0.regs.X3
  x4 : d.regs.X4 = m0.regs.X4
  x19 : d.regs.X19 = m0.regs.X5
  x21 : d.regs.X21.toNat = root.width
  x23 : d.regs.X23.toNat = root.row
  x24 : d.regs.X24.toNat = root.width - root.row
  x25 : d.regs.X25 = root.digest[0]
  x27 : d.regs.X27.toNat = root.height
  x28 : d.regs.X28 = m0.regs.X0
  x29 : d.regs.X29 = m0.regs.X1
  digest : WordsAt d.dmem (off (fb m0) 8) [root.digest[3], root.digest[2], root.digest[1]]

end

private structure Before (m0 d : MachineData) : Prop where
  dm : d.dmem = m0.dmem
  sp : d.regs.SP = m0.regs.SP
  regs : ∀ r : XReg, r ≠ .X8 → d.regs.getXReg r = m0.regs.getXReg r

private theorem Before.saved {m0 d : MachineData} (h : Before m0 d) : Saved m0 d :=
  ⟨fun r hr ↦ h.regs r (fun e ↦ by subst r; cases hr), h.sp, by rw [h.dm]; exact fun _ hp ↦ hp⟩

private theorem u64Nat {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

private abbrev rootBase (m0 : MachineData) : BitVec 64 :=
  off (transcript m0) (56 * m0.regs.X2.toNat)

private structure RootRegs (m0 d : MachineData) (root : RootW) : Prop where
  x0 : d.regs.X0 = m0.regs.X0
  x1 : d.regs.X1 = m0.regs.X1
  x3 : d.regs.X3 = m0.regs.X3
  x4 : d.regs.X4 = m0.regs.X4
  x5 : d.regs.X5 = m0.regs.X5
  x8 : d.regs.X8.toBitVec = rootBase m0
  x21 : d.regs.X21.toNat = root.width
  x23 : d.regs.X23.toNat = root.row
  x24 : d.regs.X24.toNat = root.width - root.row

variable [Host] {a : Region} {s : TState} {Q : Array UInt64} {m0 : MachineData} {k : Nat}

private theorem rootRegion (h : QueryOpeningsPre a s Q m0) (hi : m0.regs.X2.toNat < s.roots.size) :
    Mapped m0.dmem (rootBase m0) 440 ∧ NoWrap (rootBase m0) 440 ∧
      Apart (fb m0) frameBytes (rootBase m0) 440 := by
  have ht := (pre_tstate h).footprint.1
  have hcnt : s.roots.size ≤ 6 := (pre_tstate h).roots_le
  have hsub : 56 * m0.regs.X2.toNat + 440 ≤ 728 := by omega
  have hn : (transcript m0).toNat + 728 ≤ 2 ^ 64 := ht.2
  have hb : (rootBase m0).toNat = (transcript m0).toNat + 56 * m0.regs.X2.toNat :=
    toNat_off (by omega)
  have hf := frame_toNat h.1.2.1 frame_le
  have hsp := h.1.2.1
  have hs : (stackBelow m0 queryOpeningsStack).toNat = m0.regs.SP.toNat - queryOpeningsStack :=
    frame_toNat hsp le_rfl
  have ha := (pre_state_ok h).1
  refine ⟨NativeRustcVm.Mapped.sub ht.1 hsub, by show _ ≤ _; rw [hb]; omega, ?_⟩
  change (transcript m0).toNat + 728 ≤ (stackBelow m0 queryOpeningsStack).toNat ∨
    (stackBelow m0 queryOpeningsStack).toNat + queryOpeningsStack ≤ (transcript m0).toNat at ha
  rw [hs] at ha
  change _ ∨ _
  rw [show (fb m0).toNat = _ from hf, hb]
  have := frame_le
  omega

omit [Host] in
private theorem rootAt {d : MachineData} (h : TStateAt d.dmem (transcript m0) a s) {root : RootW}
    (hg : s.roots[m0.regs.X2.toNat]? = some root) (hi : m0.regs.X2.toNat < s.roots.size) :
    RootAt d.dmem (off (rootBase m0) 384) root := by
  rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at hg
  simpa only [off_off, Nat.add_comm (56 * m0.regs.X2.toNat), hg] using h.roots _ hi

private theorem keepInputs (h : QueryOpeningsPre a s Q m0) {d : MachineData}
    (hk : Kept m0.dmem d.dmem)
    (hs : SameOutside m0.dmem d.dmem (InRange (fb m0) frameBytes)) :
    TStateAt d.dmem (transcript m0) a s ∧ WordsAt d.dmem m0.regs.X3.toBitVec Q.toList := by
  have hstack := h.1
  obtain ⟨_, _, ht, hok, _, hn, _, hq, hnq, hqs, _⟩ := h
  have hs' : SameOutside m0.dmem d.dmem (InRange (stackBelow m0 queryOpeningsStack) queryOpeningsStack) :=
    NativeRustcVm.SameOutside.mono hs (fun _ hp ↦ inRange_frame_stack hstack.2.1 frame_le hp)
  have hsn : NoWrap (stackBelow m0 queryOpeningsStack) queryOpeningsStack :=
    frame_noWrap hstack.2.1
  refine ⟨ht.frame hk (fun q hp ↦ ⟨?_, ?_⟩) hs', ?_⟩
  · exact NativeRustcVm.Apart.not_inRange (NativeRustcVm.Apart.symm hok.1) hsn ht.footprint.1.2 hp
  · exact NativeRustcVm.Apart.not_inRange (NativeRustcVm.Apart.symm hok.2.1) hsn ht.footprint.2.1.2 hp
  · have hl : Q.toList.length = m0.regs.X4.toNat := by simpa using hn
    refine NativeRustcVmArm.Top.wordsAt_keep hq hs' (by rwa [hl]) fun q hp ↦ ?_
    have hp' : (stackBelow m0 queryOpeningsStack).toNat ≤ q.toNat ∧
        q.toNat < (stackBelow m0 queryOpeningsStack).toNat + queryOpeningsStack :=
      (NativeRustcVm.inRange_iff hsn).mp hp
    change _ ∨ _ at hqs
    rw [hl]
    omega

private theorem rejectBefore (hp : Placed code k) (h : QueryOpeningsPre a s Q m0) {st : MachineState}
    (hb : Before m0 st.data) (hpc : st.pc = Host.addrOf (k + b10Offset))
    (hn : (queryOpenings m0.regs.X2.toNat Q).run s = none) :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  let E := Env.ofMachine st.data [(result m0, 8)]
  have ho := pre_result h
  have hm8 : Mapped st.data.dmem (result m0) 8 := by
    rw [hb.dm]
    exact NativeRustcVmArm.Top.Mapped.within ho.1 ho.2.1 le_rfl (by unfold rowsBytes; omega)
  have hN : NoWrap (result m0) 8 := by have := ho.2.1; unfold NoWrap rowsBytes at *; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hm8, hN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E rejectS st.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
      ⟨by change st.data.regs.X0.toBitVec = result m0 + BitVec.ofInt 64 0
          have hx : st.data.regs.X0 = m0.regs.X0 := hb.regs .X0 (by native_decide)
          simp [result, hx], trivial⟩ trivial trivial trivial
  refine exec_at (b10_in_code.trans hp.1 (by simp [b10])) run_b10 hwf hpc hm fun st' hm' hc ↦ ?_
  have hx30 : st'.data.regs.X30 = m0.regs.X30 :=
    (UInt64.toBitVec_inj.mp (hm'.regs .X30 _ rfl)).trans (hb.regs .X30 (by native_decide))
  have hmout : WordAt st'.data.dmem (result m0) 0 := by
    have hw := wordAt_write hm' (r := 0) (o := 0) rfl (by native_decide) (v := .lit 0) (by native_decide)
    rw [off_zero] at hw
    exact hw
  have hs := sameOutside_region hwf hm' (r := 0) rfl (by native_decide)
  have hsv : Saved m0 st'.data := by
    refine ⟨fun r hr ↦ ?_, ?_, kept_trans hb.saved.2.2 (hm'.kept hwf)⟩
    · have hkeep : ∀ r, calleeSaved r = true → (after b10 rejectS).reg r = some (.reg r) := by
        intro x; cases x <;> native_decide
      have he := hkeep r hr
      rw [after_eq run_b10] at he
      exact (UInt64.toBitVec_inj.mp (hm'.regs r _ he)).trans (hb.saved.1 r hr)
    · exact (UInt64.toBitVec_inj.mp hm'.sp).trans hb.sp
  refine Eventually.done _ ⟨?_, ?_⟩
  · change st'.pc = retOf st'.data at hc
    simpa only [retOf, hx30] using hc
  · unfold QueryOpeningsPost
    rw [hn]
    refine ⟨hmout, ?_, ?_, hsv⟩
    · intro x t hx
      cases hx
    · intro p hp
      have hsize : 8 ≤ rowsBytes := by native_decide
      have hs' := hs p fun hq ↦ hp (.inl (hq.mono hN ho.2.1 le_rfl (Nat.add_le_add_left hsize _)))
      change st'.data.dmem.get? p = st.data.dmem.get? p at hs'
      rwa [hb.dm] at hs'

private theorem checkRows (hp : Placed code k) (h : QueryOpeningsPre a s Q m0) {root : RootW}
    (hi : m0.regs.X2.toNat < s.roots.size) (hg : s.roots[m0.regs.X2.toNat]? = some root)
    (hrow : root.row ≤ root.width) (hw : root.width ≤ maxLeafWords) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b3Offset)) (hf : Frame m0 frameBytes slots st.data)
    (hs : SameOutside m0.dmem st.data.dmem (InRange (fb m0) frameBytes)) (hr : RootRegs m0 st.data root)
    (cont : ∀ st', EntryAt a s Q m0 root st'.data →
      (st'.pc = Host.addrOf (k + b5Offset) ∧ Q.size ≠ 0 ∨
        st'.pc = Host.addrOf (k + b11Offset) ∧ Q.size = 0) →
      Eventually (step1 Host.exe) (Fin a s Q m0) st') :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) run_b3 (Env.wf_nil _) hpc
    (match_nil _) fun st1 hm1 hc ↦ ?_
  have hr1 : ∀ r : XReg, st1.data.regs.getXReg r = st.data.regs.getXReg r := by
    have hh : ∀ r : XReg, (after b3 regsS).reg r = some (.reg r) := by
      intro r; cases r <;> native_decide
    intro r
    have he := hh r
    rw [after_eq run_b3] at he
    exact UInt64.toBitVec_inj.mp (hm1.regs r _ he)
  have hd1 := hm1.dmem_eq (Env.wf_nil _) rfl
  have hsp1 : st1.data.regs.SP = st.data.regs.SP := UInt64.toBitVec_inj.mp hm1.sp
  have hu : st.data.regs.X21.toBitVec.toNat < 65 := by
    rw [UInt64.toNat_toBitVec, hr.x21]
    change root.width ≤ 64 at hw
    omega
  have hpc1 : st1.pc = Host.addrOf (k + b4Offset) := by
    simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Env.ofMachine_regs,
      BitVec.ult, Nat.add_assoc, b3_next] at hc
    change st1.pc = if !decide (st.data.regs.X21.toBitVec.toNat < 65) = true then
      Labels.label label_21 else Host.addrOf (k + b4Offset) at hc
    rw [decide_eq_true hu] at hc
    exact hc
  have hf1 : Frame m0 frameBytes slots st1.data := by
    refine ⟨?_, ?_, ?_, fun r h1 h2 ↦ (hr1 r).trans (hf.regs r h1 h2)⟩
    · rw [hsp1]; exact hf.sp
    · rw [hd1]; exact hf.slot
    · rw [hd1]; exact hf.kept
  have hs1 : SameOutside m0.dmem st1.data.dmem (InRange (fb m0) frameBytes) := by rwa [hd1]
  have ⟨hmr, hnr, hfr⟩ := rootRegion h hi
  let E := frameEnv m0 st1.data frameBytes [(rootBase m0, 440)]
  have hwf : E.WF := Env.wf_of ⟨⟨Mapped.keeps (frame_mapped h.1 frame_le) hf1.kept, frame_no_wrap h⟩,
    ⟨Mapped.keeps hmr hf1.kept, hnr⟩, trivial⟩ (List.pairwise_pair.mpr hfr)
  have hm : Match E readRootS st1.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, rfl, nofun, trivial⟩
      (by change st1.data.regs.SP.toBitVec = fb m0 + BitVec.ofInt 64 0; simpa using hf1.sp)
      ⟨by change st1.data.regs.X8.toBitVec = rootBase m0 + BitVec.ofInt 64 0
          have hx : st1.data.regs.X8 = st.data.regs.X8 := hr1 .X8
          simpa [hx] using hr.x8, trivial⟩ trivial trivial trivial
  refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) run_b4 hwf hpc1 hm fun st2 hm2 hc2 ↦ ?_
  have hF := hf1.of_block hwf hm2 (by native_decide) slots_le
  have hs2 := sameOutside_region hwf hm2 (r := 0) rfl (by native_decide)
  have hs' : SameOutside m0.dmem st2.data.dmem (InRange (fb m0) frameBytes) :=
    NativeRustcVm.SameOutside.mono (NativeRustcVm.SameOutside.trans hs1 hs2) (fun _ hq ↦ hq.elim id id)
  obtain ⟨ht, hq⟩ := keepInputs h hF.kept hs'
  obtain ⟨hheight, -, -, hdig, hh, -, -⟩ := rootAt (keepInputs h hf1.kept hs1).1 hg hi
  have hload (i : Nat) (hi : i < 4) : E.load 1 (384 + 8 * i) 8 = root.digest[i].toBitVec := by
    have hh := NativeRustcVm.WordsAt.getElem hdig (i := i) (by simpa using hi)
    change WordAt st1.data.dmem (off (off (rootBase m0) 384) (8 * i)) root.digest[i] at hh
    rw [show off (off (rootBase m0) 384) (8 * i) = off (rootBase m0) (384 + 8 * i) from off_off ..] at hh
    exact NativeRustcVmArm.Top.load_wordAt (env := E) (r := 1) hh
  have hheightW : E.load 1 416 8 = root.height.toUInt64.toBitVec := by
    rw [off_off] at hh
    exact NativeRustcVmArm.Top.load_wordAt (env := E) (r := 1) hh
  have hd (o : Nat) (i : _root_.Fin 4) (ho : o + 8 ≤ frameBytes)
      (hw : ∀ k < 8, findWrite 0 (o + k) (after b4 readRootS).mem = some (.load 1 (384 + 8 * i.val) 8, k)) :
      WordAt st2.data.dmem (off (fb m0) o) root.digest[i.val] := by
    rw [after_eq run_b4] at hw
    have hword := wordAt_write hm2 (r := 0) rfl ho hw
    change WordAt st2.data.dmem (off (fb m0) o) (UInt64.ofBitVec (E.load 1 (384 + 8 * i.val) 8)) at hword
    simpa only [hload i.val i.isLt, UInt64.ofBitVec_toBitVec] using hword
  have hdigest : WordsAt st2.data.dmem (off (fb m0) 8) [root.digest[3], root.digest[2], root.digest[1]] := by
    apply NativeRustcVm.wordsAt_iff.mpr
    intro i hi
    have hi' : i < 3 := hi
    have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    change WordAt st2.data.dmem (off (off (fb m0) 8) (8 * i)) _
    rw [show off (off (fb m0) 8) (8 * i) = off (fb m0) (8 + 8 * i) from off_off ..]
    rcases he with rfl | rfl | rfl
    · exact hd 8 3 (by native_decide) (by native_decide)
    · exact hd 16 2 (by native_decide) (by native_decide)
    · exact hd 24 1 (by native_decide) (by native_decide)
  let reg (r r' : XReg) (he : (after b4 readRootS).reg r = some (.reg r')) :
      st2.data.regs.getXReg r = st1.data.regs.getXReg r' := by
    rw [after_eq run_b4] at he
    exact UInt64.toBitVec_inj.mp (hm2.regs _ _ he)
  have hx4 : st1.data.regs.X4 = m0.regs.X4 := (hr1 .X4).trans hr.x4
  refine cont st2 ⟨⟨hF, NativeRustcVm.SameOutside.mono hs' (fun _ hx ↦ frame_work h hx)⟩, hg, hrow, hw, ht, hq,
    (reg .X3 .X3 (by native_decide)).trans ((hr1 .X3).trans hr.x3), (reg .X4 .X4 (by native_decide)).trans hx4,
    (reg .X19 .X5 (by native_decide)).trans ((hr1 .X5).trans hr.x5),
    congrArg UInt64.toNat ((reg .X21 .X21 (by native_decide)).trans (hr1 .X21)) |>.trans hr.x21,
    congrArg UInt64.toNat ((reg .X23 .X23 (by native_decide)).trans (hr1 .X23)) |>.trans hr.x23,
    congrArg UInt64.toNat ((reg .X24 .X24 (by native_decide)).trans (hr1 .X24)) |>.trans hr.x24,
    UInt64.toBitVec_inj.mp ((hm2.regs .X25 _ rfl).trans (hload 0 (by native_decide))),
    (congrArg BitVec.toNat ((hm2.regs .X27 _ rfl).trans hheightW)).trans (u64Nat hheight),
    (reg .X28 .X0 (by native_decide)).trans ((hr1 .X0).trans hr.x0),
    (reg .X29 .X1 (by native_decide)).trans ((hr1 .X1).trans hr.x1), hdigest⟩ ?_
  have hn : Q.size = m0.regs.X4.toNat := h.2.2.2.2.2.1
  have he : E.regs .X4 = (0 : BitVec 64) ↔ st1.data.regs.X4 = 0 := UInt64.toBitVec_inj
  have hc' : st2.pc = if st1.data.regs.X4 = 0 then Labels.label label_9
      else Host.addrOf (k + b4Offset + b4.length) := by
    simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, beq_iff_eq] at hc2
    change st2.pc = if E.regs .X4 = (0 : BitVec 64) then Labels.label label_9
      else Host.addrOf (k + b4Offset + b4.length) at hc2
    simpa only [he] using hc2
  by_cases hz : m0.regs.X4 = 0
  · refine .inr ⟨?_, by rw [hn, hz]; rfl⟩
    rw [hx4, ite_eq_left hz, hp.label label_9_at] at hc'
    exact hc'.trans (congrArg (fun j ↦ Host.addrOf (k + j)) (show label_9Offset = b11Offset from rfl))
  · refine .inl ⟨?_, ?_⟩
    · simpa only [hx4, ite_eq_right hz, Nat.add_assoc, b4_next] using hc'
    · intro he
      rw [hn] at he
      exact hz (UInt64.toNat_inj.mp he)

private theorem enterFrame (hp : Placed code k) (h : QueryOpeningsPre a s Q m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b2Offset)) (hb : Before m0 st.data)
    (hi : m0.regs.X2.toNat < s.roots.size)
    (reject : ∀ st', st'.pc = Host.addrOf (k + b25Offset) → BodyAt m0 st'.data →
      st'.data.regs.X0 = m0.regs.X0 → (queryOpenings m0.regs.X2.toNat Q).run s = none →
      Eventually (step1 Host.exe) (Fin a s Q m0) st')
    (cont : ∀ root st', EntryAt a s Q m0 root st'.data →
      (st'.pc = Host.addrOf (k + b5Offset) ∧ Q.size ≠ 0 ∨
        st'.pc = Host.addrOf (k + b11Offset) ∧ Q.size = 0) →
      Eventually (step1 Host.exe) (Fin a s Q m0) st') :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  let root := s.roots[m0.regs.X2.toNat]
  have hg : s.roots[m0.regs.X2.toNat]? = some root := Array.getElem?_eq_getElem hi
  have hwidth : root.width ≤ maxLeafWords := h.2.2.2.2.1 _ hg
  obtain ⟨hmr, hnr, hfr⟩ := rootRegion h hi
  let E := frameEnv m0 st.data frameBytes [(rootBase m0, 440)]
  have hmF : Mapped st.data.dmem (fb m0) frameBytes := by rw [hb.dm]; exact frame_mapped h.1 frame_le
  have hmR : Mapped st.data.dmem (rootBase m0) 440 := by rwa [hb.dm]
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, frame_no_wrap h⟩, ⟨hmR, hnr⟩, trivial⟩
    (List.pairwise_pair.mpr hfr)
  have ha : rootSym.eval E = rootBase m0 := by
    change (Sym.bin .add .W64 (.bin .mul .W64 (.reg .X2) (.lit 56)) (.reg .X1)).eval E = rootBase m0
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show E.regs .X1 = m0.regs.X1.toBitVec from congrArg UInt64.toBitVec (hb.regs .X1 (by native_decide)),
      show E.regs .X2 = m0.regs.X2.toBitVec from congrArg UInt64.toBitVec (hb.regs .X2 (by native_decide))]
    change m0.regs.X2.toBitVec * 56 + transcript m0 = transcript m0 + BitVec.ofNat 64 (56 * m0.regs.X2.toNat)
    rw [BitVec.ofNat_mul, ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    ac_rfl
  have hm : Match E enterS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, rfl, nofun, trivial⟩
      (by change st.data.regs.SP.toBitVec = fb m0 + BitVec.ofInt 64 208
          rw [hb.sp]; exact frameBase_add.symm) trivial trivial trivial
      ⟨by change rootSym.eval E = rootBase m0 + BitVec.ofInt 64 0; simpa using ha, trivial⟩
  have ht : TStateAt st.data.dmem (transcript m0) a s := by rw [hb.dm]; exact pre_tstate h
  obtain ⟨-, hwlt, hrlt, -, -, hww, hrw⟩ := rootAt ht hg hi
  have hww' : E.load 1 424 8 = root.width.toUInt64.toBitVec := by
    rw [off_off] at hww
    exact NativeRustcVmArm.Top.load_wordAt (env := E) (r := 1) hww
  have hrw' : E.load 1 432 8 = root.row.toUInt64.toBitVec := by
    rw [off_off] at hrw
    exact NativeRustcVmArm.Top.load_wordAt (env := E) (r := 1) hrw
  refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) run_b2 hwf hpc hm fun st1 hm1 hc ↦ ?_
  have hf := Frame.of_prologue_from hb.saved (fun p hp ↦ hb.regs p.2 (by
    have hn : ∀ p ∈ slots, p.2 ≠ .X8 := by native_decide
    exact hn p hp)) hwf hm1 (by native_decide) slots_le
  have hsm := sameOutside_region hwf hm1 (r := 0) rfl (by native_decide)
  have hs : SameOutside m0.dmem st1.data.dmem (InRange (fb m0) frameBytes) := by
    have hh : E.mem0 = m0.dmem := hb.dm
    rwa [hh] at hsm
  let reg (r : XReg) (he : (after b2 enterS).reg r = some (.reg r)) (hne : r ≠ .X8) :
      st1.data.regs.getXReg r = m0.regs.getXReg r := by
    rw [after_eq run_b2] at he
    exact (UInt64.toBitVec_inj.mp (hm1.regs _ _ he)).trans (hb.regs _ hne)
  have hc' : st1.pc = if root.width < root.row then Labels.label label_21
      else Host.addrOf (k + b2Offset + b2.length) := by
    simpa [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, hww', hrw', BitVec.ult, u64Nat hwlt,
      u64Nat hrlt] using hc
  by_cases hrow : root.row ≤ root.width
  · have hd : (root.width.toUInt64.toBitVec - root.row.toUInt64.toBitVec).toNat = root.width - root.row := by
      rw [BitVec.toNat_sub_of_le, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec, u64Nat hwlt, u64Nat hrlt]
      exact show root.row.toUInt64.toBitVec.toNat ≤ root.width.toUInt64.toBitVec.toNat by
        simpa [u64Nat hwlt, u64Nat hrlt] using hrow
    have hp' : st1.pc = Host.addrOf (k + b3Offset) := by
      simpa only [Nat.not_lt.mpr hrow, ite_false, Nat.add_assoc, b2_next] using hc'
    exact checkRows hp h hi hg hrow hwidth hp' hf hs
      ⟨reg .X0 (by native_decide) (by native_decide), reg .X1 (by native_decide) (by native_decide), reg .X3 (by native_decide) (by native_decide),
        reg .X4 (by native_decide) (by native_decide), reg .X5 (by native_decide) (by native_decide), (hm1.regs .X8 _ rfl).trans ha,
        (congrArg BitVec.toNat ((hm1.regs .X21 _ rfl).trans hww')).trans (u64Nat hwlt),
        (congrArg BitVec.toNat ((hm1.regs .X23 _ rfl).trans hrw')).trans (u64Nat hrlt),
        by have he := hm1.regs .X24 _ rfl
           simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at he
           change st1.data.regs.X24.toBitVec = E.load 1 424 8 - E.load 1 432 8 at he
           rw [← UInt64.toNat_toBitVec, he, hww', hrw', hd]⟩ (cont root)
  · have hp' : st1.pc = Host.addrOf (k + b25Offset) := by
      simpa only [Nat.lt_of_not_ge hrow, ite_true, hp.label label_21_at,
        show label_21Offset = b25Offset from rfl] using hc'
    exact reject st1 hp' ⟨hf, NativeRustcVm.SameOutside.mono hs fun _ hx ↦ frame_work h hx⟩
      (reg .X0 (by native_decide) (by native_decide)) (by simp only [NativeVm.Equiv.queryOpenings_run, hg, ite_eq_right hrow])

public section

/-- The two index checks precede frame allocation. A valid root reaches the sort entry (`b5`)
with queries or the empty-query path (`b11`). -/
theorem entry_spec (hp : Placed code k) (h : QueryOpeningsPre a s Q m0)
    (reject : ∀ st, st.pc = Host.addrOf (k + b25Offset) → BodyAt m0 st.data →
      st.data.regs.X0 = m0.regs.X0 → (queryOpenings m0.regs.X2.toNat Q).run s = none →
      Eventually (step1 Host.exe) (Fin a s Q m0) st)
    (cont : ∀ root st, EntryAt a s Q m0 root st.data →
      (st.pc = Host.addrOf (k + b5Offset) ∧ Q.size ≠ 0 ∨
        st.pc = Host.addrOf (k + b11Offset) ∧ Q.size = 0) →
      Eventually (step1 Host.exe) (Fin a s Q m0) st) :
    Eventually (step1 Host.exe) (Fin a s Q m0) ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  let E := Env.ofMachine m0 [(transcript m0, 728)]
  have ht := pre_tstate h
  have hn : s.roots.size ≤ 6 := ht.roots_le
  have hN := u64Nat (n := s.roots.size) (by omega)
  have hwf : E.WF := Env.wf_of ⟨⟨ht.footprint.1.1, ht.footprint.1.2⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match E checkRootS m0 :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
      ⟨by change (transcript m0) = transcript m0 + BitVec.ofInt 64 0; simp, trivial⟩ trivial trivial trivial
  have hl : E.load 0 720 8 = s.roots.size.toUInt64.toBitVec :=
    NativeRustcVmArm.Top.load_wordAt (env := E) (r := 0) ht.n_roots
  refine exec_at (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf rfl hm fun st1 hm1 hc ↦ ?_
  have hx : st1.data.regs.X8.toNat = s.roots.size :=
    (congrArg BitVec.toNat ((hm1.regs .X8 _ rfl).trans hl)).trans hN
  have hb : Before m0 st1.data := by
    refine ⟨hm1.dmem_eq hwf rfl, UInt64.toBitVec_inj.mp hm1.sp, fun r hr ↦ ?_⟩
    by_cases h1 : r = .X1
    · subst r
      have he := hm1.regs .X1 _ rfl
      change st1.data.regs.X1.toBitVec = transcript m0 + BitVec.ofInt 64 0 at he
      change st1.data.regs.X1 = m0.regs.X1
      exact UInt64.toBitVec_inj.mp (by simpa using he)
    · have hk : ∀ r : XReg, r ≠ .X8 → r ≠ .X1 → (after b0 checkRootS).reg r = some (.reg r) := by
        intro r; cases r <;> native_decide
      have he := hk r hr h1
      rw [after_eq run_b0] at he
      exact UInt64.toBitVec_inj.mp (hm1.regs r _ he)
  have he6 : s.roots.size.toUInt64.toBitVec = (6 : BitVec 64) ↔ s.roots.size = 6 := by
    rw [← BitVec.toNat_inj, UInt64.toNat_toBitVec, hN]; rfl
  have hpc1 : st1.pc = Host.addrOf (k + b1Offset) := by
    simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, hl, BitVec.ult, UInt64.toNat_toBitVec,
      hN, Nat.add_assoc, b0_next] at hc
    change st1.pc = if (!decide (s.roots.size < 6) &&
      !(s.roots.size.toUInt64.toBitVec == (6 : BitVec 64))) = true then Labels.label label_8
      else Host.addrOf (k + b1Offset) at hc
    by_cases e : s.roots.size = 6
    · have hEq := he6.mpr e
      simpa [hEq] using hc
    · have hlt : s.roots.size < 6 := by omega
      simpa [hlt] using hc
  refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) run_b1 (Env.wf_nil _) hpc1
    (match_nil _) fun st2 hm2 hc2 ↦ ?_
  have he : ∀ r : XReg, st2.data.regs.getXReg r = st1.data.regs.getXReg r := by
    have hh : ∀ r : XReg, (after b1 regsS).reg r = some (.reg r) := by
      intro r; cases r <;> native_decide
    intro r
    have hreg := hh r
    rw [after_eq run_b1] at hreg
    exact UInt64.toBitVec_inj.mp (hm2.regs r _ hreg)
  have hb2 : Before m0 st2.data :=
    ⟨(hm2.dmem_eq (Env.wf_nil _) rfl).trans hb.dm,
      (UInt64.toBitVec_inj.mp hm2.sp).trans hb.sp, fun r hr ↦ (he r).trans (hb.regs r hr)⟩
  have hc2' : st2.pc = if m0.regs.X2.toNat < s.roots.size then Host.addrOf (k + b2Offset)
      else Labels.label label_8 := by
    have hx2 : st1.data.regs.X2 = m0.regs.X2 := hb.regs .X2 (by native_decide)
    by_cases hi : m0.regs.X2.toNat < s.roots.size <;>
      simpa [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BitVec.ult, show st1.data.regs.getXReg .X2 = _ from hx2,
        show (st1.data.regs.getXReg .X8).toNat = _ from hx, hi, Nat.add_assoc, b1_next] using hc2
  by_cases hi : m0.regs.X2.toNat < s.roots.size
  · exact enterFrame hp h (by simpa only [hi, ite_true] using hc2') hb2 hi reject cont
  · have hpc2 : st2.pc = Host.addrOf (k + b10Offset) := by
      simpa only [hi, ite_false, hp.label label_8_at, show label_8Offset = b10Offset from rfl] using hc2'
    exact rejectBefore hp h hb2 hpc2
      (by rw [NativeVm.Equiv.queryOpenings_run, Array.getElem?_eq_none (Nat.le_of_not_gt hi)])

end
end NativeRustcVmArm.Sumcheck.QueryOpenings
