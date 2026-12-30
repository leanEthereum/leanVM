module

public import NativeRustcVmArm.Sumcheck.QueryOpenings.Frame
import NativeRustcVm.Transcript.Update
import NativeVm.Equiv.Opening

/-! The frame setup and root checks of AArch64 `TState::query_openings`. -/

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
  width : root.width ≤ maxLeafWords
  ts : TStateAt d.dmem (transcript m0) a s
  qs : WordsAt d.dmem m0.regs.X3.toBitVec Q.toList
  x3 : d.regs.X3 = m0.regs.X3
  x4 : d.regs.X4 = m0.regs.X4
  x19 : d.regs.X19 = m0.regs.X0
  x20 : d.regs.X20 = m0.regs.X5
  x21 : d.regs.X21 = m0.regs.X1
  x23 : d.regs.X23.toNat = root.width
  x26 : d.regs.X26 = root.digest[0]
  x27 : d.regs.X27 = root.digest[1]
  x28 : d.regs.X28 = root.digest[2]
  x29 : d.regs.X29.toNat = root.height
  digest : WordAt d.dmem (off (fb m0) 32) root.digest[3]

end

private theorem u64Nat {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]

private abbrev rootBase (m0 : MachineData) : BitVec 64 :=
  off (transcript m0) (48 * m0.regs.X2.toNat)

/-- The registers the index checks keep for the root's load. -/
private structure Args (m0 d : MachineData) : Prop where
  x1 : d.regs.X1 = m0.regs.X1
  x2 : d.regs.X2 = m0.regs.X2
  x3 : d.regs.X3 = m0.regs.X3
  x4 : d.regs.X4 = m0.regs.X4
  x5 : d.regs.X5 = m0.regs.X5
  x19 : d.regs.X19 = m0.regs.X0

private structure RootRegs (m0 d : MachineData) (root : RootW) : Prop extends Args m0 d where
  x8 : d.regs.X8.toBitVec = rootBase m0
  x21 : d.regs.X21 = m0.regs.X1
  x23 : d.regs.X23.toNat = root.width

variable [Host] {a : Region} {s : TState} {Q : Array UInt64} {m0 : MachineData} {k : Nat}

private theorem rootRegion (h : QueryOpeningsPre a s Q m0) (hi : m0.regs.X2.toNat < s.roots.size) :
    Mapped m0.dmem (rootBase m0) 432 ∧ NoWrap (rootBase m0) 432 ∧
      Apart (fb m0) frameBytes (rootBase m0) 432 := by
  have ht := (pre_tstate h).footprint.1
  have hcnt : s.roots.size ≤ 7 := (pre_tstate h).roots_le
  have hsub : 48 * m0.regs.X2.toNat + 432 ≤ 728 := by omega
  have hn : (transcript m0).toNat + 728 ≤ 2 ^ 64 := ht.2
  have hb : (rootBase m0).toNat = (transcript m0).toNat + 48 * m0.regs.X2.toNat :=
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
  simpa only [off_off, Nat.add_comm (48 * m0.regs.X2.toNat), hg] using h.roots _ hi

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

/-- The root's digest and height, and the branch on the query count. -/
private theorem readRoot (hp : Placed code k) (h : QueryOpeningsPre a s Q m0) {root : RootW}
    (hi : m0.regs.X2.toNat < s.roots.size) (hg : s.roots[m0.regs.X2.toNat]? = some root)
    (hw : root.width ≤ maxLeafWords) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b3Offset)) (hf : Frame m0 frameBytes slots st.data)
    (hs : SameOutside m0.dmem st.data.dmem (InRange (fb m0) frameBytes)) (hr : RootRegs m0 st.data root)
    (cont : ∀ st', EntryAt a s Q m0 root st'.data →
      (st'.pc = Host.addrOf (k + b4Offset) ∧ Q.size ≠ 0 ∨
        st'.pc = Host.addrOf (k + b9Offset) ∧ Q.size = 0) →
      Eventually (step1 Host.exe) (Fin a s Q m0) st') :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  have ⟨hmr, hnr, hfr⟩ := rootRegion h hi
  let E := frameEnv m0 st.data frameBytes [(rootBase m0, 432)]
  have hwf : E.WF := Env.wf_of ⟨⟨Mapped.keeps (frame_mapped h.1 frame_le) hf.kept, frame_no_wrap h⟩,
    ⟨Mapped.keeps hmr hf.kept, hnr⟩, trivial⟩ (List.pairwise_pair.mpr hfr)
  have hm : Match E readRootS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, rfl, nofun, trivial⟩
      (by change st.data.regs.SP.toBitVec = fb m0 + BitVec.ofInt 64 0; simpa using hf.sp)
      ⟨by change st.data.regs.X8.toBitVec = rootBase m0 + BitVec.ofInt 64 0; simpa using hr.x8, trivial⟩
      trivial trivial trivial
  refine exec_at (b3_in_code.trans hp.1 (by simp [b3])) run_b3 hwf hpc hm fun st2 hm2 hc2 ↦ ?_
  have hF := hf.of_block hwf hm2 (by decide +kernel) slots_le
  have hs2 := sameOutside_region hwf hm2 (r := 0) rfl (by decide +kernel)
  have hs' : SameOutside m0.dmem st2.data.dmem (InRange (fb m0) frameBytes) :=
    NativeRustcVm.SameOutside.mono (NativeRustcVm.SameOutside.trans hs hs2) (fun _ hq ↦ hq.elim id id)
  obtain ⟨ht, hq⟩ := keepInputs h hF.kept hs'
  obtain ⟨hheight, -, hdig, hh, -⟩ := rootAt (keepInputs h hf.kept hs).1 hg hi
  have hload (i : Nat) (hi : i < 4) : E.load 1 (384 + 8 * i) 8 = root.digest[i].toBitVec := by
    have hh := NativeRustcVm.WordsAt.getElem hdig (i := i) (by simpa using hi)
    change WordAt st.data.dmem (off (off (rootBase m0) 384) (8 * i)) root.digest[i] at hh
    rw [show off (off (rootBase m0) 384) (8 * i) = off (rootBase m0) (384 + 8 * i) from off_off ..] at hh
    exact NativeRustcVmArm.Top.load_wordAt (env := E) (r := 1) hh
  have hheightW : E.load 1 416 8 = root.height.toUInt64.toBitVec := by
    rw [off_off] at hh
    exact NativeRustcVmArm.Top.load_wordAt (env := E) (r := 1) hh
  have hd3 : WordAt st2.data.dmem (off (fb m0) 32) root.digest[3] := by
    have hw : ∀ k < 8, findWrite 0 (32 + k) (after b3 readRootS).mem = some (.load 1 408 8, k) := by
      decide +kernel
    rw [after_eq run_b3] at hw
    have hword := wordAt_write hm2 (r := 0) (o := 32) rfl (by decide) hw
    change WordAt st2.data.dmem (off (fb m0) 32) (UInt64.ofBitVec (E.load 1 408 8)) at hword
    simpa only [hload 3 (by decide), UInt64.ofBitVec_toBitVec] using hword
  let reg (r r' : XReg) (he : (after b3 readRootS).reg r = some (.reg r')) :
      st2.data.regs.getXReg r = st.data.regs.getXReg r' := by
    rw [after_eq run_b3] at he
    exact UInt64.toBitVec_inj.mp (hm2.regs _ _ he)
  let word (r : XReg) (i : Nat) (hi : i < 4) (he : (after b3 readRootS).reg r = some (.load 1 (384 + 8 * i) 8)) :
      st2.data.regs.getXReg r = root.digest[i] := by
    rw [after_eq run_b3] at he
    exact UInt64.toBitVec_inj.mp ((hm2.regs _ _ he).trans (hload i hi))
  have hx4 : st.data.regs.X4 = m0.regs.X4 := hr.x4
  refine cont st2 ⟨⟨hF, NativeRustcVm.SameOutside.mono hs' (fun _ hx ↦ frame_work h hx)⟩, hg, hw, ht, hq,
    (reg .X3 .X3 (by decide +kernel)).trans hr.x3, (reg .X4 .X4 (by decide +kernel)).trans hx4,
    (reg .X19 .X19 (by decide +kernel)).trans hr.x19, (reg .X20 .X5 (by decide +kernel)).trans hr.x5,
    (reg .X21 .X21 (by decide +kernel)).trans hr.x21,
    (congrArg UInt64.toNat (reg .X23 .X23 (by decide +kernel))).trans hr.x23,
    word .X26 0 (by decide) (by decide +kernel), word .X27 1 (by decide) (by decide +kernel),
    word .X28 2 (by decide) (by decide +kernel),
    (congrArg BitVec.toNat ((hm2.regs .X29 _ rfl).trans hheightW)).trans (u64Nat hheight), hd3⟩ ?_
  have hn : Q.size = m0.regs.X4.toNat := h.2.2.2.2.2.1
  have he : E.regs .X4 = (0 : BitVec 64) ↔ st.data.regs.X4 = 0 := UInt64.toBitVec_inj
  have hc' : st2.pc = if st.data.regs.X4 = 0 then Labels.label label_7
      else Host.addrOf (k + b3Offset + b3.length) := by
    simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, beq_iff_eq] at hc2
    change st2.pc = if E.regs .X4 = (0 : BitVec 64) then Labels.label label_7
      else Host.addrOf (k + b3Offset + b3.length) at hc2
    simpa only [he] using hc2
  by_cases hz : m0.regs.X4 = 0
  · refine .inr ⟨?_, by rw [hn, hz]; rfl⟩
    rw [hx4, ite_eq_left hz, hp.label label_7_at] at hc'
    exact hc'.trans (congrArg (fun j ↦ Host.addrOf (k + j)) (show label_7Offset = b9Offset from rfl))
  · refine .inl ⟨?_, ?_⟩
    · simpa only [hx4, ite_eq_right hz, Nat.add_assoc, b3_next] using hc'
    · intro he
      rw [hn] at he
      exact hz (UInt64.toNat_inj.mp he)

/-- The root's leaf width, checked against the leaf buffer. -/
private theorem readWidth (hp : Placed code k) (h : QueryOpeningsPre a s Q m0)
    (hi : m0.regs.X2.toNat < s.roots.size) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b2Offset)) (hf : Frame m0 frameBytes slots st.data)
    (hs : SameOutside m0.dmem st.data.dmem (InRange (fb m0) frameBytes)) (hr : Args m0 st.data)
    (cont : ∀ root st', EntryAt a s Q m0 root st'.data →
      (st'.pc = Host.addrOf (k + b4Offset) ∧ Q.size ≠ 0 ∨
        st'.pc = Host.addrOf (k + b9Offset) ∧ Q.size = 0) →
      Eventually (step1 Host.exe) (Fin a s Q m0) st') :
    Eventually (step1 Host.exe) (Fin a s Q m0) st := by
  let root := s.roots[m0.regs.X2.toNat]
  have hg : s.roots[m0.regs.X2.toNat]? = some root := Array.getElem?_eq_getElem hi
  have hwidth : root.width ≤ maxLeafWords := h.2.2.2.2.1 _ hg
  obtain ⟨hmr, hnr, -⟩ := rootRegion h hi
  let E := Env.ofMachine st.data [(rootBase m0, 432)]
  have hwf : E.WF := Env.wf_of ⟨⟨Mapped.keeps hmr hf.kept, hnr⟩, trivial⟩ (List.pairwise_singleton _ _)
  have ha : rootSym.eval E = rootBase m0 := by
    change (Sym.bin .add .W64 (.bin .mul .W64 (.reg .X2) (.lit 48)) (.reg .X1)).eval E = rootBase m0
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show E.regs .X1 = m0.regs.X1.toBitVec from congrArg UInt64.toBitVec hr.x1,
      show E.regs .X2 = m0.regs.X2.toBitVec from congrArg UInt64.toBitVec hr.x2]
    change m0.regs.X2.toBitVec * 48 + transcript m0 = transcript m0 + BitVec.ofNat 64 (48 * m0.regs.X2.toNat)
    rw [BitVec.ofNat_mul, ← UInt64.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    ac_rfl
  have hm : Match E rootS st.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl trivial trivial trivial
      ⟨by change rootSym.eval E = rootBase m0 + BitVec.ofInt 64 0; simpa using ha, trivial⟩
  have ht : TStateAt st.data.dmem (transcript m0) a s := (keepInputs h hf.kept hs).1
  obtain ⟨-, hwlt, -, -, hww⟩ := rootAt ht hg hi
  have hww' : E.load 0 424 8 = root.width.toUInt64.toBitVec := by
    rw [off_off] at hww
    exact NativeRustcVmArm.Top.load_wordAt (env := E) (r := 0) hww
  refine exec_at (b2_in_code.trans hp.1 (by simp [b2])) run_b2 hwf hpc hm fun st1 hm1 hc ↦ ?_
  have hd := hm1.dmem_eq hwf rfl
  have hsp : st1.data.regs.SP = st.data.regs.SP := UInt64.toBitVec_inj.mp hm1.sp
  let reg (r r' : XReg) (he : (after b2 rootS).reg r = some (.reg r')) :
      st1.data.regs.getXReg r = st.data.regs.getXReg r' := by
    rw [after_eq run_b2] at he
    exact UInt64.toBitVec_inj.mp (hm1.regs _ _ he)
  have hf1 : Frame m0 frameBytes slots st1.data := by
    refine ⟨hsp ▸ hf.sp, hd ▸ hf.slot, hd ▸ hf.kept, fun r h1 h2 ↦ ?_⟩
    have hk : ∀ r : XReg, calleeSaved r = true → slots.any (·.2 == r) = false →
        (after b2 rootS).reg r = some (.reg r) := by
      intro r; cases r <;> decide +kernel
    exact (reg r r (hk r h1 h2)).trans (hf.regs r h1 h2)
  have hu : root.width < 65 := by
    change root.width ≤ 64 at hwidth
    omega
  have hpc1 : st1.pc = Host.addrOf (k + b3Offset) := by
    simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, hww', BitVec.ult, Nat.add_assoc, b2_next,
      UInt64.toNat_toBitVec, u64Nat hwlt] at hc
    rw [show (65#64).toNat = 65 from rfl, decide_eq_true hu] at hc
    exact hc
  refine readRoot hp h hi hg hwidth hpc1 hf1 (hd ▸ hs)
    ⟨⟨(reg .X1 .X1 (by decide +kernel)).trans hr.x1, (reg .X2 .X2 (by decide +kernel)).trans hr.x2,
      (reg .X3 .X3 (by decide +kernel)).trans hr.x3, (reg .X4 .X4 (by decide +kernel)).trans hr.x4,
      (reg .X5 .X5 (by decide +kernel)).trans hr.x5, (reg .X19 .X19 (by decide +kernel)).trans hr.x19⟩,
      (hm1.regs .X8 _ rfl).trans ha, (reg .X21 .X1 (by decide +kernel)).trans hr.x1,
      (congrArg BitVec.toNat ((hm1.regs .X23 _ rfl).trans hww')).trans (u64Nat hwlt)⟩ (cont root)

public section

/-- The prologue and the index checks. A valid root reaches the sort (`b4`) with queries or the
empty-query path (`b9`). -/
theorem entry_spec (hp : Placed code k) (h : QueryOpeningsPre a s Q m0)
    (reject : ∀ st, st.pc = Host.addrOf (k + b23Offset) → BodyAt m0 st.data →
      st.data.regs.X19 = m0.regs.X0 → (queryOpenings m0.regs.X2.toNat Q).run s = none →
      Eventually (step1 Host.exe) (Fin a s Q m0) st)
    (cont : ∀ root st, EntryAt a s Q m0 root st.data →
      (st.pc = Host.addrOf (k + b4Offset) ∧ Q.size ≠ 0 ∨
        st.pc = Host.addrOf (k + b9Offset) ∧ Q.size = 0) →
      Eventually (step1 Host.exe) (Fin a s Q m0) st) :
    Eventually (step1 Host.exe) (Fin a s Q m0) ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  let E := frameEnv m0 m0 frameBytes [(transcript m0, 728)]
  have ht := pre_tstate h
  have hn : s.roots.size ≤ 7 := ht.roots_le
  have hN := u64Nat (n := s.roots.size) (by omega)
  have hapT : Apart (fb m0) frameBytes (transcript m0) tstateBytes :=
    (apart_frame (pre_state_ok h).1 h.1.2.1 frame_le).symm
  have hwf : E.WF := Env.wf_of ⟨⟨frame_mapped h.1 frame_le, frame_no_wrap h⟩,
    ⟨ht.footprint.1.1, ht.footprint.1.2⟩, trivial⟩ (List.pairwise_pair.mpr hapT)
  have hm : Match E enterS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, rfl, nofun, trivial⟩
      (by change m0.regs.SP.toBitVec = fb m0 + BitVec.ofInt 64 208; exact frameBase_add.symm)
      ⟨by change (transcript m0) = transcript m0 + BitVec.ofInt 64 0; simp, trivial⟩ trivial trivial trivial
  have hl : E.load 1 720 8 = s.roots.size.toUInt64.toBitVec :=
    NativeRustcVmArm.Top.load_wordAt (env := E) (r := 1) ht.n_roots
  refine exec_at (b0_in_code.trans hp.1 (by simp [b0])) run_b0 hwf rfl hm fun st1 hm1 hc ↦ ?_
  have hx : st1.data.regs.X8.toNat = s.roots.size :=
    (congrArg BitVec.toNat ((hm1.regs .X8 _ rfl).trans hl)).trans hN
  have hf1 : Frame m0 frameBytes slots st1.data :=
    Frame.of_prologue hwf hm1 (by decide +kernel) slots_le
  have hs1 : SameOutside m0.dmem st1.data.dmem (InRange (fb m0) frameBytes) :=
    sameOutside_region hwf hm1 (r := 0) rfl (by decide +kernel)
  let reg1 (r r' : XReg) (he : (after b0 enterS).reg r = some (.reg r')) :
      st1.data.regs.getXReg r = m0.regs.getXReg r' := by
    rw [after_eq run_b0] at he
    exact UInt64.toBitVec_inj.mp (hm1.regs _ _ he)
  have ha1 : Args m0 st1.data := by
    refine ⟨?_, reg1 .X2 .X2 (by decide +kernel), reg1 .X3 .X3 (by decide +kernel),
      reg1 .X4 .X4 (by decide +kernel), reg1 .X5 .X5 (by decide +kernel), reg1 .X19 .X0 (by decide +kernel)⟩
    have he := hm1.regs .X1 _ rfl
    change st1.data.regs.X1.toBitVec = transcript m0 + BitVec.ofInt 64 0 at he
    exact UInt64.toBitVec_inj.mp (by simpa using he)
  have he7 : s.roots.size.toUInt64.toBitVec = (7 : BitVec 64) ↔ s.roots.size = 7 := by
    rw [← BitVec.toNat_inj, UInt64.toNat_toBitVec, hN]; rfl
  have hpc1 : st1.pc = Host.addrOf (k + b1Offset) := by
    simp only [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, hl, BitVec.ult, UInt64.toNat_toBitVec,
      hN, Nat.add_assoc, b0_next] at hc
    change st1.pc = if (!decide (s.roots.size < 7) &&
      !(s.roots.size.toUInt64.toBitVec == (7 : BitVec 64))) = true then Labels.label label_19
      else Host.addrOf (k + b1Offset) at hc
    by_cases e : s.roots.size = 7
    · have hEq := he7.mpr e
      simpa [hEq] using hc
    · have hlt : s.roots.size < 7 := by omega
      simpa [hlt] using hc
  have hwf1 : (Env.ofMachine st1.data []).WF := Env.wf_nil _
  refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) run_b1 hwf1 hpc1
    (match_nil _) fun st2 hm2 hc2 ↦ ?_
  let reg2 (r : XReg) : st2.data.regs.getXReg r = st1.data.regs.getXReg r := by
    have hh : ∀ r : XReg, (after b1 regsS).reg r = some (.reg r) := by
      intro r; cases r <;> decide +kernel
    have hreg := hh r
    rw [after_eq run_b1] at hreg
    exact UInt64.toBitVec_inj.mp (hm2.regs r _ hreg)
  have hd2 := hm2.dmem_eq hwf1 rfl
  have hsp2 : st2.data.regs.SP = st1.data.regs.SP := UInt64.toBitVec_inj.mp hm2.sp
  have hf2 : Frame m0 frameBytes slots st2.data :=
    ⟨hsp2 ▸ hf1.sp, hd2 ▸ hf1.slot, hd2 ▸ hf1.kept, fun r h1 h2 ↦ (reg2 r).trans (hf1.regs r h1 h2)⟩
  have hs2 : SameOutside m0.dmem st2.data.dmem (InRange (fb m0) frameBytes) := hd2 ▸ hs1
  have ha2 : Args m0 st2.data :=
    ⟨(reg2 .X1).trans ha1.x1, (reg2 .X2).trans ha1.x2, (reg2 .X3).trans ha1.x3, (reg2 .X4).trans ha1.x4,
      (reg2 .X5).trans ha1.x5, (reg2 .X19).trans ha1.x19⟩
  have hc2' : st2.pc = if m0.regs.X2.toNat < s.roots.size then Host.addrOf (k + b2Offset)
      else Labels.label label_19 := by
    by_cases hi : m0.regs.X2.toNat < s.roots.size <;>
      simpa [PcOk, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BitVec.ult,
        show st1.data.regs.getXReg .X2 = _ from ha1.x2,
        show (st1.data.regs.getXReg .X8).toNat = _ from hx, hi, Nat.add_assoc, b1_next] using hc2
  by_cases hi : m0.regs.X2.toNat < s.roots.size
  · exact readWidth hp h hi (by simpa only [hi, ite_true] using hc2') hf2 hs2 ha2 cont
  · refine reject st2 ?_ ⟨hf2, NativeRustcVm.SameOutside.mono hs2 fun _ hx ↦ frame_work h hx⟩ ha2.x19
      (by rw [NativeVm.Equiv.queryOpenings_run, Array.getElem?_eq_none (Nat.le_of_not_gt hi)])
    simpa only [hi, ite_false, hp.label label_19_at, show label_19Offset = b23Offset from rfl] using hc2'

end
end NativeRustcVmArm.Sumcheck.QueryOpenings
