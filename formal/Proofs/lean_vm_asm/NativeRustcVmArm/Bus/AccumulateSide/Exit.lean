module

public import NativeRustcVmArm.Bus.AccumulateSide.Calls
public import NativeRustcVmArm.Tables.Common
public import NativeRustcVm.Tables.Same

/-! Return through the common epilogue, including the rejection tag. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.AccumulateSide
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (EWAt WordAt)
open NativeRustcVm.Transcript (OptEWAt off)

public section

abbrev rsO (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(base m0 F, F), (m0.regs.X0.toBitVec, 32)]

variable [Host] {m0 : MachineData} {L : LayoutW} {rows : Array Nat}
  {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW} {k : Nat}

private theorem returnWord {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    (hwf : env.WF) {r o : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hle : o + 8 ≤ sz) {v : Sym} (hv : loadSym S.mem r o 8 = v) :
    WordAt m'.dmem (b + BitVec.ofNat 64 o) (UInt64.ofBitVec (v.eval env)) := by
  have hmp : NativeRustcVm.Mapped m'.dmem (b + BitVec.ofNat 64 o) 8 := fun i hi ↦ by
    rw [NativeRustcVm.addr_add_add]
    exact hm.kept hwf _ (hwf.mapped r b sz hb _ (by omega))
  have := NativeRustcVm.wordAt_of_mapped hmp
  rwa [show NativeRustcVm.wordOf m'.dmem (b + BitVec.ofNat 64 o) = UInt64.ofBitVec (v.eval env) from
    UInt64.toBitVec_inj.mp (by rw [Tables.match_wordOf hm hwf hb hle, hv])] at this

private theorem forms_kept (h : Pre L rows bl Fm SL m0) {d d' : DataMem}
    (hs : SameOutside d d' (InRange m0.regs.X0.toBitVec 32)) {G : Array (Array FormW)}
    (hG : FormsAt d m0.regs.X1.toBitVec G) : FormsAt d' m0.regs.X1.toBitVec G := by
  have hout := (h.outputOk (m0.regs.X0.toBitVec, 32) (by simp [written])).1
  have hf := (h.outputOk (m0.regs.X1.toBitVec, formsBytes) (by simp [written])).1
  have hap : Apart m0.regs.X0.toBitVec 32 m0.regs.X1.toBitVec formsBytes :=
    (List.pairwise_cons.mp h.outputApart).1 (m0.regs.X1.toBitVec, formsBytes) (by simp)
  have he : Same d d' m0.regs.X1.toBitVec formsBytes :=
    Same.of_sameOutside hs fun _ hj ↦
      not_inRange_of_apart (NativeRustcVm.Apart.symm hap) hf.1.2 hout.1.2 hj
  refine ⟨hG.size, hG.row_size, fun t ht s hsi ↦ ?_⟩
  have hr := hG.row_size t ht
  have hsz := hG.size
  exact NativeRustcVm.Tables.FormBufAt.of_same (hG.forms t ht s hsi)
    (he.sub (by
      rw [formsBytes, nTables_eq_six, show formBufBytes = 7912 by native_decide]
      have ht' : t < 6 := by simpa only [hsz, nTables_eq_six] using ht
      omega))

/-- The scoped outcome of the epilogue, before identifying the model's total. -/
def Returned (m0 : MachineData) (G : Array (Array FormW)) (v : Option EW) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ OptEWAt st.data.dmem m0.regs.X0.toBitVec v ∧
    FormsAt st.data.dmem m0.regs.X1.toBitVec G ∧
    SameOutside m0.dmem st.data.dmem (fun q ↦ outsO m0 q ∨ InRange (stackBelow m0 N) N q) ∧
    Saved m0 st.data

/-- `b38` writes the tag alone; it retains a success payload and restores the caller's frame. -/
theorem finish_spec (hp : Placed code k) (h : Pre L rows bl Fm SL m0) {m : MachineData}
    (hfr : Fr m0 F N slots keep (outsO m0) m)
    (hout : (m.regs.getXReg .X12).toBitVec = m0.regs.X0.toBitVec)
    {G : Array (Array FormW)} (hG : FormsAt m.dmem m0.regs.X1.toBitVec G)
    (v : Option EW) (htag : m.regs.getXReg .X8 = if v.isSome then 1 else 0)
    (hpayload : ∀ x, v = some x → EWAt m.dmem (off m0.regs.X0.toBitVec 8) x) :
    Eventually (step1 Host.exe) (Returned m0 G v) ⟨m, Host.addrOf (k + b38Offset)⟩ := by
  have hok := (h.outputOk (m0.regs.X0.toBitVec, 32) (by simp [written])).1
  have hwf : (Env.ofMachine m (rsO m0)).WF :=
    Bus.wf_frame2 h.stack (by native_decide) hfr.kept hok.1 hok.2
  have hm : Match (Env.ofMachine m (rsO m0)) sE m := by
    refine match_ofMachine (sregions := [(368, true), (32, false)])
      ⟨rfl, fun _ ↦ Bus.base_aligned h.stack (by native_decide) rfl, rfl, nofun, trivial⟩
      ?_ ?_ trivial trivial trivial
    · rw [hfr.sp]; simp [Sym.eval, rsO]
    · exact ⟨by simpa [Sym.eval, rsO] using hout, trivial⟩
  refine exec_then (b38_in_code.trans hp.1 (by simp [b38])) run_b38 hwf hm
    fun st hm' hpc ↦ Eventually.done _ ?_
  obtain ⟨hret, hsaved⟩ := Fr.exit hfr hm' hwf (by native_decide)
  have hs : SameOutside m.dmem st.data.dmem (InRange m0.regs.X0.toBitVec 32) :=
    NativeRustcVm.SameOutside.mono (hm'.sameOutside hwf) fun _ hq ↦
      Written.inRange (r := 1) (sz := 32) rfl hok.1.2 (by native_decide) hq
  have ht := returnWord hm' hwf (r := 1) (o := 0) rfl (by native_decide) (v := .reg .X8) rfl
  rw [NativeRustcVm.addr_add_zero] at ht
  change WordAt st.data.dmem _ (m.regs.getXReg .X8) at ht
  rw [htag] at ht
  refine ⟨Eq.trans hpc hret, ?_, forms_kept h hs hG, ?_, hsaved⟩
  · cases v with
    | none => exact ht
    | some x =>
      have hx := hpayload x rfl
      rw [NativeRustcVm.ewAt_iff] at hx
      refine ⟨ht, NativeRustcVm.ewAt_iff.mpr ⟨?_, ?_, ?_⟩⟩
      · exact Bus.wordAt_keep hm' (r := 1) (o := 8) rfl (by native_decide) (by native_decide) hx.1
      · have he : off m0.regs.X0.toBitVec 8 + 8#64 = m0.regs.X0.toBitVec + 16#64 := by
          rw [off, BitVec.add_assoc]; rfl
        rw [he] at hx ⊢
        exact Bus.wordAt_keep hm' (r := 1) (o := 16) rfl (by native_decide) (by native_decide) hx.2.1
      · have he : off m0.regs.X0.toBitVec 8 + 16#64 = m0.regs.X0.toBitVec + 24#64 := by
          rw [off, BitVec.add_assoc]; rfl
        rw [he] at hx ⊢
        exact Bus.wordAt_keep hm' (r := 1) (o := 24) rfl (by native_decide) (by native_decide) hx.2.2
  · intro q hq
    exact (hs q (fun ho ↦ hq (.inl (.inl ho)))).trans
      (hfr.same q (fun he ↦ hq (he.elim .inr .inl)))

/-- The rejection block writes only the zero tag, via the same epilogue. -/
theorem reject_spec (hp : Placed code k) (h : Pre L rows bl Fm SL m0) {m : MachineData}
    (hfr : Fr m0 F N slots keep (outsO m0) m)
    (hout : (Env.ofMachine m (rs0 m0)).load 0 40 8 = m0.regs.X0.toBitVec)
    {G : Array (Array FormW)} (hG : FormsAt m.dmem m0.regs.X1.toBitVec G) :
    Eventually (step1 Host.exe) (Returned m0 G none) ⟨m, Host.addrOf (k + b37Offset)⟩ := by
  have hwf := Bus.wf_frame h.stack (show F ≤ N by native_decide) hfr.kept
  have hm : Match (Env.ofMachine m (rs0 m0)) sF m :=
    Bus.match_frame h.stack (by native_decide) rfl hfr.sp
  refine exec_then (b37_in_code.trans hp.1 (by simp [b37])) run_b37 hwf hm
    fun st hm' hpc ↦ ?_
  have hfr' := Fr.blockA (A := 0) hfr h.stack.2.1 (by native_decide) hm' hwf rfl (by native_decide)
  have hc : st.pc = Host.addrOf (k + b38Offset) := by
    change st.pc = Host.addrOf (k + b37Offset + b37.length) at hpc
    simpa only [Nat.add_assoc, b37_next] using hpc
  have hmem : st.data.dmem = m.dmem := by
    ext q
    have he := hm'.sameOutside hwf q (by simp [Written])
    change st.data.dmem.get? q = m.dmem.get? q at he
    change (st.data.dmem.get? q = some _) ↔ (m.dmem.get? q = some _)
    rw [he]
  have hout' := (hm'.regs .X12 (.load 0 40 8) rfl).trans hout
  have ht : st.data.regs.getXReg .X8 = 0 := UInt64.toBitVec_inj.mp (hm'.regs .X8 (.lit 0) rfl)
  exact Gkr.at_pc hc (finish_spec hp h hfr' hout' (hmem.symm ▸ hG) none ht (by simp))

private theorem frame_out (h : Pre L rows bl Fm SL m0) {m m' : MachineData}
    (hf : Fr m0 F N slots keep (outsO m0) m)
    (hm : Match (Env.ofMachine m (rsO m0)) (after b36c s36c) m')
    (hwf : (Env.ofMachine m (rsO m0)).WF) :
    Fr m0 F N slots keep (outsO m0) m' ∧
      SameOutside m.dmem m'.dmem (InRange m0.regs.X0.toBitVec 32) := by
  have ho : Readable m0 m0.regs.X0.toBitVec 32 :=
    (h.outputOk (m0.regs.X0.toBitVec, 32) (by simp [written])).1.1
  have hwr : ∀ w ∈ (after b36c s36c).mem, w.r = 1 ∧ w.off + w.n ≤ 32 := by
    rw [after_eq run_b36c]
    native_decide
  have hout : SameOutside m.dmem m'.dmem (InRange m0.regs.X0.toBitVec 32) :=
    NativeRustcVm.SameOutside.mono (hm.sameOutside hwf) fun _ hx ↦
      Written.inRange (r := 1) rfl ho.2 hwr hx
  refine ⟨hf.step (W := InRange m0.regs.X0.toBitVec 32) ?_ (fun _ hx ↦ nomatch hx)
    (hm.kept hwf) hout (fun _ hx ↦ .inr (.inl hx)) ?_, hout⟩
  · apply UInt64.toBitVec_inj.mp
    rw [hf.sp, hm.sp, after_eq run_b36c]
    simp [Sym.eval, rsO]
  · intro p hp i hi
    have hn := slots_le p hp
    have hF : F ≤ N := by native_decide
    have hA := apart_frame h.stack.2.1 hF
      (h.outputOk (m0.regs.X0.toBitVec, 32) (by simp [written])).1.2
    rw [NativeRustcVm.addr_add_add]
    exact not_inRange_of_apart (NativeRustcVm.Apart.symm hA)
      (Bus.frame_mapped h.stack hF).2 ho.2 (by omega)

/-- The final three XORs write a single cubic payload. -/
theorem write_payload (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    {i : Nat} (hi : b36c.IsInfixAt Host.prog i) {m : MachineData}
    (hf : Fr m0 F N slots keep (outsO m0) m)
    (ho : (Env.ofMachine m (rsO m0)).load 0 40 8 = m0.regs.X0.toBitVec)
    {G : Array (Array FormW)} (hG : FormsAt m.dmem m0.regs.X1.toBitVec G) (v : EW)
    (h0 : m.regs.getXReg .X9 ^^^ m.regs.getXReg .X11 = v.c0)
    (h1 : (m.regs.getXReg .X10 ^^^ m.regs.getXReg .X23) ^^^ m.regs.getXReg .X13 = v.c1)
    (h2 : (m.regs.getXReg .X12 ^^^ m.regs.getXReg .X22) ^^^ m.regs.getXReg .X8 = v.c2) :
    Eventually (step1 Host.exe) (Returned m0 G (some v)) ⟨m, Host.addrOf i⟩ := by
  have hok := (h.outputOk (m0.regs.X0.toBitVec, 32) (by simp [written])).1
  have hwf : (Env.ofMachine m (rsO m0)).WF :=
    Bus.wf_frame2 h.stack (by native_decide) hf.kept hok.1 hok.2
  have hm : Match (Env.ofMachine m (rsO m0)) s36c m := by
    refine match_ofMachine (sregions := [(368, true), (32, false)])
      ⟨rfl, fun _ ↦ Bus.base_aligned h.stack (by native_decide) rfl, rfl, nofun, trivial⟩
      ?_ trivial trivial trivial ⟨?_, trivial⟩
    · rw [hf.sp]; simp [Sym.eval, rsO]
    · change (Env.ofMachine m (rsO m0)).load 0 40 8 = _
      simpa [rsO] using ho
  refine exec_then hi run_b36c hwf hm fun st hm' hc ↦ ?_
  obtain ⟨hf', hm'out⟩ := frame_out h hf ((after_eq run_b36c).symm ▸ hm') hwf
  have hpc : st.pc = Host.addrOf (k + b38Offset) :=
    hc.trans (hp.label (j := b38Offset) label_21_at)
  have hout := (hm'.regs .X12 (.load 0 40 8) rfl).trans ho
  have htag : st.data.regs.getXReg .X8 = 1 := UInt64.toBitVec_inj.mp (hm'.regs .X8 (.lit 1) rfl)
  refine Gkr.at_pc hpc (finish_spec hp h hf' hout (forms_kept h hm'out hG) (some v) htag ?_)
  intro v' hv
  cases hv
  rw [NativeRustcVm.ewAt_iff]
  have he0 := returnWord hm' hwf (r := 1) (o := 8) rfl (by native_decide)
    (v := .bin .eor .W64 (.reg .X9) (.reg .X11)) rfl
  have he1 := returnWord hm' hwf (r := 1) (o := 16) rfl (by native_decide)
    (v := .bin .eor .W64 (.bin .eor .W64 (.reg .X10) (.reg .X23)) (.reg .X13)) rfl
  have he2 := returnWord hm' hwf (r := 1) (o := 24) rfl (by native_decide)
    (v := .bin .eor .W64 (.bin .eor .W64 (.reg .X12) (.reg .X22)) (.reg .X8)) rfl
  rw [ofBitVec_eor] at he0
  rw [ofBitVec_eor, ofBitVec_eor] at he1 he2
  change WordAt st.data.dmem _ (m.regs.getXReg .X9 ^^^ m.regs.getXReg .X11) at he0
  change WordAt st.data.dmem _ ((m.regs.getXReg .X10 ^^^ m.regs.getXReg .X23) ^^^
    m.regs.getXReg .X13) at he1
  change WordAt st.data.dmem _ ((m.regs.getXReg .X12 ^^^ m.regs.getXReg .X22) ^^^
    m.regs.getXReg .X8) at he2
  rw [h0] at he0
  rw [h1] at he1
  rw [h2] at he2
  exact ⟨he0,
    by rw [off, BitVec.add_assoc, show (8#64 + 8#64) = 16#64 from rfl]; exact he1,
    by rw [off, BitVec.add_assoc, show (8#64 + 16#64) = 24#64 from rfl]; exact he2⟩

/-- Values left by the table loop: known sum, selector sum, padding sum, and output address. -/
@[expose] def totalSlots : List (Sym × Nat) :=
  [(.load 0 16 8, 24), (.load 0 32 8, 25), (.load 0 24 8, 26),
    (.load 0 168 8, 27), (.reg .X29, 28), (.load 0 160 8, 29),
    (.reg .X11, 30), (.reg .X23, 31), (.reg .X22, 32), (.load 0 40 8, 0)]

@[expose] def totalValues (m0 : MachineData) (known ones pad : EW) : Nat → UInt64
  | 24 => known.c0 | 25 => known.c1 | 26 => known.c2
  | 27 => ones.c0 | 28 => ones.c1 | 29 => ones.c2
  | 30 => pad.c0 | 31 => pad.c1 | 32 => pad.c2
  | i => sv m0 i

omit [Host] in
private theorem evalSlot [Labels] {m : MachineData} {rs : List (BitVec 64 × Nat)}
    {V : Nat → UInt64} {D : List (Sym × Nat)} (h : Holds rs V D m)
    {s : Sym} {i : Nat} (hi : (s, i) ∈ D) :
    UInt64.ofBitVec (s.eval (Env.ofMachine m rs)) = V i := h _ hi

omit [Host] in
private theorem xor_total (tree known ones pad : UInt64) :
    ((ones ^^^ known) ^^^ pad) ^^^ tree = ((tree ^^^ known) ^^^ ones) ^^^ pad := by
  rw [UInt64.xor_comm _ tree, UInt64.xor_assoc tree, UInt64.xor_assoc tree,
    UInt64.xor_comm ones known]

/-- The success path reads the retained tree EW and returns the three-limb total. -/
theorem exit_spec (hp : Placed code k) (h : Pre L rows bl Fm SL m0) {m : MachineData}
    (hf : Fr m0 F N slots keep (outs m0) m) {G : Array (Array FormW)}
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec G) (known ones pad : EW)
    (hd : Holds (rsA m0) (totalValues m0 known ones pad) totalSlots m) :
    Eventually (step1 Host.exe) (Returned m0 G (some (treeA m0 + known + ones + pad)))
      ⟨m, Host.addrOf (k + b36Offset)⟩ := by
  have hin := b36_in_code.trans hp.1 (by simp [b36])
  rw [b36_split] at hin
  obtain ⟨hab, hcc⟩ := hin.append
  obtain ⟨haa, hbb⟩ := hab.append
  have hwf := wfA h hf.kept
  refine exec_then haa run_b36a hwf (matchA h hf.sp) fun st hm hpc ↦ ?_
  have hf1 := Fr.blockA hf h.stack.2.1 (by native_decide) hm hwf rfl (by native_decide)
  let t := (stackArg m0 56).toBitVec
  let rs := [(t, 24)]
  let vars : Nat → BitVec 64 := fun _ ↦ st.data.regs.SP.toBitVec
  let env := Env.ofMachine st.data rs vars
  have ht := (h.inputOk (t, 24) (by simp [inputs, t])).1
  have hwf1 : env.WF :=
    Env.wf_of ⟨⟨fun i hi ↦ hf1.kept _ (ht.1.1 i hi), ht.1.2⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hx8 : (st.data.regs.getXReg .X8).toBitVec = t :=
    (hm.regs .X8 (.load 0 424 8) rfl).trans
      (Holds.load (holds_args h hf) (i := 15) (by simp [DArgs]))
  have hm1 : Match env s36b st.data :=
    match_ofMachine (sregions := [(24, false)]) (regions := rs) (vars := vars)
      ⟨rfl, nofun, trivial⟩ rfl ⟨by simpa [Sym.eval, rs, env] using hx8, trivial⟩
      trivial trivial trivial
  have hc : st.pc = Host.addrOf (k + b36Offset + b36a.length) := hpc
  refine exec_at hbb run_b36b hwf1 hc hm1 fun st' hm' hc' ↦ ?_
  have hmem1 : SameOutside m.dmem st.data.dmem (fun _ ↦ False) := by
    intro q _
    exact hm.sameOutside hwf q (by simp [Written])
  have hmem2 : SameOutside st.data.dmem st'.data.dmem (fun _ ↦ False) := by
    intro q _
    exact hm'.sameOutside hwf1 q (by simp [Written])
  have hsp2 : st'.data.regs.SP = st.data.regs.SP := UInt64.toBitVec_inj.mp hm'.sp
  have hf2 := hf1.step hsp2 (fun _ h ↦ nomatch h) (hm'.kept hwf1) hmem2
    (fun _ h ↦ nomatch h) (fun _ _ _ _ h ↦ nomatch h)
  have hf2' : Fr m0 F N slots keep (outsO m0) st'.data :=
    ⟨hf2.sp, hf2.keep, hf2.slots, NativeRustcVm.SameOutside.mono hf2.same
      (fun _ h ↦ h.elim .inl (fun h ↦ .inr (.inr h))), hf2.kept⟩
  have hs : SameOutside m.dmem st'.data.dmem (InRange m0.regs.X0.toBitVec 32) :=
    (NativeRustcVm.SameOutside.trans hmem1 hmem2).mono fun _ he ↦ he.elim False.elim False.elim
  have hG2 := forms_kept h hs hG
  have hout : (Env.ofMachine st'.data (rsO m0)).load 0 40 8 = m0.regs.X0.toBitVec := by
    have he := Holds.load hd (o := 40) (i := 0) (by native_decide)
    rw [load_eq_wordOf] at he ⊢
    change (NativeRustcVm.wordOf st'.data.dmem (frameWord m0 40)).toBitVec = _
    change (NativeRustcVm.wordOf m.dmem (frameWord m0 40)).toBitVec = _ at he
    rw [NativeRustcVm.wordOf_congr (d := m.dmem) (d' := st'.data.dmem) (a := frameWord m0 40) fun j _ ↦
      (hmem2 (frameWord m0 40 + BitVec.ofNat 64 j) id).trans (hmem1 _ id)]
    exact he
  have htree : NativeRustcVm.ewOf st.data.dmem t = treeA m0 :=
    inputEW_eq h hf1 (a := t) (by simp [inputs, t])
  have loadtree (j : Nat) :
      UInt64.ofBitVec ((Sym.load 0 j 8).eval env) =
        NativeRustcVm.wordOf st.data.dmem (t + BitVec.ofNat 64 j) := by
    change UInt64.ofBitVec (env.load 0 j 8) = _
    rw [load_eq_wordOf]
    rfl
  have ht0 : st'.data.regs.getXReg .X11 = (treeA m0).c0 := by
    have e := congrArg UInt64.ofBitVec (hm'.regs .X11 (.load 0 0 8) rfl)
    rw [UInt64.ofBitVec_toBitVec, loadtree, NativeRustcVm.addr_add_zero] at e
    exact e.trans (congrArg EW.c0 htree)
  have ht1 : st'.data.regs.getXReg .X13 = (treeA m0).c1 := by
    have e := congrArg UInt64.ofBitVec (hm'.regs .X13 (.load 0 8 8) rfl)
    rw [UInt64.ofBitVec_toBitVec, loadtree] at e
    refine e.trans ?_
    have he := congrArg EW.c1 htree
    change NativeRustcVm.wordOf st.data.dmem (t + 8#64) = (treeA m0).c1 at he
    exact he
  have ht2 : st'.data.regs.getXReg .X8 = (treeA m0).c2 := by
    have e := congrArg UInt64.ofBitVec (hm'.regs .X8 (.load 0 16 8) rfl)
    rw [UInt64.ofBitVec_toBitVec, loadtree] at e
    refine e.trans ?_
    have he := congrArg EW.c2 htree
    change NativeRustcVm.wordOf st.data.dmem (t + 16#64) = (treeA m0).c2 at he
    exact he
  have h9 := congrArg UInt64.ofBitVec (hm.regs .X9
    (.bin .eor .W64 (.load 0 168 8) (.bin .eor .W64 (.load 0 16 8) (.reg .X11))) rfl)
  rw [UInt64.ofBitVec_toBitVec, ofBitVec_eor, ofBitVec_eor] at h9
  have h10 := congrArg UInt64.ofBitVec
    (hm.regs .X10 (.bin .eor .W64 (.reg .X29) (.load 0 32 8)) rfl)
  rw [UInt64.ofBitVec_toBitVec, ofBitVec_eor] at h10
  have he9 : st'.data.regs.getXReg .X9 = st.data.regs.getXReg .X9 :=
    UInt64.toBitVec_inj.mp (hm'.regs .X9 (.reg .X9) rfl)
  have he10 : st'.data.regs.getXReg .X10 = st.data.regs.getXReg .X10 :=
    UInt64.toBitVec_inj.mp (hm'.regs .X10 (.reg .X10) rfl)
  have he23 : st'.data.regs.getXReg .X23 = pad.c1 :=
    (UInt64.toBitVec_inj.mp (hm'.regs .X23 (.reg .X23) rfl)).trans
      ((UInt64.toBitVec_inj.mp (hm.regs .X23 (.reg .X23) rfl)).trans
        (Holds.reg hd (r := .X23) (i := 31) (by native_decide)))
  have he22 : st'.data.regs.getXReg .X22 = pad.c2 :=
    (UInt64.toBitVec_inj.mp (hm'.regs .X22 (.reg .X22) rfl)).trans
      ((UInt64.toBitVec_inj.mp (hm.regs .X22 (.reg .X22) rfl)).trans
        (Holds.reg hd (r := .X22) (i := 32) (by native_decide)))
  have he12 := congrArg UInt64.ofBitVec
    (hm'.regs .X12 (.bin .eor .W64 (.reg .X14) (.reg .X12)) rfl)
  rw [UInt64.ofBitVec_toBitVec, ofBitVec_eor] at he12
  have h14 : st.data.regs.getXReg .X14 = ones.c2 :=
    (UInt64.toBitVec_inj.mp (hm.regs .X14 (.load 0 160 8) rfl)).trans
      (evalSlot hd (s := .load 0 160 8) (i := 29) (by native_decide))
  have h12 : st.data.regs.getXReg .X12 = known.c2 :=
    (UInt64.toBitVec_inj.mp (hm.regs .X12 (.load 0 24 8) rfl)).trans
      (evalSlot hd (s := .load 0 24 8) (i := 26) (by native_decide))
  refine Gkr.at_pc (show st'.pc = _ from hc') (write_payload hp h hcc hf2' hout hG2 _ ?_ ?_ ?_)
  · rw [he9, ht0, h9, evalSlot hd (s := .load 0 168 8) (i := 27) (by native_decide),
      evalSlot hd (s := .load 0 16 8) (i := 24) (by native_decide),
      evalSlot hd (s := .reg .X11) (i := 30) (by native_decide)]
    change (ones.c0 ^^^ (known.c0 ^^^ pad.c0)) ^^^ (treeA m0).c0 = _
    rw [← UInt64.xor_assoc]
    exact xor_total _ _ _ _
  · rw [he10, ht1, he23, h10, evalSlot hd (s := .reg .X29) (i := 28) (by native_decide),
      evalSlot hd (s := .load 0 32 8) (i := 25) (by native_decide)]
    exact xor_total _ _ _ _
  · rw [ht2, he22, he12]
    change ((st.data.regs.getXReg .X14 ^^^ st.data.regs.getXReg .X12) ^^^ pad.c2) ^^^
      (treeA m0).c2 = _
    rw [h14, h12]
    exact xor_total _ _ _ _

/-- Identify the machine's final three partial sums with the model's total. -/
theorem returned_post (h : Pre L rows bl Fm SL m0) {st : MachineState}
    (hr : Returned m0 (sta SL m0 (BA L rows bl) Fm bl.length).1
      (some (treeA m0 + kn SL m0 (cK SL m0) + onesT SL (ptA m0) bl.length +
        (sta SL m0 (BA L rows bl) Fm bl.length).2)) st) :
    st.pc = retOf m0 ∧ AccumulateSidePost L rows bl Fm SL m0 st.data := by
  have hB : (BA L rows bl).size = bl.length := by simp [BA]
  have hfps : (fpsA m0).size = nA m0 := by simp [fpsA, accArgs, slice]
  have e := accumulateSide_eq Fm m0.regs.X3.toNat (BA L rows bl) SL (fpsA m0) (wA m0) (betaA m0)
    (ptA m0) (treeA m0) (h.sl_size.trans hB.symm)
  rw [hfps, hB] at e
  obtain ⟨hpc, ho, hforms, hs, hsav⟩ := hr
  refine ⟨hpc, ?_⟩
  unfold AccumulateSidePost
  change OptEWAt st.data.dmem m0.regs.X0.toBitVec (some (accumulateSide Fm m0.regs.X3.toNat
    (BA L rows bl) SL (fpsA m0) (wA m0) (betaA m0) (ptA m0) (treeA m0)).2) ∧
    FormsAt st.data.dmem m0.regs.X1.toBitVec (accumulateSide Fm m0.regs.X3.toNat
      (BA L rows bl) SL (fpsA m0) (wA m0) (betaA m0) (ptA m0) (treeA m0)).1 ∧ _ ∧ _
  rw [e]
  exact ⟨ho, hforms, fun q hq ↦ hs q (fun he ↦ hq (by
    rcases he with (he | he | he) | he
    · exact .inl he
    · exact .inr (.inl he)
    · exact .inr (.inr (.inl he))
    · exact .inr (.inr (.inr he)))), hsav⟩

end
end NativeRustcVmArm.Bus.AccumulateSide
