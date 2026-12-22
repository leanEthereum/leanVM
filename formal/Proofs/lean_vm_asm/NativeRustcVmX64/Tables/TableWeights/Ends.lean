module

public import NativeRustcVmX64.Tables.TableWeights.Defs
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names
public import Elf.X64.Got

namespace NativeRustcVmX64.Tables.TableWeights

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Arrays
open NativeRustcVmX64.Vm.TableWeights NativeRustcVmX64.Field
open NativeRustcVm (addr_add wordOf ewOf EWsAt)

public section

abbrev Post (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ TableWeightsPost m0 st.data

variable [Host] {k : Nat} {m0 : MachineData}

omit [Host] in
private theorem endp_lea (x y : BitVec 64) :
    x + (y + y * 2#64) * 8#64 = x + BitVec.ofNat 64 (24 * y.toNat) := by
  have hy : BitVec.ofNat 64 y.toNat = y := by simp
  conv_lhs => rw [← hy]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 2
  omega

omit [Host] in
private theorem read_height {m : MachineData} (hS : StackOk m0 tableWeightsStack)
    (hr : ReadIn m0 (reg m0 .rsi) 48 tableWeightsStack []) (hb : Bd m0 m)
    {j : Nat} (hj : j < 6) :
    (Env.ofMachine m [(fb m0, F + 8), (reg m0 .rsi, 48)]).load 1 (8 * j) 8 = hword m0 j := by
  rw [load8_eq]
  unfold hword
  apply congrArg UInt64.toBitVec
  apply NativeRustcVm.wordOf_congr
  intro i hi
  change m.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) =
    m0.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i)
  rw [Sym.addr_add]
  exact same_of_apart hb.same hS hr.1.2 hr.2.1 (apart_zero _ _) (by simp [NoWrap]) (8 * j + i) (by omega)

/-- The prologue initializes all six cubic weights; the empty slice skips the loop. -/
theorem entry_step (hp : Placed code k) (hpre : TableWeightsPre m0) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + b10Offset) ∧ It m0 0 st.data) ∨
      (st.pc = Host.addrOf (k + b12Offset) ∧ Fin m0 st.data))
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  obtain ⟨hS, _, _, hH, _, _, _⟩ := hpre
  have hsf := stackOk_mono hS hF
  have hwf := frame_wf (vars := fun _ ↦ 0) (ret := 0) hsf (fun _ h ↦ h)
  have hm := match_frame (vars := fun _ ↦ 0) (ret := 0) (m0 := m0) (F := F)
  refine exec_at (b0_in_code.trans hp.1 (by simp [b0])) b0_run hwf (by intro l h; cases h)
    rfl hm fun s hs hpc ↦ ?_
  obtain ⟨hslots, hlocal, hregs, hout, heq, hen, hw⟩ := b0_ok
  have hb : Bd m0 s.data := Body.of_entry hS hF hs (hregs (.rsp, .ptr 0 8) (by simp)) hslots
    (by rw [freeRegs_slots]; simp) hlocal
  have h1 : Weights m0 s.data 0 := by
    intro j hj
    rw [W_zero hj, wE_write hs rfl (Nat.le_trans (woff_bound hj) (by native_decide)) (hw j hj)]
    rfl
  have h88 : fw m0 s.data 88 = reg m0 .rdi := fw_write hs rfl (by native_decide) hout
  have h96 : fw m0 s.data 96 = reg m0 .rdx := fw_write hs rfl (by native_decide) heq
  have h168 : fw m0 s.data 168 = reg m0 .rcx := fw_write hs rfl (by native_decide) hen
  have hsi : reg s.data .rsi = reg m0 .rsi := hs.regs _ _ (hregs (.rsi, .reg .rsi) (by simp))
  have h8 : reg s.data .r8 = reg m0 .r8 := hs.regs _ _ (hregs (.r8, .reg .r8) (by simp))
  have h9 : reg s.data .r9 = reg m0 .r9 := hs.regs _ _ (hregs (.r9, .reg .r9) (by simp))
  change s.pc = (if (reg m0 .r9 &&& reg m0 .r9) == 0#64 then Labels.label label_5
    else Host.addrOf (k + b1Offset)) at hpc
  rw [BitVec.and_self] at hpc
  by_cases hn : reg m0 .r9 = 0#64
  · have hn0 : n m0 = 0 := by simp [n, hn]
    exact .done _ (Or.inr ⟨by simpa [hn, hp.label label_5_at, show label_5Offset = b12Offset from rfl] using hpc,
      hb, h88, hn0 ▸ h1⟩)
  have hn0 : 0 < n m0 := Nat.pos_of_ne_zero fun hz ↦ hn (BitVec.eq_of_toNat_eq hz)
  have hpc1 : s.pc = Host.addrOf (k + b1Offset) := by simpa [hn] using hpc
  let env := Env.ofMachine s.data [(fb m0, F + 8), (reg m0 .rsi, 48)]
  have hwf1 : env.WF := wf_two hsf hb.kept
    ⟨fun i hi ↦ hb.kept _ (hH.1.1 i hi), hH.1.2⟩ (offStack_apart_frame hS hF hH.2.1)
  have hm1 : Match env htS s.data := match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.rsp, trivial⟩
    trivial trivial ⟨by
      change reg s.data .rsi = reg m0 .rsi + 0#64
      rw [BitVec.add_zero]
      exact hsi, trivial⟩
  refine exec_at (b1_in_code.trans hp.1 (by simp [b1])) b1_run hwf1 (by intro l h; cases h)
    hpc1 hm1 fun s' hs' hpc' ↦ ?_
  obtain ⟨hr, hframe, hheight, hend, hpoint, hkeep⟩ := b1_ok
  have hb' := hb.of_frame hS hF hwf1 hm1 hs' b1_keeps hframe (by native_decide) slots_ok
  have keep : ∀ o ∈ [88, 96, 168], fw m0 s'.data o = fw m0 s.data o := by
    intro o ho
    have hbnd : o + 8 ≤ F + 8 := (show ∀ x ∈ [88, 96, 168], x + 8 ≤ F + 8 from by native_decide) o ho
    exact fw_keep hs' rfl rfl hbnd (hkeep _ (List.mem_append_left _ ho))
  have hH' : ∀ j < 6, fw m0 s'.data (hoff j) = hword m0 j := by
    intro j hj
    rw [fw_write hs' rfl (show hoff j + 8 ≤ 408 by unfold hoff; omega) (hheight j hj), eval_load]
    exact read_height hS hH hb hj
  have hend' : fw m0 s'.data 152 = endp m0 := by
    rw [fw_write hs' rfl (by native_decide) hend]
    change reg s.data .r8 + (reg s.data .r9 + reg s.data .r9 * 2#64) * 8#64 = _
    rw [h8, h9, endp_lea]
    rfl
  have hpoint' : fw m0 s'.data 160 = reg m0 .r8 := (fw_write hs' rfl (by native_decide) hpoint).trans h8
  have hfixed : Fixed m0 s'.data := by
    intro p hp'
    simp only [kf, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with h|h|h|h|h|h|h|h|h|h|h <;> rw [h]
    · exact (keep 88 (by simp)).trans h88
    · exact (keep 96 (by simp)).trans h96
    · exact (keep 168 (by simp)).trans h168
    · exact hend'
    · exact hH' 0 (by native_decide)
    · exact hH' 1 (by native_decide)
    · exact hH' 2 (by native_decide)
    · exact hH' 3 (by native_decide)
    · exact hH' 4 (by native_decide)
    · exact hH' 5 (by native_decide)
    · exact hpoint'
  have hW : Weights m0 s'.data 0 := by
    intro j hj
    obtain ⟨a, b, c⟩ := weights_mem hj (show j ≠ 6 by omega)
    rw [wE_keep hs' rfl rfl (Nat.le_trans (woff_bound hj) (by native_decide))
      (fun o ho ↦ hkeep _ (List.mem_append_right _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl <;> assumption)))]
    exact h1 j hj
  exact .done _ (Or.inl ⟨by
    simpa only [PcOk, hp.label label_2_at, show label_2Offset = b10Offset from rfl] using hpc', hb', hn0,
    hs'.regs _ _ (hr (.r10, .lit 0) (by simp)), hs'.regs _ _ (hr (.rcx, .lit 0) (by simp)),
    (hs'.regs _ _ (hr (.r8, .reg .r8) (by simp))).trans h8, hfixed, hW⟩)

omit [Host] in
private theorem copy_weights {d d' : DataMem} {a b : BitVec 64}
    (hm : Mapped d a 144) (hc : BytesAt d' b (bytesOf d a 144))
    (ws : Array EW) (hn : ws.size = 6)
    (hw : ∀ i < 6, ewOf d (a + BitVec.ofNat 64 (24 * i)) = ws.getD i 0) :
    EWsAt d' b ws.toList := by
  rw [NativeRustcVm.ewsAt_iff]
  intro i hi
  have hi6 : i < 6 := by simpa [hn] using hi
  rw [Array.getElem_toList, ← getD_of_lt (by omega : i < ws.size), ← hw i hi6]
  have hsrc : Mapped d (a + BitVec.ofNat 64 (24 * i)) 24 := fun j hj ↦ by
    rw [Sym.addr_add]
    exact hm _ (by omega)
  have hE := NativeRustcVm.ewAt_of_mapped hsrc
  intro j hj
  have hj' : j < 24 := by simpa only [NativeRustcVm.length_ewBytes] using hj
  have hij : 24 * i + j < 144 := by omega
  have h := hc (24 * i + j) (by simpa [NativeRustcX64.bytesOf] using hij)
  rw [Sym.addr_add, h]
  have hx := hE j hj
  rw [Sym.addr_add] at hx
  simpa only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, Option.getD_some] using
    congrArg (fun x : Option UInt8 ↦ some (x.getD 0)) hx

/-- The only write outside the private frame is memcpy of the six cubic weights. -/
theorem exit_step (hp : Placed code k) (hpre : TableWeightsPre m0)
    (hmemcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b12Offset)) (hI : Fin m0 s.data) :
    Eventually (step1 Host.exe) (Post m0) s := by
  obtain ⟨hS, ho, hap, _, _, _, hgot⟩ := hpre
  have hf := stackOk_mono hS hF
  have hfnw : NoWrap (fb m0) (F + 8) := frame_noWrap hf
  have g : "memcpy" ∈ [("memcpy" : Label)] := by simp
  obtain ⟨_, hgnw, hgap, _⟩ := hgot.1 "memcpy" g
  have hgo : OffStack m0 (gotAddr "memcpy") 8 tableWeightsStack := hgap
  let e := Env.ofMachine s.data [(fb m0, F + 8), (gotAddr "memcpy", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + b12Offset + b12.length)).toBitVec
  have hwf : e.WF := wf_two hf hI.body.kept
    ⟨fun i hi ↦ hI.body.kept _ (hgot.mapped g i hi), hgnw⟩ (offStack_apart_frame hS hF hgo)
  have hm : Match e copyS s.data := by
    unfold copyS
    refine Match.withKnownBytes ?_ ?_
    · exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hI.body.rsp, trivial⟩
        trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    intro i hi
    simp only [Nat.zero_add]
    change s.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) = _
    rw [same_of_apart hI.body.same hS hgnw hgo (apart_zero _ _) (by simp [NoWrap]) i hi]
    exact hgot.byte g hi
  refine exec_at (b12_in_code.trans hp.1 (by simp [b12])) b12_run hwf (fun _ _ ↦ rfl)
    hpc hm fun t ht hct ↦ ?_
  have hsp : rspOf t.data = fb m0 := (ht.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hd : reg t.data .rdi = reg m0 .rdi := (ht.regs .rdi _ rfl).trans
    ((load_fw rfl rfl 88).trans hI.out)
  have hs : reg t.data .rsi = fb m0 + 208#64 := ht.regs .rsi _ rfl
  have hn : (reg t.data .rdx).toNat = 144 := congrArg BitVec.toNat (ht.regs .rdx _ rfl)
  have hw : InFrame (after b12 copyS) 8 := by native_decide
  have ht0 : ∀ p, Written e _ p → InRange (fb m0) 8 p :=
    fun p h ↦ written_region0 rfl hwf (by native_decide) hw (p := p) h
  have hke : Kept m0.dmem t.data.dmem := fun p h ↦ ht.kept hwf _ (hI.body.kept _ h)
  have hframe : ∀ i < F + 8, (t.data.dmem.get? (fb m0 + BitVec.ofNat 64 i)).isSome :=
    fun i hi ↦ hke _ (hf.2.2 i hi)
  have hfnw' : (fb m0).toNat + 408 ≤ 2 ^ 64 := hfnw
  have h208 : (fb m0 + 208#64).toNat = (fb m0).toNat + 208 := toNat_add_ofNat _ _ (by omega)
  have hsrc : Mapped t.data.dmem (fb m0 + 208#64) 144 := fun i hi ↦ by
    change (t.data.dmem.get? (fb m0 + BitVec.ofNat 64 208 + BitVec.ofNat 64 i)).isSome
    rw [Sym.addr_add]
    exact hframe _ (show 208 + i < 408 by omega)
  refine call_then hct hmemcpy ?_ fun u hcu hru ⟨_, hcopy, hsame, hsv⟩ ↦ ?_
  · unfold MemcpyPre
    rw [hd, hs, hn]
    have hApart := offStack_apart_frame hS hF hap
    change (fb m0).toNat + 408 ≤ (reg m0 .rdi).toNat ∨
      (reg m0 .rdi).toNat + 144 ≤ (fb m0).toNat at hApart
    refine ⟨callStackOk hS (by simpa using hF) (by native_decide) hsp hke,
      fun i hi ↦ hke _ (ho.1 i hi), hsrc, ho.2, ?_, ?_, ?_⟩
    · change (fb m0 + 208#64).toNat + 144 ≤ 2 ^ 64
      omega
    · unfold Apart
      omega
    · unfold Apart
      rw [hsp]
      omega
  rw [hd, hs, hn] at hcopy
  rw [hd, hn] at hsame
  have hnor : ∀ j < F + 8, ¬InRange (reg m0 .rdi) 144 (fb m0 + BitVec.ofNat 64 j) :=
    offStack_frame hS hF ho.2 hap
  have hB : Body m0 F tableWeightsStack slots (reg m0 .rdi) 144 u.data := by
    refine ⟨by rw [hru, hsp]; rfl, ?_, ?_, ?_, fun p h ↦ hsv.2 p (hke p h)⟩
    · intro p hp' i hi
      simp only [List.length_map, List.length_range] at hi
      have hb := slots_ok p hp'
      rw [Sym.addr_add, hsame _ (hnor _ (by omega)), ht.get?_mem0 hwf (fun h ↦ ?_), ← Sym.addr_add]
      · exact hI.body.frame p hp' i hi
      · have hb' : p.1 + 8 ≤ 400 := hb.2
        exact not_inRange_above (k := 8) (by omega) (by omega) (ht0 _ h)
    · intro r hr hn'
      have hm := free_mem hr hn'
      rw [freeRegs_slots] at hm
      exact False.elim (List.not_mem_nil hm)
    · intro p hh
      rw [hsame _ (fun h ↦ hh (Or.inl h)), ht.get?_mem0 hwf (fun h ↦ hh (Or.inr ?_))]
      · exact hI.body.same p (by simpa [InRange] using fun h ↦ hh (Or.inr h))
      · exact inRange_stack (F := F) (n := 0) (k := 8) hS.1 (by simpa using hF)
          (by native_decide) (by simpa using ht0 _ h)
  have hW : ∀ i < 6, ewOf t.data.dmem (fb m0 + 208#64 + BitVec.ofNat 64 (24 * i)) =
      (W m0 (n m0)).getD i 0 := by
    intro i hi
    rw [Sym.addr_add, ← show woff i = 208 + 24 * i from rfl, ← wE_eq]
    have hk : KeepW (after b12 copyS) allWeights := by native_decide
    obtain ⟨a, b, d⟩ := weights_mem hi (show i ≠ 6 by omega)
    rw [wE_keep ht rfl rfl (Nat.le_trans (woff_bound hi) (by native_decide)) (fun o ho ↦
      hk _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl <;> assumption))]
    exact hI.weights i hi
  have hOut : EWsAt u.data.dmem (reg m0 .rdi) (W m0 (n m0)).toList :=
    copy_weights hsrc hcopy _ (W_size _) hW
  have hpcu : u.pc = Host.addrOf (k + b13Offset) := hcu
  refine exec_at (b13_in_code.trans hp.1 (by simp [b13])) b13_run
    (hB.wf (vars := fun _ ↦ 0) (ret := 0) hS hF) (by intro l h; cases h)
    hpcu hB.mid_match fun v hv hcv ↦ .done _ ?_
  obtain ⟨hr, hm'⟩ := b13_ok
  obtain ⟨hret, hRsp, hdmem, hSaved⟩ := hB.done hS hF hv hcv hr hm' (ret_not_in hS ho.2 hap)
  refine ⟨hret, hRsp, ?_, fun p h ↦ by rw [hdmem]; exact hB.same p h, hSaved⟩
  change EWsAt v.data.dmem (reg m0 .rdi) (tableWeights (H m0) (E m0) (P m0)).toList
  rw [hdmem, tableWeights_W]
  exact hOut


end
end NativeRustcVmX64.Tables.TableWeights
