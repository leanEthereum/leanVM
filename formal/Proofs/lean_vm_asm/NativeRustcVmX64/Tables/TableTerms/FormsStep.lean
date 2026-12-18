module

public import NativeRustcVmX64.Tables.TableTerms.FormsRun
public import Bridge.NativeRustcVmX64.Code.Vm.Dot.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names

/-! # The form dot followed by the table's weighted summand -/

namespace NativeRustcVmX64.Tables.TableTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck
open NativeRustcVmX64.Vm.TableTerms
open NativeRustcVm (EWAt EWsAt ewOf ewsOf Apart)

@[expose] public section

def summand (m0 : MachineData) (i : Nat) (fs : Array FormW) (xs : Array EW) : EW :=
  wt m0 i * (dotC m0 i xs + dotF m0 fs xs)

/-- The frame's words the rest of the iteration reads. -/
abbrev keepW [Labels] (m0 : MachineData) (i : Nat) (f : EW) : List (Nat × UInt64) :=
  loopW m0 i f ++ (saveCounts i ++ saveTab i)

/-- With the forms' pointer the form dot saved at `48`. -/
abbrev tailW [Labels] (m0 : MachineData) (i : Nat) (f : EW) : List (Nat × UInt64) :=
  keepW m0 i f ++ [(48, .ofBitVec (fR m0 i + 15832#64))]

structure Weighted [Labels] (a : NativeRustcVm.Region) (m0 : MachineData) (i : Nat) (acc : Acc)
    (xs : Array EW) (s' : TState) (w : EW) (d : MachineData) : Prop where
  bd : Bd m0 384 N slots (outs m0) 8 d
  fw : FW m0 d (tailW m0 i acc.2.1)
  it : It a m0 i acc.2.2 xs s' d
  value : frameEW m0 d 16 w
  r12 : reg d .r12 = hA m0 + BitVec.ofNat 64 (8 * i)
  r14 : reg d .r14 = evi m0 i
  rbx : reg d .rbx = wA m0 + BitVec.ofNat 64 (24 * i)

end

public section

variable [Host] {k : Nat} {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState}
  {heights : Array Nat} {forms : Array (Array FormW)}

omit [Host] in
private theorem form_evals {fs : Array FormW} (hf : fs.size = 3) (xs : Array EW) :
    #[ (fs.getD 0 #[]).evaluate xs, (fs.getD 1 #[]).evaluate xs, (fs.getD 2 #[]).evaluate xs ] =
      fs.map (·.evaluate xs) := by
  apply Array.ext
  · simp [hf]
  · intro j h1 h2
    simp only [Array.size_map, hf] at h2
    interval_cases j <;> simp [hf]

private theorem weight_value (h : TableTermsPre a s heights forms m0) {i : Nat} (hi : i < 6)
    {d : MachineData} {o : Nat} (hb : Bd m0 384 N slots (outs m0) o d) :
    ewOf d.dmem (wA m0 + BitVec.ofNat 64 (24 * i)) = wt m0 i := by
  have hs := same_readIn h hb (w_rin h hi)
  unfold wt wts
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_eq_getElem (by simp [nTables, NativeVm.Math.Tables.tablesW_size]; omega),
    Option.getD_some, NativeRustcVm.getElem_ewsOf]
  exact NativeRustcVm.ewOf_congr fun j hj ↦ hs j hj

/-- The form evaluations are weighted by the form powers; the sum of both dots is multiplied
by this table's weight. -/
theorem weight_step (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hdot : Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {i : Nat} (hi : i < 6) {acc : Acc} {xs : Array EW} {s' : TState} {d : MachineData}
    (H : FormsDone a m0 i acc xs s' (dotC m0 i xs)
      ((forms.getD i #[]).getD 0 #[] |>.evaluate xs)
      ((forms.getD i #[]).getD 1 #[] |>.evaluate xs)
      ((forms.getD i #[]).getD 2 #[] |>.evaluate xs) d)
    (cont : ∀ d', Weighted a m0 i acc xs s' (summand m0 i (forms.getD i #[]) xs) d' →
      Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨d', Host.addrOf (k + b11Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨d, Host.addrOf (k + b9Offset)⟩ := by
  let ra9 := (Host.addrOf (k + b9Offset + b9.length)).toBitVec
  let e9 := E m0 d [] ra9
  have wf9 : e9.WF := wf_nil h H.bd.fr.kept
  have hm9 : Match e9 formDotS d := match_body H.bd ⟨rfl, trivial⟩ ⟨H.r12, trivial⟩
  -- the frame's words, by part
  have fwE := FW.left (FW.left (FW.left H.fw))
  have fwC := FW.left fwE
  have fwK : FW m0 d (keepW m0 i acc.2.1) :=
    FW.append (FW.left (FW.left fwC)) (FW.append (FW.right fwC) (FW.right H.fw))
  have fwY : FW m0 d (ewW 264 (((forms.getD i #[]).getD 0 #[]).evaluate xs) ++
      ewW 288 (((forms.getD i #[]).getD 1 #[]).evaluate xs)) :=
    FW.append (FW.right (FW.left (FW.left H.fw))) (FW.right (FW.left H.fw))
  refine exec_then (infix_of b9_in_code (by simp [b9]) hp) exit_b9 wf9 (fun _ _ ↦ rfl) hm9
    fun st9 hm9' hpc9 ↦ ?_
  have mid9 : MidOk 384 0 slots S9 = true := by decide +kernel
  obtain ⟨hb9, hs9⟩ := blockL h H.bd wf9 hm9' mid9 (by decide +kernel)
  have it9 := itLocal h hi H.it (hm9'.kept wf9) hs9
  have fw9 : FW m0 st9.data (tailW m0 i acc.2.1) :=
    FW.append (fw_block wf9 hm9' (writesIn_of_mid mid9) (L := keepW m0 i acc.2.1)
      (offs_of (P := fun o ↦ o + 8 ≤ 392) rfl)
      (by change missO S9 [40, 80, 88, 96, 104, 112, 56, 64, 72, 144, 152, 160, 128, 136, 120] = true; decide +kernel) fwK)
      (fw_wrote hm9' (by omega) (show WordW 0 48 (.reg .rbp) S9 by decide +kernel) H.rbp)
  have fwY9 := fw_block wf9 hm9' (writesIn_of_mid mid9) (offs_of (P := fun o ↦ o + 8 ≤ 392) rfl)
    (by change missO S9 [264, 272, 280, 288, 296, 304] = true; decide +kernel) fwY
  have q9x := copyEval (j := 312) (by omega) hm9' H.last (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have vv : EWsAt st9.data.dmem (off (fb m0) 264)
      [((forms.getD i #[]).getD 0 #[]).evaluate xs, ((forms.getD i #[]).getD 1 #[]).evaluate xs,
        ((forms.getD i #[]).getD 2 #[]).evaluate xs] := by
    rw [ewsAt_cons, off_off, ewsAt_cons, off_off, ewsAt_cons]
    exact ⟨fw_ew.mp (FW.left fwY9), fw_ew.mp (FW.right fwY9), fw_ew.mp q9x, ewsAt_nil _ _⟩
  have rg9 : ∀ {r : Reg64} {v : Sym}, S9.reg r = some v → reg st9.data r = v.eval e9 :=
    fun hv ↦ hm9'.regs _ _ hv
  have e9o : reg st9.data .rdi = off (fb m0) 16 := (rg9 (r := .rdi) (v := .ptr 0 16) rfl).trans (eval_ptr0 16)
  have e9p : reg st9.data .rsi = reg m0 .rcx :=
    (rg9 (r := .rsi) (v := .load 0 88 8) rfl).trans (ld0 (fwK (88, .ofBitVec (reg m0 .rcx)) (by
      simp [loopW, baseW, cws])))
  have e9pn : reg st9.data .rdx = 3#64 := rg9 (r := .rdx) (v := .lit 3) rfl
  have e9v : reg st9.data .rcx = off (fb m0) 264 :=
    (rg9 (r := .rcx) (v := .ptr 0 264) rfl).trans (eval_ptr0 264)
  have e9vn : reg st9.data .r8 = 3#64 := rg9 (r := .r8) (v := .lit 3) rfl
  have hc9 : 384 + dotStack ≤ N := by rw [N_eq]; decide
  have hn : NativeRustcVm.NoWrap (fb m0) 392 := frame_noWrap (F := 384) (Pre.stack h) (by rw [N_eq]; omega)
  have pre9 : DotPre st9.data := by
    unfold DotPre SliceOk EWResultOk EWResultApart
    rw [e9o, e9p, e9pn, e9v, e9vn]
    change StackOk _ _ ∧ (Readable _ _ 72 ∧ OffStack _ _ 72 _) ∧
      (Readable _ _ 72 ∧ OffStack _ _ 72 _) ∧ (Readable _ _ 24 ∧ OffStack _ _ 24 _) ∧ _
    refine ⟨hb9.stackOk_at (Pre.stack h) (by omega) (by simpa using hc9),
      readSlice h hb9 hc9 (Pre.fp h).1 (Pre.fp h).2.1,
      frameSlice h hb9 hc9 (by omega) (by omega) (by omega),
      frameSlice h hb9 hc9 (by omega) (by omega) (by omega),
      apart_sub hn (frame_ap h (Pre.fp h).2.1) (by omega), ?_⟩
    left
    rw [toNat_off (by have := hn; unfold NativeRustcVm.NoWrap at this; omega),
      toNat_off (by have := hn; unfold NativeRustcVm.NoWrap at this; omega)]
    omega
  have e9fp : slice st9.data (reg st9.data .rsi) (reg st9.data .rdx) = fpw m0 := by
    rw [e9p, e9pn, slice_same (same_readIn h hb9 (Pre.fp h))]
    rfl
  have e9fv : slice st9.data (reg st9.data .rcx) (reg st9.data .r8) =
      (forms.getD i #[]).map (·.evaluate xs) := by
    rw [e9v, e9vn, slice_repr (by rfl : (3#64).toNat = (#[_, _, _] : Array EW).size) vv]
    apply form_evals
    have hi' : i < forms.size := by rw [forms_size h]; exact hi
    rw [NativeVm.Math.Tables.getD_eq_getElem' _ _ hi', forms_row h hi']
  have ec : frameEW m0 d 168 (dotC m0 i xs) := fw_ew.mp (FW.right fwE)
  obtain ⟨c0, c1, c2⟩ := NativeRustcVm.Transcript.ewAt_iff.mp ec
  simp only [off_off] at c1 c2
  have ew : (Sym.load 0 64 8).eval e9 = wA m0 + BitVec.ofNat 64 (24 * i) :=
    ld0 (fwK (64, .ofBitVec (wA m0 + BitVec.ofNat 64 (24 * i))) (by simp [loopW, baseW, walks]))
  have ee : (Sym.load 0 56 8).eval e9 = evi m0 i :=
    ld0 (fwK (56, .ofBitVec (evi m0 i)) (by simp [loopW, baseW, walks]))
  have eh : (Sym.load 0 72 8).eval e9 = hA m0 + BitVec.ofNat 64 (8 * i) :=
    ld0 (fwK (72, .ofBitVec (hA m0 + BitVec.ofNat 64 (8 * i))) (by simp [loopW, baseW, walks]))
  simp only [PcOk] at hpc9
  refine call_then (env := e9) hpc9 hdot pre9 fun d9 hpc9' hrsp9 post9 ↦ ?_
  unfold DotPost at post9
  rw [e9o, e9fp, e9fv] at post9
  obtain ⟨q9, so9, sv9⟩ := post9
  have hb9' := callL h hb9 hc9 sv9 hrsp9 (by omega) so9
  have it9' := itLocal h hi it9 sv9.2 (localSame h hb9 hc9 (by omega) so9)
  have fw9' := fw_callL h hb9 hc9 (by omega) so9 (L := tailW m0 i acc.2.1)
    (offs_of (P := fun o ↦ 8 ≤ o ∧ o + 8 ≤ 392 ∧ (o + 8 ≤ 16 ∨ 16 + 24 ≤ o)) rfl) fw9
  let ra10 := (Host.addrOf (k + b10Offset + b10.length)).toBitVec
  let e10 := E m0 d9.data [] ra10
  have wf10 : e10.WF := wf_nil h hb9'.fr.kept
  have hm10 : Match e10 sF d9.data := match_body hb9' ⟨rfl, trivial⟩ trivial
  have hp0 : (Sym.reg .r15).eval e10 = (dotC m0 i xs).c0.toBitVec := by
    rw [eval_reg, saved_reg sv9 .r15 rfl, rg9 (r := .r15) (v := .load 0 168 8) rfl]; exact ld0 c0
  have hp1 : (Sym.reg .r13).eval e10 = (dotC m0 i xs).c1.toBitVec := by
    rw [eval_reg, saved_reg sv9 .r13 rfl, rg9 (r := .r13) (v := .load 0 176 8) rfl]; exact ld0 c1
  have hp2 : (Sym.reg .rbp).eval e10 = (dotC m0 i xs).c2.toBitVec := by
    rw [eval_reg, saved_reg sv9 .rbp rfl, rg9 (r := .rbp) (v := .load 0 184 8) rfl]; exact ld0 c2
  have hbx : reg d9.data .rbx = wA m0 + BitVec.ofNat 64 (24 * i) := by
    rw [saved_reg sv9 .rbx rfl, rg9 (r := .rbx) (v := .load 0 64 8) rfl]; exact ew
  change frameEW m0 d9.data 16 (dotF m0 (forms.getD i #[]) xs) at q9
  obtain ⟨f0, f1, f2⟩ := NativeRustcVm.Transcript.ewAt_iff.mp q9
  simp only [off_off] at f1 f2
  refine at_pc (hpc9'.trans (addr_eq (by rw [Nat.add_assoc, b9_next])))
    (exec_then (infix_of b10_in_code (by simp [b10]) hp) exit_b10 wf10 (fun _ _ ↦ rfl) hm10
      fun st10 hm10' hpc10 ↦ ?_)
  have mid10 : MidOk 384 0 slots S10 = true := by decide +kernel
  obtain ⟨hb10, hs10⟩ := blockL h hb9' wf10 hm10' mid10 (by decide +kernel)
  have it10 := itLocal h hi it9' (hm10'.kept wf10) hs10
  have fw10 := fw_block wf10 hm10' (writesIn_of_mid mid10) (L := tailW m0 i acc.2.1)
    (offs_of (P := fun o ↦ o + 8 ≤ 392) rfl)
    (by change missO S10 [40, 80, 88, 96, 104, 112, 56, 64, 72, 144, 152, 160, 128, 136, 120, 48] = true; decide +kernel) fw9'
  have rg10 : ∀ {r : Reg64} {v : Sym}, S10.reg r = some v → reg st10.data r = v.eval e10 :=
    fun hv ↦ hm10'.regs _ _ hv
  have e10o : reg st10.data .rdi = off (fb m0) 16 :=
    (rg10 (r := .rdi) (v := .ptr 0 16) rfl).trans (eval_ptr0 16)
  have e10w : reg st10.data .rsi = wA m0 + BitVec.ofNat 64 (24 * i) :=
    (rg10 (r := .rsi) (v := .reg .rbx) rfl).trans hbx
  have e10x : reg st10.data .rdx = off (fb m0) 192 :=
    (rg10 (r := .rdx) (v := .ptr 0 192) rfl).trans (eval_ptr0 192)
  have mix : frameEW m0 st10.data 192 (dotC m0 i xs + dotF m0 (forms.getD i #[]) xs) := by
    apply fw_ew.mp
    intro p hp
    simp only [ewW, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine wroteW hm10' (by omega) (show WordW 0 192 (.bin .xor .W64 (.reg .r15) (.load 0 16 8)) S10 by decide +kernel) ?_
      rw [eval_xor, hp0, ld0 f0, ew_xor0]
    · refine wroteW hm10' (by omega) (show WordW 0 200 (.bin .xor .W64 (.reg .r13) (.load 0 24 8)) S10 by decide +kernel) ?_
      rw [eval_xor, hp1, ld0 f1, ew_xor1]
    · refine wroteW hm10' (by omega) (show WordW 0 208 (.bin .xor .W64 (.reg .rbp) (.load 0 32 8)) S10 by decide +kernel) ?_
      rw [eval_xor, hp2, ld0 f2, ew_xor2]
  have hc10 : 384 + ewMulStack ≤ N := by rw [N_eq]; decide
  have pre10 : EWMulPre st10.data := by
    unfold EWMulPre EWArgOk
    rw [e10o, e10w, e10x]
    have ho := frameSlice h hb10 hc10 (j := 16) (l := 24) (by omega) (by omega) (by omega)
    have hx := frameSlice h hb10 hc10 (j := 192) (l := 24) (by omega) (by omega) (by omega)
    have hw := readSlice h hb10 hc10 (w_rin h hi).1 (w_rin h hi).2.1
    exact ⟨hb10.stackOk_at (Pre.stack h) (by omega) (by simpa using hc10),
      ⟨ho.1.1, ho.1.2, ho.2⟩, ⟨hw.1.1, hw.1.2, hw.2⟩, ⟨hx.1.1, hx.1.2, hx.2⟩⟩
  simp only [PcOk] at hpc10
  refine call_then (env := e10) hpc10 hmul pre10 fun d10 hpc10' hrsp10 post10 ↦ ?_
  unfold EWMulPost at post10
  rw [e10o, e10w, e10x, weight_value h hi hb10, NativeRustcVm.ewOf_of_ewAt mix] at post10
  obtain ⟨q10, so10, sv10⟩ := post10
  have hb10' := callL h hb10 hc10 sv10 hrsp10 (by omega) so10
  have fw10' := fw_callL h hb10 hc10 (by omega) so10 (L := tailW m0 i acc.2.1)
    (offs_of (P := fun o ↦ 8 ≤ o ∧ o + 8 ≤ 392 ∧ (o + 8 ≤ 16 ∨ 16 + 24 ≤ o)) rfl) fw10
  refine at_pc (hpc10'.trans (addr_eq (by rw [Nat.add_assoc, b10_next])))
    (cont d10.data ⟨hb10', fw10', itLocal h hi it10 sv10.2 (localSame h hb10 hc10 (by omega) so10),
      q10, ?_, ?_, ?_⟩)
  · rw [saved_reg sv10 .r12 rfl, rg10 (r := .r12) (v := .reg .r12) rfl, eval_reg, saved_reg sv9 .r12 rfl,
      rg9 (r := .r12) (v := .load 0 72 8) rfl]; exact eh
  · rw [saved_reg sv10 .r14 rfl, rg10 (r := .r14) (v := .reg .r14) rfl, eval_reg, saved_reg sv9 .r14 rfl,
      rg9 (r := .r14) (v := .load 0 56 8) rfl]; exact ee
  · rw [saved_reg sv10 .rbx rfl, rg10 (r := .rbx) (v := .reg .rbx) rfl, eval_reg]; exact hbx

end

end NativeRustcVmX64.Tables.TableTerms
