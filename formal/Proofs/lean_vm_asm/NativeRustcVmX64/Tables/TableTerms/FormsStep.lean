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
open NativeRustcVm.Tables.TableTerms

@[expose] public section

def summand (m0 : MachineData) (i : Nat) (fs : Array FormW) (xs : Array EW) : EW :=
  wt m0 i * dotF m0 fs xs

/-- The frame's words the rest of the iteration reads. -/
abbrev tailW [Labels] (m0 : MachineData) (i : Nat) (f : EW) : List (Nat × UInt64) :=
  loopW m0 i f ++ fptW m0 i

structure Weighted [Labels] (a : NativeRustcVm.Region) (m0 : MachineData) (i : Nat) (acc : Acc)
    (xs : Array EW) (s' : TState) (w : EW) (d : MachineData) : Prop where
  bd : Bd m0 272 N slots (outs m0) 8 d
  fw : FW m0 d (tailW m0 i acc.1)
  it : It a m0 i acc.2 xs s' d
  value : frameEW m0 d 128 w
  r13 : reg d .r13 = evi m0 i
  r14 : reg d .r14 = wA m0 + BitVec.ofNat 64 (24 * i)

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
    {d : MachineData} {o : Nat} (hb : Bd m0 272 N slots (outs m0) o d) :
    ewOf d.dmem (wA m0 + BitVec.ofNat 64 (24 * i)) = wt m0 i := by
  have hs := same_readIn h hb (w_rin h hi)
  unfold wt wts
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_eq_getElem (by simp [nTables, NativeVm.Math.Tables.tablesW_size]; omega),
    Option.getD_some, NativeRustcVm.getElem_ewsOf]
  exact NativeRustcVm.ewOf_congr fun j hj ↦ hs j hj

/-- The form evaluations are weighted by the form powers, the dot multiplied by this table's
weight. -/
theorem weight_step (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hdot : Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {i : Nat} (hi : i < 6) {acc : Acc} {xs : Array EW} {s' : TState} {d : MachineData}
    (H : FormsDone a m0 i acc xs s'
      ((forms.getD i #[]).getD 0 #[] |>.evaluate xs)
      ((forms.getD i #[]).getD 1 #[] |>.evaluate xs)
      ((forms.getD i #[]).getD 2 #[] |>.evaluate xs) d)
    (cont : ∀ d', Weighted a m0 i acc xs s' (summand m0 i (forms.getD i #[]) xs) d' →
      Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨d', Host.addrOf (k + b9Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨d, Host.addrOf (k + b7Offset)⟩ := by
  let ra7 := (Host.addrOf (k + b7Offset + b7.length)).toBitVec
  let e7 := E m0 d [] ra7
  have wf7 : e7.WF := wf_nil h H.bd.fr.kept
  have hm7 : Match e7 valS d := match_body H.bd ⟨rfl, trivial⟩ ⟨H.rbx, trivial⟩
  -- the frame's words, by part
  have fwT : FW m0 d (tailW m0 i acc.1) :=
    FW.append (FW.left (FW.left (FW.left H.fw))) (FW.right H.fw)
  have fwY : FW m0 d (ewW 152 (((forms.getD i #[]).getD 0 #[]).evaluate xs) ++
      ewW 176 (((forms.getD i #[]).getD 1 #[]).evaluate xs)) :=
    FW.append (FW.right (FW.left (FW.left H.fw))) (FW.right (FW.left H.fw))
  refine exec_then (infix_of b7_in_code (by simp [b7]) hp) exit_b7 wf7 (fun _ _ ↦ rfl) hm7
    fun st7 hm7' hpc7 ↦ ?_
  have mid7 : MidOk 272 0 slots S7 = true := by decide +kernel
  obtain ⟨hb7, hs7⟩ := blockL h H.bd wf7 hm7' mid7 (by decide +kernel)
  have it7 := itLocal h hi H.it (hm7'.kept wf7) hs7
  have fw7 : FW m0 st7.data (tailW m0 i acc.1) :=
    fw_block wf7 hm7' (writesIn_of_mid mid7) (L := tailW m0 i acc.1)
      (offs_of (P := fun o ↦ o + 8 ≤ 280) rfl)
      (by change missO S7 [8, 56, 64, 72, 80, 40, 48, 96, 104, 112, 120, 88] = true
          decide +kernel) fwT
  have fwY7 := fw_block wf7 hm7' (writesIn_of_mid mid7) (offs_of (P := fun o ↦ o + 8 ≤ 280) rfl)
    (by change missO S7 [152, 160, 168, 176, 184, 192] = true; decide +kernel) fwY
  have q7x := copyEval (j := 200) (by omega) hm7' H.last (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have vv : EWsAt st7.data.dmem (off (fb m0) 152)
      [((forms.getD i #[]).getD 0 #[]).evaluate xs, ((forms.getD i #[]).getD 1 #[]).evaluate xs,
        ((forms.getD i #[]).getD 2 #[]).evaluate xs] := by
    rw [ewsAt_cons, off_off, ewsAt_cons, off_off, ewsAt_cons]
    exact ⟨fw_ew.mp (FW.left fwY7), fw_ew.mp (FW.right fwY7), fw_ew.mp q7x, ewsAt_nil _ _⟩
  have rg7 : ∀ {r : Reg64} {v : Sym}, S7.reg r = some v → reg st7.data r = v.eval e7 :=
    fun hv ↦ hm7'.regs _ _ hv
  have e7o : reg st7.data .rdi = off (fb m0) 16 := (rg7 (r := .rdi) (v := .reg .r12) rfl).trans H.r12
  have e7p : reg st7.data .rsi = reg m0 .rdx :=
    (rg7 (r := .rsi) (v := .load 0 56 8) rfl).trans (ld0 (fwT (56, .ofBitVec (reg m0 .rdx)) (by
      simp [loopW, baseW, cws])))
  have e7pn : reg st7.data .rdx = 3#64 := rg7 (r := .rdx) (v := .lit 3) rfl
  have e7v : reg st7.data .rcx = off (fb m0) 152 :=
    (rg7 (r := .rcx) (v := .ptr 0 152) rfl).trans (eval_ptr0 152)
  have e7vn : reg st7.data .r8 = 3#64 := rg7 (r := .r8) (v := .lit 3) rfl
  have hc7 : 272 + dotStack ≤ N := by rw [N_eq]; decide
  have hn : NativeRustcVm.NoWrap (fb m0) 280 := frame_noWrap (F := 272) (Pre.stack h) (by rw [N_eq]; omega)
  have pre7 : DotPre st7.data := by
    unfold DotPre SliceOk EWResultOk EWResultApart
    rw [e7o, e7p, e7pn, e7v, e7vn]
    change StackOk _ _ ∧ (Readable _ _ 72 ∧ OffStack _ _ 72 _) ∧
      (Readable _ _ 72 ∧ OffStack _ _ 72 _) ∧ (Readable _ _ 24 ∧ OffStack _ _ 24 _) ∧ _
    refine ⟨hb7.stackOk_at (Pre.stack h) (by omega) (by simpa using hc7),
      readSlice h hb7 hc7 (Pre.fp h).1 (Pre.fp h).2.1,
      frameSlice h hb7 hc7 (by omega) (by omega) (by omega),
      frameSlice h hb7 hc7 (by omega) (by omega) (by omega),
      apart_sub hn (frame_ap h (Pre.fp h).2.1) (by omega), ?_, by decide⟩
    left
    rw [toNat_off (by have := hn; unfold NativeRustcVm.NoWrap at this; omega),
      toNat_off (by have := hn; unfold NativeRustcVm.NoWrap at this; omega)]
    omega
  have e7fp : slice st7.data (reg st7.data .rsi) (reg st7.data .rdx) = fpw m0 := by
    rw [e7p, e7pn, slice_same (same_readIn h hb7 (Pre.fp h))]
    rfl
  have e7fv : slice st7.data (reg st7.data .rcx) (reg st7.data .r8) =
      (forms.getD i #[]).map (·.evaluate xs) := by
    rw [e7v, e7vn, slice_repr (by rfl : (3#64).toNat = (#[_, _, _] : Array EW).size) vv]
    apply form_evals
    have hi' : i < forms.size := by rw [forms_size h]; exact hi
    rw [NativeVm.Math.Tables.getD_eq_getElem' _ _ hi', forms_row h hi']
  have ew : (Sym.load 0 40 8).eval e7 = wA m0 + BitVec.ofNat 64 (24 * i) :=
    ld0 (fwT (40, .ofBitVec (wA m0 + BitVec.ofNat 64 (24 * i))) (by simp [loopW, baseW, walks]))
  simp only [PcOk] at hpc7
  refine call_then (env := e7) hpc7 hdot pre7 fun d7 hpc7' hrsp7 post7 ↦ ?_
  unfold DotPost at post7
  rw [e7o, e7fp, e7fv] at post7
  obtain ⟨q7, so7, sv7⟩ := post7
  have hb7' := callL h hb7 hc7 sv7 hrsp7 (by omega) so7
  have it7' := itLocal h hi it7 sv7.2 (localSame h hb7 hc7 (by omega) so7)
  have fw7' := fw_callL h hb7 hc7 (by omega) so7 (L := tailW m0 i acc.1)
    (offs_of (P := fun o ↦ 8 ≤ o ∧ o + 8 ≤ 280 ∧ (o + 8 ≤ 16 ∨ 16 + 24 ≤ o)) rfl) fw7
  change frameEW m0 d7.data 16 (dotF m0 (forms.getD i #[]) xs) at q7
  have r7p : reg d7.data .r12 = off (fb m0) 16 := by
    rw [saved_reg sv7 .r12 rfl, rg7 (r := .r12) (v := .reg .r12) rfl]; exact H.r12
  have r7e : reg d7.data .r13 = evi m0 i := by
    rw [saved_reg sv7 .r13 rfl, rg7 (r := .r13) (v := .reg .r13) rfl]; exact H.r13
  -- `b8`: the product with the weight.
  let ra8 := (Host.addrOf (k + b8Offset + b8.length)).toBitVec
  let e8 := E m0 d7.data [] ra8
  have wf8 : e8.WF := wf_nil h hb7'.fr.kept
  have hm8 : Match e8 sF d7.data := match_body hb7' ⟨rfl, trivial⟩ trivial
  refine at_pc (hpc7'.trans (addr_eq (by rw [Nat.add_assoc, b7_next])))
    (exec_then (infix_of b8_in_code (by simp [b8]) hp) exit_b8 wf8 (fun _ _ ↦ rfl) hm8
      fun st8 hm8' hpc8 ↦ ?_)
  have mid8 : MidOk 272 0 slots S8 = true := by decide +kernel
  obtain ⟨hb8, hs8⟩ := blockL h hb7' wf8 hm8' mid8 (by decide +kernel)
  have it8 := itLocal h hi it7' (hm8'.kept wf8) hs8
  have fw8 := fw_block wf8 hm8' (writesIn_of_mid mid8) (L := tailW m0 i acc.1)
    (offs_of (P := fun o ↦ o + 8 ≤ 280) rfl)
    (by change missO S8 [8, 56, 64, 72, 80, 40, 48, 96, 104, 112, 120, 88] = true
        decide +kernel) fw7'
  have x8 : frameEW m0 st8.data 16 (dotF m0 (forms.getD i #[]) xs) :=
    fw_ew.mp (fw_block wf8 hm8' (writesIn_of_mid mid8) (offs_of (P := fun o ↦ o + 8 ≤ 280) rfl)
      (by change missO S8 [16, 24, 32] = true; decide +kernel) (fw_ew.mpr q7))
  have rg8 : ∀ {r : Reg64} {v : Sym}, S8.reg r = some v → reg st8.data r = v.eval e8 :=
    fun hv ↦ hm8'.regs _ _ hv
  have ew8 : (Sym.load 0 40 8).eval e8 = wA m0 + BitVec.ofNat 64 (24 * i) :=
    ld0 (fw7' (40, .ofBitVec (wA m0 + BitVec.ofNat 64 (24 * i))) (by simp [loopW, baseW, walks]))
  have e8o : reg st8.data .rdi = off (fb m0) 128 :=
    (rg8 (r := .rdi) (v := .ptr 0 128) rfl).trans (eval_ptr0 128)
  have e8w : reg st8.data .rsi = wA m0 + BitVec.ofNat 64 (24 * i) :=
    (rg8 (r := .rsi) (v := .load 0 40 8) rfl).trans ew8
  have e8x : reg st8.data .rdx = off (fb m0) 16 := (rg8 (r := .rdx) (v := .reg .r12) rfl).trans r7p
  have hc8 : 272 + ewMulStack ≤ N := by rw [N_eq]; decide
  have pre8 : EWMulPre st8.data := by
    unfold EWMulPre EWArgOk
    rw [e8o, e8w, e8x]
    have ho := frameSlice h hb8 hc8 (j := 128) (l := 24) (by omega) (by omega) (by omega)
    have hx := frameSlice h hb8 hc8 (j := 16) (l := 24) (by omega) (by omega) (by omega)
    have hw := readSlice h hb8 hc8 (w_rin h hi).1 (w_rin h hi).2.1
    exact ⟨hb8.stackOk_at (Pre.stack h) (by omega) (by simpa using hc8),
      ⟨ho.1.1, ho.1.2, ho.2⟩, ⟨hw.1.1, hw.1.2, hw.2⟩, ⟨hx.1.1, hx.1.2, hx.2⟩⟩
  simp only [PcOk] at hpc8
  refine call_then (env := e8) hpc8 hmul pre8 fun d8 hpc8' hrsp8 post8 ↦ ?_
  unfold EWMulPost at post8
  rw [e8o, e8w, e8x, weight_value h hi hb8, NativeRustcVm.ewOf_of_ewAt x8] at post8
  obtain ⟨q8, so8, sv8⟩ := post8
  have hb8' := callL h hb8 hc8 sv8 hrsp8 (by omega) so8
  have fw8' := fw_callL h hb8 hc8 (by omega) so8 (L := tailW m0 i acc.1)
    (offs_of (P := fun o ↦ 8 ≤ o ∧ o + 8 ≤ 280 ∧ (o + 8 ≤ 128 ∨ 128 + 24 ≤ o)) rfl) fw8
  refine at_pc (hpc8'.trans (addr_eq (by rw [Nat.add_assoc, b8_next])))
    (cont d8.data ⟨hb8', fw8', itLocal h hi it8 sv8.2 (localSame h hb8 hc8 (by omega) so8),
      q8, ?_, ?_⟩)
  · rw [saved_reg sv8 .r13 rfl, rg8 (r := .r13) (v := .reg .r13) rfl]; exact r7e
  · rw [saved_reg sv8 .r14 rfl, rg8 (r := .r14) (v := .load 0 40 8) rfl]; exact ew8

end

end NativeRustcVmX64.Tables.TableTerms
