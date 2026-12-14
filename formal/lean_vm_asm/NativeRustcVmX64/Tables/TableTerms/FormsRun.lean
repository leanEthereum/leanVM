module

public import NativeRustcVmX64.Tables.TableTerms.Forms
public import NativeRustcVmX64.Code.Vm.Evaluate.Names

/-! # The three form calls and their result slots -/

namespace NativeRustcVmX64.Tables.TableTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVm.Bus
open NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.TableTerms

@[expose] public section

abbrev formsW [Labels] (m0 : MachineData) (i : Nat) (f : EW) := consW m0 i f ++ saveEval m0 i

abbrev evalW [Labels] (m0 : MachineData) (i : Nat) (f c : EW) := formsW m0 i f ++ ewW 168 c

structure FormsDone [Labels] (a : NativeRustcVm.Region) (m0 : MachineData) (i : Nat) (acc : Acc)
    (xs : Array EW) (s' : TState) (c y0 y1 y2 : EW) (d : MachineData) : Prop where
  bd : Bd m0 384 N slots (outs m0) 8 d
  fw : FW m0 d (evalW m0 i acc.2.1 c ++ ewW 264 y0 ++ ewW 288 y1)
  last : frameEW m0 d 16 y2
  it : It a m0 i acc.2.2 xs s' d
  r12 : reg d .r12 = BitVec.ofNat 64 (23160 * i)
  rbp : reg d .rbp = off (fb m0) 288
  r15 : reg d .r15 = off (fb m0) 16

end

public section

variable [Host] {k : Nat} {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState}
  {heights : Array Nat} {forms : Array (Array FormW)}

theorem copyEval {d d' : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {Sy : SState}
    {j : Nat} (hj : j + 24 ≤ 392) (hm : Match (E m0 d rest ret) Sy d') {x : EW}
    (hx : frameEW m0 d 16 x)
    (w0 : WordW 0 j (.load 0 16 8) Sy) (w1 : WordW 0 (j + 8) (.load 0 24 8) Sy)
    (w2 : WordW 0 (j + 16) (.load 0 32 8) Sy) : FW m0 d' (ewW j x) := by
  obtain ⟨x0, x1, x2⟩ := NativeRustcVm.Transcript.ewAt_iff.mp hx
  simp only [off_off] at x1 x2
  intro p hp
  simp only [ewW, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact wroteW hm (by omega) w0 (ld0 x0)
  · exact wroteW hm (by omega) w1 (ld0 x1)
  · exact wroteW hm (by omega) w2 (ld0 x2)

theorem formArgs {d : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {i j r : Nat} {f : FormW} {base fallback : Sym}
    (hb : (E m0 d rest ret).base r = fR m0 i)
    (hF : FormBufAt d.dmem (off (fA m0) (formBufBytes * (3 * i + j))) f)
    (hp : (formA base).eval (E m0 d rest ret) = fR m0 i) :
    ((formLen r j).eval (E m0 d rest ret)).toNat = f.size ∧
      (formPtr r j base fallback).eval (E m0 d rest ret) =
        off (off (fA m0) (formBufBytes * (3 * i + j))) 8 := by
  have hw := formLoad hb hF
  have hclip := formClip_false hF.len_le hw
  refine ⟨?_, ?_⟩
  · simp only [formLen, eval_ite, hclip, Bool.false_eq_true, ↓reduceIte, hw, UInt64.toNat_toBitVec,
      UInt64.toNat_ofNat']
    have hf := hF.len_le
    change f.size ≤ 241 at hf
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [formPtr, eval_ite, hclip, Bool.false_eq_true, ↓reduceIte, eval_add, hp]
    change fR m0 i + BitVec.ofNat 64 (7720 * j + 8) = _
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, formAddr]

/-- The arithmetic progression for the forms visits precisely the model's three forms. -/
theorem eval_forms (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hev : ∀ f, Spec (Labels.label NativeRustcVmX64.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f))
    {i : Nat} (hi : i < 6) {acc : Acc} {xs : Array EW} {s' : TState} {d : MachineData}
    (H : Cm a m0 i acc xs s' d) (hxs : xs.size = (tb i).width)
    {Q : MachineState → Prop}
    (cont : ∀ d', FormsDone a m0 i acc xs s' (dotC m0 i xs)
      ((forms.getD i #[]).getD 0 #[] |>.evaluate xs)
      ((forms.getD i #[]).getD 1 #[] |>.evaluate xs)
      ((forms.getD i #[]).getD 2 #[] |>.evaluate xs) d' →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b9Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b6Offset)⟩ := by
  have hi' : i < forms.size := by rw [forms_size h]; exact hi
  have hr := forms_row h hi'
  have getForm : ∀ {data : MachineData} {o : Nat}, Bd m0 384 N slots (outs m0) o data →
      ∀ j, j < 3 → FormBufAt data.dmem (off (fA m0) (formBufBytes * (3 * i + j)))
        ((forms.getD i #[]).getD j #[]) := by
    intro data o hb j hj
    rw [NativeVm.Math.Tables.getD_eq_getElem' _ _ hi',
      NativeVm.Math.Tables.getD_eq_getElem' _ _ (by omega)]
    exact form_at h hb hi' (by omega)
  have hw := width_le hi
  let ra6 := (Host.addrOf (k + b6Offset + b6.length)).toBitVec
  let e6 := E m0 d [(argA m0, 32), (fR m0 i, 23160)] ra6
  have wf6 : e6.WF := wf_form0 h hi H.bd.fr.kept
  have eq6a : (Sym.load 1 8 8).eval e6 = fA m0 :=
    (load_eq_wordOf e6 1 8).trans (arg_word h H.bd (j := 1) (by decide))
  have eq6x : (formA (.load 1 8 8)).eval e6 = fR m0 i := by
    unfold formA
    rw [eval_add, eq6a, eval_reg, H.r12]; rfl
  have hm6 : Match e6 form0S d := by
    refine match_body H.bd (rest := [(argA m0, 32), (fR m0 i, 23160)]) (ret := ra6)
      (sizes := [392, 32, 23160])
      (aliases := [(.ptr 0 400, 1, 8), (formA (.load 1 8 8), 2, 0)])
      ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, by change (formA (.load 1 8 8)).eval e6 = fR m0 i + 0#64; rw [BitVec.add_zero]; exact eq6x, trivial⟩
    change off (fb m0) 400 = argA m0 + 8#64
    rw [show 400 = 384 + 16 by decide, frame_add, NativeRustcVm.addr_add_add]
  refine exec_then (infix_of b6_in_code (by simp [b6]) hp) exit_b6 wf6 (fun _ _ ↦ rfl) hm6
    fun st6 hm6' hpc6 ↦ ?_
  have mid6 : MidOk 384 0 slots S6 = true := by decide +kernel
  obtain ⟨hb6, hs6⟩ := blockL h H.bd wf6 hm6' mid6 (by decide +kernel)
  have it6 := itLocal h hi H.it (hm6'.kept wf6) hs6
  have rg6 : ∀ {r : Reg64} {v : Sym}, S6.reg r = some v → reg st6.data r = v.eval e6 :=
    fun hv ↦ hm6'.regs _ _ hv
  have fw6 : FW m0 st6.data (evalW m0 i acc.2.1 (dotC m0 i xs)) := by
    apply FW.append
    · apply FW.append (fw_block wf6 hm6' (writesIn_of_mid mid6)
        (by simp [consW, loopW, baseW, cws, walks, saveTab, saveCounts, ewW]) (by change missO S6 [40, 64, 72, 80, 88, 96, 48, 56, 144, 152, 160, 104, 128, 112, 120] = true; decide +kernel) H.fw)
      exact fw_wrote hm6' (by omega) (show WordW 0 136 (.reg .rbx) S6 by decide +kernel) H.rbx
    · exact fw_block wf6 hm6' (writesIn_of_mid mid6) (by simp [ewW]) (by change missO S6 [168, 176, 184] = true; decide +kernel) (fw_ew.mpr H.c)
  have hf6 := getForm hb6 0 (by decide)
  have ar6 := formArgs (r := 2) (j := 0) (fallback := .lit 8) (by rfl) (getForm H.bd 0 (by decide)) eq6x
  have sex6 : reg st6.data .rcx = evi m0 i + 736#64 :=
    (rg6 (r := .rcx) (v := .load 0 128 8) rfl).trans (ld0 (H.fw (128, .ofBitVec (evi m0 i + 736#64)) (by simp [consW, saveTab])))
  have wid6 : (reg st6.data .r8).toNat = (tb i).width := by
    rw [rg6 (r := .r8) (v := .reg .r13) rfl, eval_reg, H.r13, toNat_bv (by omega)]
  refine eval_call h hev hi (j := 0) (by decide) (env := e6) hpc6 hb6 it6 hxs
    ((rg6 (r := .rdi) (v := .ptr 0 16) rfl).trans (eval_ptr0 16))
    ((rg6 (r := .rsi) (v := formPtr 2 0 (.load 1 8 8) (.lit 8)) rfl).trans ar6.2) hf6
    ((congrArg BitVec.toNat (rg6 (r := .rdx) (v := formLen 2 0) rfl)).trans ar6.1)
    sex6 wid6 (L := evalW m0 i acc.2.1 (dotC m0 i xs))
    (by simp [consW, loopW, baseW, cws, walks, saveTab, saveCounts, saveEval, ewW]) fw6
    fun d6 hb6' fw6' it6' x6 sv6 ↦ ?_
  have p6 : reg d6 .r15 = off (fb m0) 16 :=
    (sv6 .r15 rfl).trans ((rg6 (r := .r15) (v := .ptr 0 16) rfl).trans (eval_ptr0 16))
  have r6fp : reg d6 .r14 = fA m0 := (sv6 .r14 rfl).trans ((rg6 (r := .r14) (v := .load 1 8 8) rfl).trans eq6a)
  have r6n : reg d6 .r13 = BitVec.ofNat 64 (tb i).width :=
    (sv6 .r13 rfl).trans ((rg6 (r := .r13) (v := .reg .r13) rfl).trans H.r13)
  have r6o : reg d6 .r12 = BitVec.ofNat 64 (23160 * i) :=
    (sv6 .r12 rfl).trans ((rg6 (r := .r12) (v := .reg .r12) rfl).trans H.r12)
  have r6x : reg d6 .rbx = evi m0 i + 736#64 :=
    (sv6 .rbx rfl).trans ((rg6 (r := .rbx) (v := .load 0 128 8) rfl).trans
      (ld0 (H.fw (128, .ofBitVec (evi m0 i + 736#64)) (by simp [consW, saveTab]))))
  let ra7 := (Host.addrOf (k + b7Offset + b7.length)).toBitVec
  let e7 := E m0 d6 [(fR m0 i, 23160)] ra7
  have wf7 : e7.WF := wf_form h hi hb6'.fr.kept
  have eq7x : (formA (.reg .r14)).eval e7 = fR m0 i := by
    unfold formA
    rw [eval_add, eval_reg, eval_reg, r6fp, r6o]; rfl
  have hm7 : Match e7 formS d6 :=
    match_body hb6' (rest := [(fR m0 i, 23160)]) (sizes := [392, 23160])
      (aliases := [(formA (.reg .r14), 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨by change (formA (.reg .r14)).eval e7 = fR m0 i + 0#64; rw [BitVec.add_zero]; exact eq7x, trivial⟩
  refine at_pc (addr_eq (by rw [Nat.add_assoc, b6_next]))
    (exec_then (infix_of b7_in_code (by simp [b7]) hp) exit_b7 wf7 (fun _ _ ↦ rfl) hm7
      fun st7 hm7' hpc7 ↦ ?_)
  have mid7 : MidOk 384 0 slots S7 = true := by decide +kernel
  obtain ⟨hb7, hs7⟩ := blockL h hb6' wf7 hm7' mid7 (by decide +kernel)
  have it7 := itLocal h hi it6' (hm7'.kept wf7) hs7
  have rg7 : ∀ {r : Reg64} {v : Sym}, S7.reg r = some v → reg st7.data r = v.eval e7 :=
    fun hv ↦ hm7'.regs _ _ hv
  have c7 := copyEval (j := 264) (by omega) hm7' x6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have fw7 := FW.append (fw_block wf7 hm7' (writesIn_of_mid mid7)
    (by simp [consW, loopW, baseW, cws, walks, saveTab, saveCounts, saveEval, ewW]) (by change missO S7 [40, 64, 72, 80, 88, 96, 48, 56, 144, 152, 160, 104, 128, 112, 120, 136, 168, 176, 184] = true; decide +kernel) fw6') c7
  have ar7 := formArgs (r := 1) (j := 1) (fallback := .reg .rbp) rfl (getForm hb6' 1 (by decide)) eq7x
  refine eval_call h hev hi (j := 1) (by decide) (env := e7) hpc7 hb7 it7 hxs
    ((rg7 (r := .rdi) (v := .reg .r15) rfl).trans p6)
    ((rg7 (r := .rsi) (v := formPtr 1 1 (.reg .r14) (.reg .rbp)) rfl).trans ar7.2)
    (getForm hb7 1 (by decide))
    ((congrArg BitVec.toNat (rg7 (r := .rdx) (v := formLen 1 1) rfl)).trans ar7.1)
    ((rg7 (r := .rcx) (v := .reg .rbx) rfl).trans r6x) (by
      rw [rg7 (r := .r8) (v := .reg .r13) rfl, eval_reg, r6n, toNat_bv (by omega)])
    (by simp [consW, loopW, baseW, cws, walks, saveTab, saveCounts, saveEval, ewW]) fw7
    fun d7 hb7' fw7' it7' x7 sv7 ↦ ?_
  have p7 : reg d7 .r15 = off (fb m0) 16 := (sv7 .r15 rfl).trans ((rg7 (r := .r15) (v := .reg .r15) rfl).trans p6)
  have r7o : reg d7 .r12 = BitVec.ofNat 64 (23160 * i) :=
    (sv7 .r12 rfl).trans ((rg7 (r := .r12) (v := .reg .r12) rfl).trans r6o)
  have r7n : reg d7 .r13 = BitVec.ofNat 64 (tb i).width :=
    (sv7 .r13 rfl).trans ((rg7 (r := .r13) (v := .reg .r13) rfl).trans r6n)
  have r7x : reg d7 .rbx = evi m0 i + 736#64 :=
    (sv7 .rbx rfl).trans ((rg7 (r := .rbx) (v := .reg .rbx) rfl).trans r6x)
  let ra8 := (Host.addrOf (k + b8Offset + b8.length)).toBitVec
  let e8 := E m0 d7 [(fR m0 i, 23160)] ra8
  have wf8 : e8.WF := wf_form h hi hb7'.fr.kept
  have eq8x : (formA (.reg .r14)).eval e8 = fR m0 i := by
    unfold formA
    rw [eval_add, eval_reg, eval_reg, sv7 .r14 rfl, rg7 (r := .r14) (v := .reg .r14) rfl,
      eval_reg, r6fp, r7o]; rfl
  have hm8 : Match e8 formS d7 :=
    match_body hb7' (rest := [(fR m0 i, 23160)]) (sizes := [392, 23160])
      (aliases := [(formA (.reg .r14), 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨by change (formA (.reg .r14)).eval e8 = fR m0 i + 0#64; rw [BitVec.add_zero]; exact eq8x, trivial⟩
  refine at_pc (addr_eq (by rw [Nat.add_assoc, b7_next]))
    (exec_then (infix_of b8_in_code (by simp [b8]) hp) exit_b8 wf8 (fun _ _ ↦ rfl) hm8
      fun st8 hm8' hpc8 ↦ ?_)
  have mid8 : MidOk 384 0 slots S8 = true := by decide +kernel
  obtain ⟨hb8, hs8⟩ := blockL h hb7' wf8 hm8' mid8 (by decide +kernel)
  have it8 := itLocal h hi it7' (hm8'.kept wf8) hs8
  have rg8 : ∀ {r : Reg64} {v : Sym}, S8.reg r = some v → reg st8.data r = v.eval e8 :=
    fun hv ↦ hm8'.regs _ _ hv
  have c8 := copyEval (j := 288) (by omega) hm8' x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have fw8 := FW.append (fw_block wf8 hm8' (writesIn_of_mid mid8)
    (by simp [consW, loopW, baseW, cws, walks, saveTab, saveCounts, saveEval, ewW]) (by change missO S8 [40, 64, 72, 80, 88, 96, 48, 56, 144, 152, 160, 104, 128, 112, 120, 136, 168, 176, 184, 264, 272, 280] = true; decide +kernel) fw7') c8
  have ar8 := formArgs (r := 1) (j := 2) (fallback := .lit 8) rfl (getForm hb7' 2 (by decide)) eq8x
  refine eval_call h hev hi (j := 2) (by decide) (env := e8) hpc8 hb8 it8 hxs
    ((rg8 (r := .rdi) (v := .reg .r15) rfl).trans p7)
    ((rg8 (r := .rsi) (v := formPtr 1 2 (.reg .r14) (.lit 8)) rfl).trans ar8.2)
    (getForm hb8 2 (by decide))
    ((congrArg BitVec.toNat (rg8 (r := .rdx) (v := formLen 1 2) rfl)).trans ar8.1)
    ((rg8 (r := .rcx) (v := .reg .rbx) rfl).trans r7x) (by
      rw [rg8 (r := .r8) (v := .reg .r13) rfl, eval_reg, r7n, toNat_bv (by omega)])
    (by simp [consW, loopW, baseW, cws, walks, saveTab, saveCounts, saveEval, ewW]) fw8
    fun d8 hb8' fw8' it8' x8 sv8 ↦ ?_
  refine at_pc (addr_eq (by rw [Nat.add_assoc, b8_next])) (cont d8 ⟨hb8', fw8', x8, it8', ?_, ?_, ?_⟩)
  · exact (sv8 .r12 rfl).trans ((rg8 (r := .r12) (v := .reg .r12) rfl).trans r7o)
  · exact (sv8 .rbp rfl).trans ((rg8 (r := .rbp) (v := .ptr 0 288) rfl).trans (eval_ptr0 288))
  · exact (sv8 .r15 rfl).trans ((rg8 (r := .r15) (v := .reg .r15) rfl).trans p7)

end

end NativeRustcVmX64.Tables.TableTerms
