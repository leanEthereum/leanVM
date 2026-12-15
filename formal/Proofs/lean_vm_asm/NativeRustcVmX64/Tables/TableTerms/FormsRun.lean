module

public import NativeRustcVmX64.Tables.TableTerms.Forms
public import Bridge.NativeRustcVmX64.Code.Vm.Evaluate.Names

/-! # The three form calls and their result slots -/

namespace NativeRustcVmX64.Tables.TableTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVm.Bus
open NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.TableTerms

@[expose] public section

abbrev evalW [Labels] (m0 : MachineData) (i : Nat) (f c : EW) := consW m0 i f ++ ewW 168 c

/-- The frame's words after the forms: the constraint dot, the first two forms' values and the
`TABLES` cursor. -/
abbrev formsW [Labels] (m0 : MachineData) (i : Nat) (f c y0 y1 : EW) :=
  evalW m0 i f c ++ ewW 264 y0 ++ ewW 288 y1 ++ saveTab i

structure FormsDone [Labels] (a : NativeRustcVm.Region) (m0 : MachineData) (i : Nat) (acc : Acc)
    (xs : Array EW) (s' : TState) (c y0 y1 y2 : EW) (d : MachineData) : Prop where
  bd : Bd m0 384 N slots (outs m0) 8 d
  fw : FW m0 d (formsW m0 i acc.2.1 c y0 y1)
  last : frameEW m0 d 16 y2
  it : It a m0 i acc.2.2 xs s' d
  r12 : reg d .r12 = off (fb m0) 288
  rbp : reg d .rbp = fR m0 i + 15832#64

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

omit [Host] in
/-- The terms' address of form `j` from RBP past the third form's length. -/
theorem formTerms_eq (m0 : MachineData) (i j : Nat) (hj : j < 2) :
    fR m0 i + 15832#64 + BitVec.ofNat 64 (2 ^ 64 - (15824 - 7912 * j)) =
      off (off (fA m0) (formBufBytes * (3 * i + j))) 8 := by
  unfold fR off
  rw [show formBufBytes = 7912 by decide +kernel, show (15832#64) = BitVec.ofNat 64 15832 from rfl,
    BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.add_assoc,
    ← BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  interval_cases j <;> omega

theorem formArgs {d : MachineData} {ret : BitVec 64} {i j : Nat} (hj : j < 2) {f : FormW}
    {fallback : Sym} (hF : FormBufAt d.dmem (off (fA m0) (formBufBytes * (3 * i + j))) f)
    (hp : (Sym.reg .rbp).eval (E m0 d [(fR m0 i, 23736)] ret) = fR m0 i + 15832#64) :
    ((formLen 1 j).eval (E m0 d [(fR m0 i, 23736)] ret)).toNat = f.size ∧
      (formPtr j fallback).eval (E m0 d [(fR m0 i, 23736)] ret) =
        off (off (fA m0) (formBufBytes * (3 * i + j))) 8 := by
  have hw := formLoad (r := 1) (rest := [(fR m0 i, 23736)]) (ret := ret) rfl hF
  have hclip := formClip_false hF.len_le hw
  refine ⟨?_, ?_⟩
  · simp only [formLen, eval_ite, hclip, Bool.false_eq_true, ↓reduceIte, hw, UInt64.toNat_toBitVec,
      UInt64.toNat_ofNat']
    have hf := hF.len_le
    change f.size ≤ 247 at hf
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [formPtr, eval_ite, hclip, Bool.false_eq_true, ↓reduceIte, eval_add, hp]
    exact formTerms_eq m0 i j hj

theorem formArgs2 {d : MachineData} {ret : BitVec 64} {i : Nat} {f : FormW}
    (hF : FormBufAt d.dmem (off (fA m0) (formBufBytes * (3 * i + 2))) f)
    (hp : (Sym.reg .rbp).eval (E m0 d [(fR m0 i, 23736)] ret) = fR m0 i + 15832#64) :
    ((formLen 1 2).eval (E m0 d [(fR m0 i, 23736)] ret)).toNat = f.size ∧
      formPtr2.eval (E m0 d [(fR m0 i, 23736)] ret) =
        off (off (fA m0) (formBufBytes * (3 * i + 2))) 8 := by
  have hw := formLoad (r := 1) (j := 2) (rest := [(fR m0 i, 23736)]) (ret := ret) rfl hF
  have hclip := formClip_false hF.len_le hw
  have hf := hF.len_le
  change f.size ≤ 247 at hf
  refine ⟨?_, ?_⟩
  · simp only [formLen, eval_ite, hclip, Bool.false_eq_true, ↓reduceIte, hw, UInt64.toNat_toBitVec,
      UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  · have hlt : (SBool.cmp .ult .W64 (.load 1 15824 8) (.lit 248)).eval
        (E m0 d [(fR m0 i, 23736)] ret) = true := by
      rw [eval_ult, show (15824 : Nat) = 7912 * 2 from rfl, hw, UInt64.toNat_toBitVec,
        UInt64.toNat_ofNat']
      change decide (f.size % 2 ^ 64 < 248) = true
      rw [Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_true (by omega)
    simp only [formPtr2, eval_ite, hlt, ↓reduceIte, hp]
    unfold fR off
    rw [show formBufBytes = 7912 by decide +kernel, show (15832#64) = BitVec.ofNat 64 15832 from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega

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
  have hval : ∀ {data : MachineData}, FW m0 data (evalW m0 i acc.2.1 (dotC m0 i xs)) →
      ∀ {ret : BitVec 64}, (Sym.load 0 48 8).eval (E m0 data [(fR m0 i, 23736)] ret) =
        evi m0 i + 736#64 := fun hf ↦
    ld0 (hf (48, .ofBitVec (evi m0 i + 736#64)) (by simp [consW, saveVal]))
  have matchF : ∀ {data : MachineData} {ret : BitVec 64}, Bd m0 384 N slots (outs m0) 8 data →
      reg data .rbp = fR m0 i + 15832#64 →
      Match (E m0 data [(fR m0 i, 23736)] ret) formS data := fun hb hbp ↦
    match_body hb (sizes := [392, 23736]) (aliases := [(.reg .rbp, 1, 15832)]) ⟨rfl, rfl, trivial⟩
      ⟨by change reg _ .rbp = fR m0 i + BitVec.ofInt 64 15832; rw [hbp]; rfl, trivial⟩
  let ra6 := (Host.addrOf (k + b6Offset + b6.length)).toBitVec
  let e6 := E m0 d [(fR m0 i, 23736)] ra6
  have wf6 : e6.WF := wf_form h hi H.bd.fr.kept
  refine exec_then (infix_of b6_in_code (by simp [b6]) hp) exit_b6 wf6 (fun _ _ ↦ rfl)
    (matchF H.bd H.rbp) fun st6 hm6' hpc6 ↦ ?_
  have mid6 : MidOk 384 0 slots S6 = true := by decide +kernel
  obtain ⟨hb6, hs6⟩ := blockL h H.bd wf6 hm6' mid6 (by decide +kernel)
  have it6 := itLocal h hi H.it (hm6'.kept wf6) hs6
  have rg6 : ∀ {r : Reg64} {v : Sym}, S6.reg r = some v → reg st6.data r = v.eval e6 :=
    fun hv ↦ hm6'.regs _ _ hv
  have fw0 : FW m0 d (evalW m0 i acc.2.1 (dotC m0 i xs)) := FW.append H.fw (fw_ew.mpr H.c)
  have fw6 : FW m0 st6.data (evalW m0 i acc.2.1 (dotC m0 i xs)) :=
    fw_block wf6 hm6' (writesIn_of_mid mid6) (L := evalW m0 i acc.2.1 (dotC m0 i xs))
      (offs_of (P := fun o ↦ o + 8 ≤ 392) rfl)
      (by change missO S6 [40, 80, 88, 96, 104, 112, 56, 64, 72, 144, 152, 160, 48, 128, 136, 168, 176, 184] = true; decide +kernel) fw0
  have ar6 := formArgs (j := 0) (by decide) (fallback := .lit 8) (getForm H.bd 0 (by decide))
    (ret := ra6) H.rbp
  have sex6 : reg st6.data .rcx = evi m0 i + 736#64 :=
    (rg6 (r := .rcx) (v := .load 0 48 8) rfl).trans (hval fw0)
  have wid6 : (reg st6.data .r8).toNat = (tb i).width := by
    rw [rg6 (r := .r8) (v := .reg .r13) rfl, eval_reg, H.r13, toNat_bv (by omega)]
  refine eval_call h hev hi (j := 0) (by decide) (env := e6) hpc6 hb6 it6 hxs
    ((rg6 (r := .rdi) (v := .ptr 0 16) rfl).trans (eval_ptr0 16))
    ((rg6 (r := .rsi) (v := formPtr 0 (.lit 8)) rfl).trans ar6.2) (getForm hb6 0 (by decide))
    ((congrArg BitVec.toNat (rg6 (r := .rdx) (v := formLen 1 0) rfl)).trans ar6.1)
    sex6 wid6 (L := evalW m0 i acc.2.1 (dotC m0 i xs))
    (offs_of (P := fun o ↦ 40 ≤ o ∧ o + 8 ≤ 392) rfl) fw6
    fun d6 hb6' fw6' it6' x6 sv6 ↦ ?_
  have p6 : reg d6 .r15 = evi m0 i + 736#64 :=
    (sv6 .r15 rfl).trans ((rg6 (r := .r15) (v := .load 0 48 8) rfl).trans (hval fw0))
  have r6p : reg d6 .r12 = off (fb m0) 16 :=
    (sv6 .r12 rfl).trans ((rg6 (r := .r12) (v := .ptr 0 16) rfl).trans (eval_ptr0 16))
  have r6n : reg d6 .r13 = BitVec.ofNat 64 (tb i).width :=
    (sv6 .r13 rfl).trans ((rg6 (r := .r13) (v := .reg .r13) rfl).trans H.r13)
  have r6t : reg d6 .r14 = BitVec.ofNat 64 (16 + 40 * i) :=
    (sv6 .r14 rfl).trans ((rg6 (r := .r14) (v := .reg .r14) rfl).trans H.r14)
  have r6b : reg d6 .rbp = fR m0 i + 15832#64 :=
    (sv6 .rbp rfl).trans ((rg6 (r := .rbp) (v := .reg .rbp) rfl).trans H.rbp)
  let ra7 := (Host.addrOf (k + b7Offset + b7.length)).toBitVec
  let e7 := E m0 d6 [(fR m0 i, 23736)] ra7
  have wf7 : e7.WF := wf_form h hi hb6'.fr.kept
  refine at_pc (addr_eq (by rw [Nat.add_assoc, b6_next]))
    (exec_then (infix_of b7_in_code (by simp [b7]) hp) exit_b7 wf7 (fun _ _ ↦ rfl)
      (matchF hb6' r6b) fun st7 hm7' hpc7 ↦ ?_)
  have mid7 : MidOk 384 0 slots S7 = true := by decide +kernel
  obtain ⟨hb7, hs7⟩ := blockL h hb6' wf7 hm7' mid7 (by decide +kernel)
  have it7 := itLocal h hi it6' (hm7'.kept wf7) hs7
  have rg7 : ∀ {r : Reg64} {v : Sym}, S7.reg r = some v → reg st7.data r = v.eval e7 :=
    fun hv ↦ hm7'.regs _ _ hv
  have c7 := copyEval (j := 264) (by omega) hm7' x6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have fw7 := FW.append (fw_block wf7 hm7' (writesIn_of_mid mid7)
    (L := evalW m0 i acc.2.1 (dotC m0 i xs)) (offs_of (P := fun o ↦ o + 8 ≤ 392) rfl)
    (by change missO S7 [40, 80, 88, 96, 104, 112, 56, 64, 72, 144, 152, 160, 48, 128, 136, 168, 176, 184] = true; decide +kernel) fw6') c7
  have ar7 := formArgs (j := 1) (by decide) (fallback := .reg .rbx) (getForm hb6' 1 (by decide))
    (ret := ra7) r6b
  refine eval_call h hev hi (j := 1) (by decide) (env := e7) hpc7 hb7 it7 hxs
    ((rg7 (r := .rdi) (v := .reg .r12) rfl).trans r6p)
    ((rg7 (r := .rsi) (v := formPtr 1 (.reg .rbx)) rfl).trans ar7.2)
    (getForm hb7 1 (by decide))
    ((congrArg BitVec.toNat (rg7 (r := .rdx) (v := formLen 1 1) rfl)).trans ar7.1)
    ((rg7 (r := .rcx) (v := .reg .r15) rfl).trans p6) (by
      rw [rg7 (r := .r8) (v := .reg .r13) rfl, eval_reg, r6n, toNat_bv (by omega)])
    (L := evalW m0 i acc.2.1 (dotC m0 i xs) ++
      ewW 264 ((forms.getD i #[]).getD 0 #[] |>.evaluate xs)) (offs_of (P := fun o ↦ 40 ≤ o ∧ o + 8 ≤ 392) rfl) fw7
    fun d7 hb7' fw7' it7' x7 sv7 ↦ ?_
  have p7 : reg d7 .r15 = evi m0 i + 736#64 :=
    (sv7 .r15 rfl).trans ((rg7 (r := .r15) (v := .reg .r15) rfl).trans p6)
  have r7x : reg d7 .rbx = off (fb m0) 16 :=
    (sv7 .rbx rfl).trans ((rg7 (r := .rbx) (v := .reg .r12) rfl).trans r6p)
  have r7n : reg d7 .r13 = BitVec.ofNat 64 (tb i).width :=
    (sv7 .r13 rfl).trans ((rg7 (r := .r13) (v := .reg .r13) rfl).trans r6n)
  have r7t : reg d7 .r14 = BitVec.ofNat 64 (16 + 40 * i) :=
    (sv7 .r14 rfl).trans ((rg7 (r := .r14) (v := .reg .r14) rfl).trans r6t)
  have r7b : reg d7 .rbp = fR m0 i + 15832#64 :=
    (sv7 .rbp rfl).trans ((rg7 (r := .rbp) (v := .reg .rbp) rfl).trans r6b)
  let ra8 := (Host.addrOf (k + b8Offset + b8.length)).toBitVec
  let e8 := E m0 d7 [(fR m0 i, 23736)] ra8
  have wf8 : e8.WF := wf_form h hi hb7'.fr.kept
  refine at_pc (addr_eq (by rw [Nat.add_assoc, b7_next]))
    (exec_then (infix_of b8_in_code (by simp [b8]) hp) exit_b8 wf8 (fun _ _ ↦ rfl)
      (matchF hb7' r7b) fun st8 hm8' hpc8 ↦ ?_)
  have mid8 : MidOk 384 0 slots S8 = true := by decide +kernel
  obtain ⟨hb8, hs8⟩ := blockL h hb7' wf8 hm8' mid8 (by decide +kernel)
  have it8 := itLocal h hi it7' (hm8'.kept wf8) hs8
  have rg8 : ∀ {r : Reg64} {v : Sym}, S8.reg r = some v → reg st8.data r = v.eval e8 :=
    fun hv ↦ hm8'.regs _ _ hv
  have c8 := copyEval (j := 288) (by omega) hm8' x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have t8 : FW m0 st8.data (saveTab i) :=
    fw_wrote hm8' (by omega) (show WordW 0 120 (.reg .r14) S8 by decide +kernel) r7t
  have fw8 : FW m0 st8.data (formsW m0 i acc.2.1 (dotC m0 i xs)
      ((forms.getD i #[]).getD 0 #[] |>.evaluate xs)
      ((forms.getD i #[]).getD 1 #[] |>.evaluate xs)) :=
    FW.append (FW.append (fw_block wf8 hm8' (writesIn_of_mid mid8)
      (L := evalW m0 i acc.2.1 (dotC m0 i xs) ++
        ewW 264 ((forms.getD i #[]).getD 0 #[] |>.evaluate xs)) (offs_of (P := fun o ↦ o + 8 ≤ 392) rfl)
      (by change missO S8 [40, 80, 88, 96, 104, 112, 56, 64, 72, 144, 152, 160, 48, 128, 136, 168, 176, 184, 264, 272, 280] = true; decide +kernel) fw7') c8) t8
  have ar8 := formArgs2 (getForm hb7' 2 (by decide)) (ret := ra8) r7b
  refine eval_call h hev hi (j := 2) (by decide) (env := e8) hpc8 hb8 it8 hxs
    ((rg8 (r := .rdi) (v := .reg .rbx) rfl).trans r7x)
    ((rg8 (r := .rsi) (v := formPtr2) rfl).trans ar8.2)
    (getForm hb8 2 (by decide))
    ((congrArg BitVec.toNat (rg8 (r := .rdx) (v := formLen 1 2) rfl)).trans ar8.1)
    ((rg8 (r := .rcx) (v := .reg .r15) rfl).trans p7) (by
      rw [rg8 (r := .r8) (v := .reg .r13) rfl, eval_reg, r7n, toNat_bv (by omega)])
    (L := formsW m0 i acc.2.1 (dotC m0 i xs)
      ((forms.getD i #[]).getD 0 #[] |>.evaluate xs)
      ((forms.getD i #[]).getD 1 #[] |>.evaluate xs)) (offs_of (P := fun o ↦ 40 ≤ o ∧ o + 8 ≤ 392) rfl) fw8
    fun d8 hb8' fw8' it8' x8 sv8 ↦ ?_
  refine at_pc (addr_eq (by rw [Nat.add_assoc, b8_next])) (cont d8 ⟨hb8', fw8', x8, it8', ?_, ?_⟩)
  · exact (sv8 .r12 rfl).trans ((rg8 (r := .r12) (v := .ptr 0 288) rfl).trans (eval_ptr0 288))
  · exact (sv8 .rbp rfl).trans ((rg8 (r := .rbp) (v := .reg .rbp) rfl).trans r7b)

end

end NativeRustcVmX64.Tables.TableTerms
