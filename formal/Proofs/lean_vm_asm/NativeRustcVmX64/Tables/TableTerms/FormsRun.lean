module

public import NativeRustcVmX64.Tables.TableTerms.Forms
public import Bridge.NativeRustcVmX64.Code.Vm.Evaluate.Names

/-! # The three form calls and their result slots -/

namespace NativeRustcVmX64.Tables.TableTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVm.Bus
open NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.TableTerms
open NativeRustcVm.Tables.TableTerms

@[expose] public section

/-- The forms' pointer, saved before the third form. -/
def fptW (m0 : MachineData) (i : Nat) : List (Nat × UInt64) :=
  [(88, .ofBitVec (fR m0 i + (BitVec.ofNat 64 lit% (2 * formBufBytes + 8))))]

/-- The frame's words after the forms: the first two forms' values and the forms' pointer. -/
abbrev formsW [Labels] (m0 : MachineData) (i : Nat) (f y0 y1 : EW) :=
  loopW m0 i f ++ ewW 152 y0 ++ ewW 176 y1 ++ fptW m0 i

structure FormsDone [Labels] (a : NativeRustcVm.Region) (m0 : MachineData) (i : Nat) (acc : Acc)
    (xs : Array EW) (s' : TState) (y0 y1 y2 : EW) (d : MachineData) : Prop where
  bd : Bd m0 272 N slots (outs m0) 8 d
  fw : FW m0 d (formsW m0 i acc.1 y0 y1)
  last : frameEW m0 d 16 y2
  it : It a m0 i acc.2 xs s' d
  r12 : reg d .r12 = off (fb m0) 16
  rbx : reg d .rbx = off (fb m0) 176
  r13 : reg d .r13 = evi m0 i

end

public section

variable [Host] {k : Nat} {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState}
  {heights : Array Nat} {forms : Array (Array FormW)}

theorem copyEval {d d' : MachineData} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64} {Sy : SState}
    {j : Nat} (hj : j + 24 ≤ 280) (hm : Match (E m0 d rest ret) Sy d') {x : EW}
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
/-- The terms' address of form `j` from RBX past the third form's length. -/
theorem formTerms_eq (m0 : MachineData) (i j : Nat) (hj : j < 2) :
    fR m0 i + (BitVec.ofNat 64 lit% (2 * formBufBytes + 8)) + BitVec.ofNat 64 (2 ^ 64 - (lit% (2 * formBufBytes) - lit% formBufBytes * j)) =
      off (off (fA m0) (formBufBytes * (3 * i + j))) 8 := by
  unfold fR off
  rw [show formBufBytes = lit% formBufBytes by decide +kernel, show ((BitVec.ofNat 64 lit% (2 * formBufBytes + 8))) = BitVec.ofNat 64 lit% (2 * formBufBytes + 8) from rfl,
    BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.add_assoc,
    ← BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  interval_cases j <;> omega

theorem formArgs {d : MachineData} {ret : BitVec 64} {i j : Nat} (hj : j < 2) {f : FormW}
    {fallback lfb : Sym} (hF : FormBufAt d.dmem (off (fA m0) (formBufBytes * (3 * i + j))) f)
    (hp : (Sym.reg .rbx).eval (E m0 d [(fR m0 i, lit% (3 * formBufBytes))] ret) = fR m0 i + (BitVec.ofNat 64 lit% (2 * formBufBytes + 8))) :
    ((formLen 1 j lfb).eval (E m0 d [(fR m0 i, lit% (3 * formBufBytes))] ret)).toNat = f.size ∧
      (formPtr j fallback).eval (E m0 d [(fR m0 i, lit% (3 * formBufBytes))] ret) =
        off (off (fA m0) (formBufBytes * (3 * i + j))) 8 := by
  have hw := formLoad (r := 1) (rest := [(fR m0 i, lit% (3 * formBufBytes))]) (ret := ret) rfl hF
  have hclip := formClip_false hF.len_le hw
  refine ⟨?_, ?_⟩
  · simp only [formLen, eval_ite, hclip, Bool.false_eq_true, ↓reduceIte, hw, UInt64.toNat_toBitVec,
      UInt64.toNat_ofNat']
    have hf := hF.len_le
    change f.size ≤ 677 at hf
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [formPtr, eval_ite, hclip, Bool.false_eq_true, ↓reduceIte, eval_add, hp]
    exact formTerms_eq m0 i j hj

theorem formArgs2 {d : MachineData} {ret : BitVec 64} {i : Nat} {f : FormW} {lfb : Sym}
    (hF : FormBufAt d.dmem (off (fA m0) (formBufBytes * (3 * i + 2))) f)
    (hp : (Sym.reg .rbx).eval (E m0 d [(fR m0 i, lit% (3 * formBufBytes))] ret) = fR m0 i + (BitVec.ofNat 64 lit% (2 * formBufBytes + 8))) :
    ((formLen 1 2 lfb).eval (E m0 d [(fR m0 i, lit% (3 * formBufBytes))] ret)).toNat = f.size ∧
      formPtr2.eval (E m0 d [(fR m0 i, lit% (3 * formBufBytes))] ret) =
        off (off (fA m0) (formBufBytes * (3 * i + 2))) 8 := by
  have hw := formLoad (r := 1) (j := 2) (rest := [(fR m0 i, lit% (3 * formBufBytes))]) (ret := ret) rfl hF
  have hclip := formClip_false hF.len_le hw
  have hf := hF.len_le
  change f.size ≤ 677 at hf
  refine ⟨?_, ?_⟩
  · simp only [formLen, eval_ite, hclip, Bool.false_eq_true, ↓reduceIte, hw, UInt64.toNat_toBitVec,
      UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  · have hlt : (SBool.cmp .ult .W64 (.load 1 lit% (2 * formBufBytes) 8) (.lit 678)).eval
        (E m0 d [(fR m0 i, lit% (3 * formBufBytes))] ret) = true := by
      rw [eval_ult, show (lit% (2 * formBufBytes) : Nat) = lit% formBufBytes * 2 from rfl, hw, UInt64.toNat_toBitVec,
        UInt64.toNat_ofNat']
      change decide (f.size % 2 ^ 64 < 678) = true
      rw [Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_true (by omega)
    simp only [formPtr2, eval_ite, hlt, ↓reduceIte, hp]
    unfold fR off
    rw [show formBufBytes = lit% formBufBytes by decide +kernel, show ((BitVec.ofNat 64 lit% (2 * formBufBytes + 8))) = BitVec.ofNat 64 lit% (2 * formBufBytes + 8) from rfl,
      BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega

/-- The three form calls: table `i`'s forms evaluated at its evaluations, the first two values
copied into the frame, the third the call's result. -/
theorem eval_forms (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hev : ∀ f, Spec (Labels.label NativeRustcVmX64.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f))
    {i : Nat} (hi : i < 6) {acc : Acc} {si : TState} {xs : Array EW} {s' : TState} {d : MachineData}
    (H : Rd a s heights forms m0 i acc si xs s' d)
    {Q : MachineState → Prop}
    (cont : ∀ d', FormsDone a m0 i acc xs s'
      ((forms.getD i #[]).getD 0 #[] |>.evaluate xs)
      ((forms.getD i #[]).getD 1 #[] |>.evaluate xs)
      ((forms.getD i #[]).getD 2 #[] |>.evaluate xs) d' →
      Eventually (step1 Host.exe) Q ⟨d', Host.addrOf (k + b7Offset)⟩) :
    Eventually (step1 Host.exe) Q ⟨d, Host.addrOf (k + b4Offset)⟩ := by
  have hi' : i < forms.size := by rw [forms_size h]; exact hi
  have hxs : xs.size = (tb i).width := NativeRustcVm.Sumcheck.readScalars_size H.rs
  have getForm : ∀ {data : MachineData} {o : Nat}, Bd m0 272 N slots (outs m0) o data →
      ∀ j, j < 3 → FormBufAt data.dmem (off (fA m0) (formBufBytes * (3 * i + j)))
        ((forms.getD i #[]).getD j #[]) := by
    intro data o hb j hj
    rw [NativeVm.Math.Tables.getD_eq_getElem' _ _ hi',
      NativeVm.Math.Tables.getD_eq_getElem' _ _ (by rw [forms_row h hi']; omega)]
    exact form_at h hb hi' (by rw [forms_row h hi']; omega)
  have hw := width_le hi
  have matchF : ∀ {data : MachineData} {ret : BitVec 64}, Bd m0 272 N slots (outs m0) 8 data →
      reg data .rbx = fR m0 i + (BitVec.ofNat 64 lit% (2 * formBufBytes + 8)) →
      Match (E m0 data [(fR m0 i, lit% (3 * formBufBytes))] ret) formS data := fun hb hbx ↦
    match_body hb (sizes := [280, lit% (3 * formBufBytes)]) (aliases := [(.reg .rbx, 1, lit% (2 * formBufBytes + 8))]) ⟨rfl, rfl, trivial⟩
      ⟨by change reg _ .rbx = fR m0 i + BitVec.ofInt 64 lit% (2 * formBufBytes + 8); rw [hbx]; rfl, trivial⟩
  have wid : ∀ {x : BitVec 64}, x = BitVec.ofNat 64 (tb i).width → x.toNat = (tb i).width :=
    fun hx ↦ by rw [hx, toNat_bv (by omega)]
  -- `b4`: the first form.
  let ra4 := (Host.addrOf (k + b4Offset + b4.length)).toBitVec
  let e4 := E m0 d [(fR m0 i, lit% (3 * formBufBytes))] ra4
  have wf4 : e4.WF := wf_form h hi H.bd.fr.kept
  refine exec_then (infix_of b4_in_code (by simp [b4]) hp) exit_b4 wf4 (fun _ _ ↦ rfl)
    (matchF H.bd H.rbx) fun st4 hm4' hpc4 ↦ ?_
  have mid4 : MidOk 272 0 slots S4 = true := by decide +kernel
  obtain ⟨hb4, hs4⟩ := blockL h H.bd wf4 hm4' mid4 (by decide +kernel)
  have it4 := itLocal h hi H.it (hm4'.kept wf4) hs4
  have rg4 : ∀ {r : Reg64} {v : Sym}, S4.reg r = some v → reg st4.data r = v.eval e4 :=
    fun hv ↦ hm4'.regs _ _ hv
  have fw4 : FW m0 st4.data (loopW m0 i acc.1) :=
    fw_block wf4 hm4' (writesIn_of_mid mid4) (L := loopW m0 i acc.1)
      (offs_of (P := fun o ↦ o + 8 ≤ 280) rfl)
      (by change missO S4 [8, 56, 64, 72, 80, 40, 48, 96, 104, 112, 120] = true; decide +kernel) H.fw
  have ar4 := formArgs (j := 0) (by decide) (fallback := .lit 8) (lfb := .lit 0)
    (getForm H.bd 0 (by decide)) (ret := ra4) H.rbx
  refine eval_call h hev hi (j := 0) (by decide) (env := e4) hpc4 hb4 it4 hxs
    ((rg4 (r := .rdi) (v := .ptr 0 16) rfl).trans (eval_ptr0 16))
    ((rg4 (r := .rsi) (v := formPtr 0 (.lit 8)) rfl).trans ar4.2) (getForm hb4 0 (by decide))
    ((congrArg BitVec.toNat (rg4 (r := .rdx) (v := formLen 1 0 (.lit 0)) rfl)).trans ar4.1)
    ((rg4 (r := .rcx) (v := .reg .r15) rfl).trans H.r15)
    (wid ((rg4 (r := .r8) (v := .reg .rbp) rfl).trans H.rbp)) (L := loopW m0 i acc.1)
    (offs_of (P := fun o ↦ 8 ≤ o ∧ o + 8 ≤ 280 ∧ (o + 8 ≤ 16 ∨ 40 ≤ o)) rfl) fw4
    fun d4 hb4' fw4' it4' x4 sv4 ↦ ?_
  have r4p : reg d4 .r12 = off (fb m0) 16 :=
    (sv4 .r12 rfl).trans ((rg4 (r := .r12) (v := .ptr 0 16) rfl).trans (eval_ptr0 16))
  have r4f : reg d4 .r15 = evi m0 i + 736#64 :=
    (sv4 .r15 rfl).trans ((rg4 (r := .r15) (v := .reg .r15) rfl).trans H.r15)
  have r4n : reg d4 .rbp = BitVec.ofNat 64 (tb i).width :=
    (sv4 .rbp rfl).trans ((rg4 (r := .rbp) (v := .reg .rbp) rfl).trans H.rbp)
  have r4e : reg d4 .r13 = evi m0 i :=
    (sv4 .r13 rfl).trans ((rg4 (r := .r13) (v := .reg .r13) rfl).trans H.r13)
  have r4b : reg d4 .rbx = fR m0 i + (BitVec.ofNat 64 lit% (2 * formBufBytes + 8)) :=
    (sv4 .rbx rfl).trans ((rg4 (r := .rbx) (v := .reg .rbx) rfl).trans H.rbx)
  -- `b5`: the first form's value copied, the second form.
  let ra5 := (Host.addrOf (k + b5Offset + b5.length)).toBitVec
  let e5 := E m0 d4 [(fR m0 i, lit% (3 * formBufBytes))] ra5
  have wf5 : e5.WF := wf_form h hi hb4'.fr.kept
  refine at_pc (addr_eq (by rw [Nat.add_assoc, b4_next]))
    (exec_then (infix_of b5_in_code (by simp [b5]) hp) exit_b5 wf5 (fun _ _ ↦ rfl)
      (matchF hb4' r4b) fun st5 hm5' hpc5 ↦ ?_)
  have mid5 : MidOk 272 0 slots S5 = true := by decide +kernel
  obtain ⟨hb5, hs5⟩ := blockL h hb4' wf5 hm5' mid5 (by decide +kernel)
  have it5 := itLocal h hi it4' (hm5'.kept wf5) hs5
  have rg5 : ∀ {r : Reg64} {v : Sym}, S5.reg r = some v → reg st5.data r = v.eval e5 :=
    fun hv ↦ hm5'.regs _ _ hv
  have c5 := copyEval (j := 152) (by omega) hm5' x4 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have fw5 := FW.append (fw_block wf5 hm5' (writesIn_of_mid mid5)
    (L := loopW m0 i acc.1) (offs_of (P := fun o ↦ o + 8 ≤ 280) rfl)
    (by change missO S5 [8, 56, 64, 72, 80, 40, 48, 96, 104, 112, 120] = true; decide +kernel) fw4')
    c5
  have ar5 := formArgs (j := 1) (by decide) (fallback := .reg .r14) (lfb := .lit 0)
    (getForm hb4' 1 (by decide)) (ret := ra5) r4b
  refine eval_call h hev hi (j := 1) (by decide) (env := e5) hpc5 hb5 it5 hxs
    ((rg5 (r := .rdi) (v := .reg .r12) rfl).trans r4p)
    ((rg5 (r := .rsi) (v := formPtr 1 (.reg .r14)) rfl).trans ar5.2)
    (getForm hb5 1 (by decide))
    ((congrArg BitVec.toNat (rg5 (r := .rdx) (v := formLen 1 1 (.lit 0)) rfl)).trans ar5.1)
    ((rg5 (r := .rcx) (v := .reg .r15) rfl).trans r4f)
    (wid ((rg5 (r := .r8) (v := .reg .rbp) rfl).trans r4n))
    (L := loopW m0 i acc.1 ++ ewW 152 ((forms.getD i #[]).getD 0 #[] |>.evaluate xs))
    (offs_of (P := fun o ↦ 8 ≤ o ∧ o + 8 ≤ 280 ∧ (o + 8 ≤ 16 ∨ 40 ≤ o)) rfl) fw5
    fun d5 hb5' fw5' it5' x5 sv5 ↦ ?_
  have r5p : reg d5 .r12 = off (fb m0) 16 :=
    (sv5 .r12 rfl).trans ((rg5 (r := .r12) (v := .reg .r12) rfl).trans r4p)
  have r5f : reg d5 .r15 = evi m0 i + 736#64 :=
    (sv5 .r15 rfl).trans ((rg5 (r := .r15) (v := .reg .r15) rfl).trans r4f)
  have r5n : reg d5 .rbp = BitVec.ofNat 64 (tb i).width :=
    (sv5 .rbp rfl).trans ((rg5 (r := .rbp) (v := .reg .rbp) rfl).trans r4n)
  have r5e : reg d5 .r13 = evi m0 i :=
    (sv5 .r13 rfl).trans ((rg5 (r := .r13) (v := .reg .r13) rfl).trans r4e)
  have r5b : reg d5 .rbx = fR m0 i + (BitVec.ofNat 64 lit% (2 * formBufBytes + 8)) :=
    (sv5 .rbx rfl).trans ((rg5 (r := .rbx) (v := .reg .rbx) rfl).trans r4b)
  -- `b6`: the second form's value copied, the forms' pointer saved, the third form.
  let ra6 := (Host.addrOf (k + b6Offset + b6.length)).toBitVec
  let e6 := E m0 d5 [(fR m0 i, lit% (3 * formBufBytes))] ra6
  have wf6 : e6.WF := wf_form h hi hb5'.fr.kept
  refine at_pc (addr_eq (by rw [Nat.add_assoc, b5_next]))
    (exec_then (infix_of b6_in_code (by simp [b6]) hp) exit_b6 wf6 (fun _ _ ↦ rfl)
      (matchF hb5' r5b) fun st6 hm6' hpc6 ↦ ?_)
  have mid6 : MidOk 272 0 slots S6 = true := by decide +kernel
  obtain ⟨hb6, hs6⟩ := blockL h hb5' wf6 hm6' mid6 (by decide +kernel)
  have it6 := itLocal h hi it5' (hm6'.kept wf6) hs6
  have rg6 : ∀ {r : Reg64} {v : Sym}, S6.reg r = some v → reg st6.data r = v.eval e6 :=
    fun hv ↦ hm6'.regs _ _ hv
  have c6 := copyEval (j := 176) (by omega) hm6' x5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have t6 : FW m0 st6.data (fptW m0 i) :=
    fw_wrote hm6' (by omega) (show WordW 0 88 (.reg .rbx) S6 by decide +kernel) r5b
  have fw6 : FW m0 st6.data (formsW m0 i acc.1
      ((forms.getD i #[]).getD 0 #[] |>.evaluate xs)
      ((forms.getD i #[]).getD 1 #[] |>.evaluate xs)) :=
    FW.append (FW.append (fw_block wf6 hm6' (writesIn_of_mid mid6)
      (L := loopW m0 i acc.1 ++ ewW 152 ((forms.getD i #[]).getD 0 #[] |>.evaluate xs))
      (offs_of (P := fun o ↦ o + 8 ≤ 280) rfl)
      (by change missO S6 [8, 56, 64, 72, 80, 40, 48, 96, 104, 112, 120, 152, 160, 168] = true
          decide +kernel) fw5') c6) t6
  have ar6 := formArgs2 (lfb := .reg .r14) (getForm hb5' 2 (by decide)) (ret := ra6) r5b
  refine eval_call h hev hi (j := 2) (by decide) (env := e6) hpc6 hb6 it6 hxs
    ((rg6 (r := .rdi) (v := .reg .r12) rfl).trans r5p)
    ((rg6 (r := .rsi) (v := formPtr2) rfl).trans ar6.2)
    (getForm hb6 2 (by decide))
    ((congrArg BitVec.toNat (rg6 (r := .rdx) (v := formLen 1 2 (.reg .r14)) rfl)).trans ar6.1)
    ((rg6 (r := .rcx) (v := .reg .r15) rfl).trans r5f)
    (wid ((rg6 (r := .r8) (v := .reg .rbp) rfl).trans r5n))
    (L := formsW m0 i acc.1
      ((forms.getD i #[]).getD 0 #[] |>.evaluate xs)
      ((forms.getD i #[]).getD 1 #[] |>.evaluate xs))
    (offs_of (P := fun o ↦ 8 ≤ o ∧ o + 8 ≤ 280 ∧ (o + 8 ≤ 16 ∨ 40 ≤ o)) rfl) fw6
    fun d6 hb6' fw6' it6' x6 sv6 ↦ ?_
  refine at_pc (addr_eq (by rw [Nat.add_assoc, b6_next])) (cont d6 ⟨hb6', fw6', x6, it6', ?_, ?_, ?_⟩)
  · exact (sv6 .r12 rfl).trans ((rg6 (r := .r12) (v := .reg .r12) rfl).trans r5p)
  · exact (sv6 .rbx rfl).trans ((rg6 (r := .rbx) (v := .ptr 0 176) rfl).trans (eval_ptr0 176))
  · exact (sv6 .r13 rfl).trans ((rg6 (r := .r13) (v := .reg .r13) rfl).trans r5e)

end

end NativeRustcVmX64.Tables.TableTerms
