module

public import NativeRustcVmX64.Tables.TableTerms.Mid
public import Bridge.NativeRustcVmX64.Code.Vm.Evaluate.Names

/-! # The evaluations, the forms and the evaluation ABI, shared by all three calls -/

namespace NativeRustcVmX64.Tables.TableTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVm.Bus
open NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck
open NativeRustcVm (EWAt EWsAt ewsOf wordOf)
open NativeRustcVm.Tables.TableTerms

public section

variable [Labels] {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat}
  {forms : Array (Array FormW)} {m0 : MachineData}

/-- Table `i`'s form `j`: its `FormBuf` in a body. -/
theorem form_at (h : TableTermsPre a s heights forms m0) {o : Nat} {d : MachineData}
    (hb : Bd m0 272 N slots (outs m0) o d) {i j : Nat} (hi : i < forms.size)
    (hj : j < forms[i].size) :
    FormBufAt d.dmem (off (fA m0) (formBufBytes * (3 * i + j))) forms[i][j] :=
  FormBufAt.of_same ((Pre.fms h).forms i hi j hj) ((same_readIn h hb (Pre.fs h)).sub (by
    have h1 : forms.size = 6 := (Pre.fms h).size.trans NativeVm.Math.Tables.tablesW_size
    have h2 := (Pre.fms h).row_size i hi
    rw [show formsBytes = lit% busPointOff by decide +kernel]
    rw [show formBufBytes = lit% formBufBytes by decide +kernel]
    omega))

omit [Labels] in
theorem slice_values {i : Nat}
    {o : Array (Array EW × Array EW)} {xs : Array EW} {s' : TState} {d : MachineData}
    (H : It a m0 i o xs s' d) {n : BitVec 64} (hn : n.toNat = (tb i).width)
    (hx : xs.size = (tb i).width) : slice d (evi m0 i + 736#64) n = xs := by
  apply slice_repr (hn.trans hx.symm)
  rw [← show evi m0 i + 728#64 + 8#64 = evi m0 i + 736#64 from NativeRustcVm.addr_add_add _ 728 8]
  exact H.vals.2.2

/-- The current evaluation payload is a readable slice and lies off the callee stack. -/
theorem valuesReadable (h : TableTermsPre a s heights forms m0) {i : Nat} (hi : i < 6)
    {d : MachineData} (hb : Bd m0 272 N slots (outs m0) 0 d) {Nc : Nat} (hc : 272 + Nc ≤ N) :
    Readable d (evi m0 i + 736#64) (24 * (tb i).width) ∧
      OffStack d (evi m0 i + 736#64) (24 * (tb i).width) Nc := by
  have hs : 736 + 24 * (tb i).width ≤ lit% tableEvalBytes := by have := width_le hi; omega
  have e := outOk_sub (evi_out h hi) hs
  exact readSlice h hb hc ⟨e.1, e.2.1⟩ e.2.2.2.2.1

theorem forms_size (h : TableTermsPre a s heights forms m0) : forms.size = 6 := (Pre.fms h).size.trans (NativeVm.Math.Tables.tablesW_size)

theorem forms_row (h : TableTermsPre a s heights forms m0) {i : Nat} (hi : i < forms.size) :
    forms[i].size = 3 := (Pre.fms h).row_size i hi


omit [Labels] in
/-- The selected form starts at byte `21672 * j` of its row's three forms. -/
theorem formAddr (m0 : MachineData) (i j : Nat) :
    fR m0 i + BitVec.ofNat 64 (lit% formBufBytes * j) = off (fA m0) (formBufBytes * (3 * i + j)) := by
  unfold fR off
  rw [NativeRustcVm.addr_add_add, show formBufBytes = lit% formBufBytes by decide +kernel]
  congr 2
  omega

/-- The untrusted buffer length is the represented form's length and below rustc's clip. -/
theorem formLoad {d : MachineData} {i j r : Nat} {rest : List (BitVec 64 × Nat)} {ret : BitVec 64}
    {f : FormW} (hb : (E m0 d rest ret).base r = fR m0 i)
    (hF : FormBufAt d.dmem (off (fA m0) (formBufBytes * (3 * i + j))) f) :
    (Sym.load r (lit% formBufBytes * j) 8).eval (E m0 d rest ret) = f.size.toUInt64.toBitVec := by
  change (E m0 d rest ret).load r (lit% formBufBytes * j) 8 = _
  rw [load_eq_wordOf, hb, formAddr]
  change (wordOf d.dmem _).toBitVec = _
  rw [NativeRustcVm.wordOf_of_wordAt hF.len]

@[expose] def formClip (r j : Nat) : SBool := .not (.cmp .ult .W64 (.load r (lit% formBufBytes * j) 8) (.lit 678))

/-- Form `j`'s length, `fallback` past rustc's clip. -/
@[expose] def formLen (r j : Nat) (fallback : Sym) : Sym :=
  .ite (formClip r j) fallback (.load r (lit% formBufBytes * j) 8)

/-- Form `j`'s terms (`j < 2`), from RBX past the third form's length. -/
@[expose] def formPtr (j : Nat) (fallback : Sym) : Sym :=
  .ite (formClip 1 j) fallback (.bin .add .W64 (.reg .rbx) (.lit (2 ^ 64 - (lit% (2 * formBufBytes) - lit% formBufBytes * j))))

/-- The third form's terms, at RBX. -/
@[expose] def formPtr2 : Sym := .ite (.cmp .ult .W64 (.load 1 lit% (2 * formBufBytes) 8) (.lit 678)) (.reg .rbx) (.lit 8)

theorem formClip_false {env : Env} {r j : Nat} {f : FormW} (hf : f.size ≤ formCap)
    (hw : (Sym.load r (lit% formBufBytes * j) 8).eval env = f.size.toUInt64.toBitVec) :
    (formClip r j).eval env = false := by
  unfold formClip
  rw [eval_not, eval_ult, hw, UInt64.toNat_toBitVec, UInt64.toNat_ofNat']
  change (!decide (f.size % 2 ^ 64 < 678)) = false
  have hf' : f.size < 678 := by change f.size ≤ 677 at hf; omega
  rw [Nat.mod_eq_of_lt (by omega), decide_eq_true hf']
  rfl

end

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat}
  {forms : Array (Array FormW)} {m0 : MachineData}

/-- `evaluate` writes its three limbs at the common local result slot. -/
theorem eval_call (h : TableTermsPre a s heights forms m0)
    (hev : ∀ f, Spec (Labels.label NativeRustcVmX64.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f))
    {i j : Nat} (hi : i < 6) (hj : j < 3) {o : Array (Array EW × Array EW)} {xs : Array EW}
    {s' : TState} {st : MachineState} {env : Env} {next : Int64}
    (hpc : st.pc = Labels.label NativeRustcVmX64.Vm.Evaluate.entryLabel ∧ retOf st.data = next)
    (hb : Bd m0 272 N slots (outs m0) 0 st.data) (H : It a m0 i o xs s' st.data)
    (hxs : xs.size = (tb i).width)
    (hrdi : reg st.data .rdi = off (fb m0) 16)
    (hrsi : reg st.data .rsi = off (off (fA m0) (formBufBytes * (3 * i + j))) 8)
    {f : FormW} (hF : FormBufAt st.data.dmem (off (fA m0) (formBufBytes * (3 * i + j))) f)
    (hrdx : (reg st.data .rdx).toNat = f.size)
    (hrcx : reg st.data .rcx = evi m0 i + 736#64)
    (hr8 : (reg st.data .r8).toNat = (tb i).width)
    {L : List (Nat × UInt64)} (hL : ∀ p ∈ L, 8 ≤ p.1 ∧ p.1 + 8 ≤ 280 ∧ (p.1 + 8 ≤ 16 ∨ 40 ≤ p.1))
    (hfw : FW m0 st.data L)
    {R : MachineState → Prop}
    (cont : ∀ d', Bd m0 272 N slots (outs m0) 8 d' → FW m0 d' L → It a m0 i o xs s' d' →
      frameEW m0 d' 16 (f.evaluate xs) →
      (∀ r, calleeSaved r = true → reg d' r = reg st.data r) →
      Eventually (step1 Host.exe) R ⟨d', next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hc : 272 + evaluateStack ≤ N := by rw [N_eq]; decide
  have hf := hF.len_le
  have hsub : formBufBytes * (3 * i + j) + 8 + termBytes * f.size ≤ formsBytes := by
    change f.size ≤ 677 at hf
    rw [show formsBytes = lit% busPointOff by decide +kernel, show formBufBytes = lit% formBufBytes by decide +kernel,
      show termBytes = 32 by decide +kernel]
    omega
  have hterm := rin_sub (Pre.fs h) hsub
  have hpre : EvaluatePre f st.data := by
    unfold EvaluatePre SliceOk EWArgOk
    rw [hrdi, hrsi, hrdx, hrcx, hr8]
    have ht := readSlice h hb hc hterm.1 hterm.2.1
    have hl := frameSlice h hb hc (j := 16) (l := 24) (by omega) (by omega) (by omega)
    refine ⟨hb.stackOk_at (Pre.stack h) (by omega) (by simpa using hc), rfl, hF.terms,
      ?_, ?_, valuesReadable h hi hb hc, hl.1.1, hl.1.2, hl.2⟩
    · rw [off_off]; exact ht.1
    · rw [off_off]; exact ht.2
  refine call_then (env := env) hpc (hev f) hpre fun d' hpc' hrsp hq ↦ ?_
  unfold EvaluatePost at hq
  rw [hrdi, hrcx, slice_values H hr8 hxs] at hq
  obtain ⟨q0, q1, q2⟩ := hq
  exact at_pc hpc' (cont d'.data (callL h hb hc q2 hrsp (by omega) q1)
    (fw_callL h hb hc (by omega) q1 hL hfw)
    (itLocal h hi H q2.2 (localSame h hb hc (by omega) q1)) q0 q2.1)

end

end NativeRustcVmX64.Tables.TableTerms
