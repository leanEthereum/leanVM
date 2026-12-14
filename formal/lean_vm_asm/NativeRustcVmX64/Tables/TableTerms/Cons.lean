module

public import NativeRustcVmX64.Tables.TableTerms.Mid
public import NativeRustcVmX64.Code.Vm.ConstraintsW.Names
public import NativeRustcVmX64.Code.Vm.Dot.Names

/-! # The row constraints and their cursor-indexed dot product -/

namespace NativeRustcVmX64.Tables.TableTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVm.Bus
open NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.TableTerms
open NativeRustcVm (EWAt EWsAt ewsOf Apart wordOf)

@[expose] public section

def cpS : Sym := .ite (.not (.cmp .ult .W64 (.reg .r14) (.lit 3))) (.lit 8)
  (.bin .add .W64 (.load 0 64 8)
    (.bin .mul .W64 (.bin .add .W64 (.reg .r14) (.bin .mul .W64 (.reg .r14) (.lit 2))) (.lit 8)))

def remainS : Sym := .ite (.cmp .ult .W64 (.lit 2) (.reg .r14)) (.lit 0)
  (.bin .sub .W64 (.lit 2) (.reg .r14))

def cpCountS : Sym := .ite (.cmp .ult .W64 (.reg .rbp) remainS) (.reg .rbp) remainS

end

public section

variable [Host] {k : Nat} {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState}
  {heights : Array Nat} {forms : Array (Array FormW)}

theorem eval_cpS {e : Env} {c : Nat} (hc : c ≤ 2) {p : BitVec 64}
    (hr : (Sym.reg .r14).eval e = BitVec.ofNat 64 c) (hp : (Sym.load 0 64 8).eval e = p) :
    cpS.eval e = p + BitVec.ofNat 64 (24 * c) := by
  simp only [cpS, eval_ite, eval_not, eval_ult, eval_add, eval_mul, hr, hp]
  interval_cases c <;> rfl

theorem eval_cpCount {e : Env} {c n : Nat} (hc : c + n ≤ 2)
    (hr : (Sym.reg .r14).eval e = BitVec.ofNat 64 c)
    (hn : (Sym.reg .rbp).eval e = BitVec.ofNat 64 n) :
    cpCountS.eval e = BitVec.ofNat 64 n := by
  have hc' : c ≤ 2 := by omega
  have hn' : n ≤ 2 := by omega
  have hs : (Sym.bin .sub .W64 (.lit 2) (.reg .r14)).eval e = 2#64 - BitVec.ofNat 64 c := by
    change 2#64 - (Sym.reg .r14).eval e = _
    rw [hr]
  simp only [cpCountS, remainS, eval_ite, eval_ult, hr, hn, hs]
  interval_cases c <;> interval_cases n <;> first | omega | rfl

omit [Host] in
theorem slice_values {i : Nat}
    {o : Array (Array EW × Array EW)} {xs : Array EW} {s' : TState} {d : MachineData}
    (H : It a m0 i o xs s' d) {n : BitVec 64} (hn : n.toNat = (tb i).width)
    (hx : xs.size = (tb i).width) : slice d (evi m0 i + 736#64) n = xs := by
  apply slice_repr (hn.trans hx.symm)
  rw [← show evi m0 i + 728#64 + 8#64 = evi m0 i + 736#64 from NativeRustcVm.addr_add_add _ 728 8]
  exact H.vals.2.2

/-- The current evaluation payload is a readable slice and lies off the callee stack. -/
theorem valuesReadable (h : TableTermsPre a s heights forms m0) {i : Nat} (hi : i < 6)
    {d : MachineData} (hb : Bd m0 384 N slots (outs m0) 0 d) {Nc : Nat} (hc : 384 + Nc ≤ N) :
    Readable d (evi m0 i + 736#64) (24 * (tb i).width) ∧
      OffStack d (evi m0 i + 736#64) (24 * (tb i).width) Nc := by
  have hs : 736 + 24 * (tb i).width ≤ 3808 := by have := width_le hi; omega
  have e := outOk_sub (evi_out h hi) hs
  exact readSlice h hb hc ⟨e.1, e.2.1⟩ e.2.2.2.2.1

/-- The single fixed-array lookup, then the dot of the full constraint slice. -/
theorem cons_step (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hcw : Spec (Labels.label NativeRustcVmX64.Vm.ConstraintsW.entryLabel) ConstraintsWPre ConstraintsWPost)
    (hdot : Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost)
    {i : Nat} (hi : i < 6) {acc : Acc} {si s' : TState} {xs : Array EW} {d : MachineData}
    (H : Rd a s heights forms m0 i acc si xs s' d)
    (cont : ∀ d', Cm a m0 i acc xs s' d' →
      Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨d', Host.addrOf (k + b6Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨d, Host.addrOf (k + b4Offset)⟩ := by
  have hS := Pre.stack h
  have hcl := cursor_le hi
  have hwl := width_le hi
  have hxs := NativeRustcVm.Sumcheck.readScalars_size H.rs
  let tab := T + BitVec.ofNat 64 (40 * i)
  let ra4 := (Host.addrOf (k + b4Offset + b4.length)).toBitVec
  let e4 := E m0 d [(tab, 40)] ra4
  have hwf4 : e4.WF := wf_tab h hi H.bd.fr.kept
  have hm4 : Match e4 tabS d := match_body H.bd ⟨rfl, rfl, trivial⟩ ⟨alias_tab H.r15, trivial⟩
  refine exec_then (infix_of b4_in_code (by simp [b4]) hp) exit_b4 hwf4 (fun _ _ ↦ rfl) hm4
    fun st4 hm4' hpc4 ↦ ?_
  have m4 : MidOk 384 0 slots S4 = true := by decide +kernel
  obtain ⟨hb4, hs4⟩ := blockL h H.bd hwf4 hm4' m4 (by decide +kernel)
  have it4 := itLocal h hi H.it (hm4'.kept hwf4) hs4
  have rg4 : ∀ {r : Reg64} {v : Sym}, S4.reg r = some v → reg st4.data r = v.eval e4 :=
    fun hv ↦ hm4'.regs _ _ hv
  have e4op : (reg st4.data .rdi).toNat = (tb i).opcode := by
    rw [rg4 (r := .rdi) (v := .load 1 0 8) rfl]
    change (e4.load 1 0 8).toNat = _
    rw [load_eq_wordOf, UInt64.toNat_toBitVec]
    change (wordOf d.dmem (tab + BitVec.ofNat 64 (8 * 0))).toNat = _
    rw [tw_get h H.bd hi (o := 0) (by decide), Nat.add_zero, tw_opcode hi]
  have e4w : (reg st4.data .rdx).toNat = (tb i).width := by
    rw [rg4 (r := .rdx) (v := .reg .r13) rfl, eval_reg, H.r13, toNat_bv (by omega)]
  have e4x : reg st4.data .rsi = evi m0 i + 736#64 :=
    (rg4 (r := .rsi) (v := .reg .rbp) rfl).trans H.rbp
  have e4l : reg st4.data .rcx = off (fb m0) 216 :=
    (rg4 (r := .rcx) (v := .ptr 0 216) rfl).trans (eval_ptr0 216)
  have e4nb : reg st4.data .rbp = BitVec.ofNat 64 (tb i).nConstraints := by
    rw [rg4 (r := .rbp) (v := .load 1 16 8) rfl]
    change e4.load 1 16 8 = _
    rw [load_eq_wordOf]
    apply BitVec.eq_of_toNat_eq
    change (wordOf d.dmem (tab + BitVec.ofNat 64 (8 * 2))).toBitVec.toNat = _
    rw [tw_get h H.bd hi (o := 2) (by decide), UInt64.toNat_toBitVec, tw_nc hi, toNat_bv (by omega)]
  have fw4 : FW m0 st4.data (loopW m0 i acc.2.1 ++ saveTab m0 i) := by
    apply FW.append (fw_block hwf4 hm4' (writesIn_of_mid m4)
      (fun p hp ↦ (loopW_le m0 i acc.2.1 p hp).2) (by change missO S4 [40, 64, 72, 80, 88, 96, 48, 56, 144, 152, 160] = true; decide +kernel) H.fw)
    intro p hp
    simp only [saveTab, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact wroteW hm4' (by omega) (show WordW 0 104 (.reg .r15) S4 by decide +kernel) H.r15
    · exact wroteW hm4' (by omega) (show WordW 0 128 (.reg .rbp) S4 by decide +kernel) H.rbp
  have hc4 : 384 + constraintsWStack ≤ N := by rw [N_eq]; decide
  have pre4 : ConstraintsWPre st4.data := by
    unfold ConstraintsWPre SliceOk
    rw [e4x, e4w, e4l]
    exact ⟨hb4.stackOk_at hS (by omega) (by simpa using hc4), valuesReadable h hi hb4 hc4,
      frameSlice h hb4 hc4 (j := 216) (l := 48) (by omega) (by omega) (by omega)⟩
  simp only [PcOk] at hpc4
  refine call_then (env := e4) hpc4 hcw pre4 fun d4 hpc4' hrsp4 post4 ↦ ?_
  unfold ConstraintsWPost at post4
  rw [e4op, e4l, e4x, slice_values it4 e4w hxs] at post4
  obtain ⟨q4n, q4xs, q4mem, q4sv⟩ := post4
  have hb4' := callL h hb4 hc4 q4sv hrsp4 (by omega) q4mem
  have it4' := itLocal h hi it4 q4sv.2 (localSame h hb4 hc4 (by omega) q4mem)
  have fw4' := fw_callL h hb4 hc4 (by omega) q4mem (L := loopW m0 i acc.2.1 ++ saveTab m0 i)
    (by simp [loopW, baseW, cws, walks, ewW, saveTab]) fw4
  let ra5 := (Host.addrOf (k + b5Offset + b5.length)).toBitVec
  let e5 := E m0 d4.data [] ra5
  have hwf5 : e5.WF := wf_nil h hb4'.fr.kept
  have hm5 : Match e5 sF d4.data := match_body hb4' ⟨rfl, trivial⟩ trivial
  refine at_pc (hpc4'.trans (addr_eq (by rw [Nat.add_assoc, b4_next])))
    (exec_then (infix_of b5_in_code (by simp [b5]) hp) exit_b5 hwf5 (fun _ _ ↦ rfl) hm5
      fun st5 hm5' hpc5 ↦ ?_)
  have m5 : MidOk 384 0 slots S5 = true := by decide +kernel
  obtain ⟨hb5, hs5⟩ := blockL h hb4' hwf5 hm5' m5 (by decide +kernel)
  have it5 := itLocal h hi it4' (hm5'.kept hwf5) hs5
  have rg5 : ∀ {r : Reg64} {v : Sym}, S5.reg r = some v → reg st5.data r = v.eval e5 :=
    fun hv ↦ hm5'.regs _ _ hv
  have e5c : (Sym.reg .r14).eval e5 = BitVec.ofNat 64 (cursorAt i) := by
    rw [eval_reg, saved_reg q4sv .r14 rfl, rg4 (r := .r14) (v := .reg .r14) rfl]; exact H.r14
  have e5n : (Sym.reg .rbp).eval e5 = BitVec.ofNat 64 (tb i).nConstraints :=
    (saved_reg q4sv .rbp rfl).trans e4nb
  have e5cp : reg st5.data .rsi = reg m0 .rdx + BitVec.ofNat 64 (24 * cursorAt i) :=
    (rg5 (r := .rsi) (v := cpS) rfl).trans (eval_cpS (by omega) e5c
      (ld0 (fw4' (64, .ofBitVec (reg m0 .rdx)) (by simp [loopW, baseW, cws]))))
  have e5nc : (reg st5.data .rdx).toNat = (tb i).nConstraints := by
    rw [rg5 (r := .rdx) (v := cpCountS) rfl, eval_cpCount hcl e5c e5n, toNat_bv (by omega)]
  have e5l : reg st5.data .rcx = off (fb m0) 216 := by
    rw [rg5 (r := .rcx) (v := .reg .r15) rfl, eval_reg, saved_reg q4sv .r15 rfl,
      rg4 (r := .r15) (v := .ptr 0 216) rfl]
    exact eval_ptr0 216
  have e5len : (reg st5.data .r8).toNat = (constraintsW (tb i).opcode xs).size :=
    (congrArg BitVec.toNat (rg5 (r := .r8) (v := .reg .rax) rfl)).trans q4n
  have e5res : reg st5.data .rdi = off (fb m0) 168 :=
    (rg5 (r := .rdi) (v := .ptr 0 168) rfl).trans (eval_ptr0 168)
  have hcons : EWsAt st5.data.dmem (off (fb m0) 216) (constraintsW (tb i).opcode xs).toList := by
    have hl : ((constraintsW (tb i).opcode xs).toList.flatMap NativeRustcVm.ewBytes).length ≤ 48 := by
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList]
      have := constraintsW_size (tb i).opcode xs; omega
    exact keepR hwf5 hm5' (writesIn_of_mid m5) (by omega)
      (missR_sub (by decide +kernel : missR S5 216 264 = true) (by omega)) q4xs
  have fw5 : FW m0 st5.data (consW m0 i acc.2.1) := by
    apply FW.append (fw_block hwf5 hm5' (writesIn_of_mid m5)
      (by simp [loopW, baseW, cws, walks, ewW, saveTab]) (by change missO S5 [40, 64, 72, 80, 88, 96, 48, 56, 144, 152, 160, 104, 128] = true; decide +kernel) fw4')
    intro p hp
    simp only [saveCounts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact wroteW hm5' (by omega) (show WordW 0 112 (.reg .rbp) S5 by decide +kernel) e5n
    · exact wroteW hm5' (by omega) (show WordW 0 120 (.reg .r14) S5 by decide +kernel) e5c
  have hc5 : 384 + dotStack ≤ N := by rw [N_eq]; decide
  have hcp := rin_sub (Pre.cp h) (o := 24 * cursorAt i) (k := 24 * (tb i).nConstraints) (by omega)
  have hnc := constraintsW_size (tb i).opcode xs
  have hframe : NativeRustcVm.NoWrap (fb m0) 392 := frame_noWrap (F := 384) hS (by rw [N_eq]; omega)
  have pre5 : DotPre st5.data := by
    unfold DotPre SliceOk EWResultOk EWResultApart
    rw [e5cp, e5nc, e5l, e5len, e5res]
    refine ⟨hb5.stackOk_at hS (by omega) (by simpa using hc5), readSlice h hb5 hc5 hcp.1 hcp.2.1,
      frameSlice h hb5 hc5 (by omega) (by omega) (by omega),
      frameSlice h hb5 hc5 (by omega) (by omega) (by omega), ?_, ?_⟩
    · exact apart_sub hframe (frame_ap h hcp.2.1) (by omega)
    · left
      rw [toNat_off (by have := hframe; unfold NativeRustcVm.NoWrap at this; omega),
        toNat_off (by have := hframe; unfold NativeRustcVm.NoWrap at this; omega)]
      omega
  have s5cp : slice st5.data (reg st5.data .rsi) (reg st5.data .rdx) =
      (cpw m0).extract (cursorAt i) (cursorAt i + (tb i).nConstraints) := by
    rw [e5cp, slice_same (by rw [e5nc]; exact same_readIn h hb5 hcp)]
    unfold slice cpw arrE
    apply Array.ext'
    rw [List.toList_toArray, Array.toList_extract, List.toList_toArray, List.extract_eq_take_drop,
      e5nc, ewsOf_sub _ _ hcl]
    congr 1
    omega
  simp only [PcOk] at hpc5
  refine call_then (env := e5) hpc5 hdot pre5 fun d5 hpc5' hrsp5 post5 ↦ ?_
  unfold DotPost at post5
  rw [e5res, s5cp, e5l, slice_repr e5len hcons] at post5
  obtain ⟨q5x, q5mem, q5sv⟩ := post5
  have hb5' := callL h hb5 hc5 q5sv hrsp5 (by omega) q5mem
  have fw5' := fw_callL h hb5 hc5 (by omega) q5mem (L := consW m0 i acc.2.1)
    (by simp [consW, loopW, baseW, cws, walks, ewW, saveCounts, saveTab]) fw5
  have it5' := itLocal h hi it5 q5sv.2 (localSame h hb5 hc5 (by omega) q5mem)
  refine at_pc (hpc5'.trans (addr_eq (by rw [Nat.add_assoc, b5_next])))
    (cont d5.data ⟨hb5', fw5', it5', q5x, ?_, ?_, ?_⟩)
  · rw [saved_reg q5sv .rbx rfl, rg5 (r := .rbx) (v := .reg .rbx) rfl, eval_reg, saved_reg q4sv .rbx rfl,
      rg4 (r := .rbx) (v := .reg .rbx) rfl]; exact H.rbx
  · rw [saved_reg q5sv .r12 rfl, rg5 (r := .r12) (v := .reg .r12) rfl, eval_reg, saved_reg q4sv .r12 rfl,
      rg4 (r := .r12) (v := .reg .r12) rfl]; exact H.r12
  · rw [saved_reg q5sv .r13 rfl, rg5 (r := .r13) (v := .reg .r13) rfl, eval_reg, saved_reg q4sv .r13 rfl,
      rg4 (r := .r13) (v := .reg .r13) rfl]; exact H.r13

end

end NativeRustcVmX64.Tables.TableTerms
