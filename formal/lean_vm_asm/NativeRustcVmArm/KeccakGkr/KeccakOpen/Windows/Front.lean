module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows.Frame

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVm (Region WordAt EWsAt)
open NativeRustcVm.KeccakGkr (off)
open LeanVM.Protocol.Verifier
open NativeRustcVmArm.Vm.KeccakOpen

@[expose] public section

abbrev wordWeight (gamma : EW) (iw : Array EW) (v : Nat) : EW := gamma * iw.getD v 0
abbrev iwCell (m : MachineData) (v : Nat) : BitVec 64 := off (iwA m) (16 * v)
abbrev eqCell (m : MachineData) (v : Nat) : BitVec 64 := off (eqA m) (16 * v)

/-- Values left by the descriptor checks at b26. -/
structure FirstArgs [Labels] (m : MachineData) (v : Nat) (w : EW) (st : MachineData) : Prop where
  x8 : st.regs.X8 = (firstWin v).fromBit.toUInt64
  x11 : st.regs.X11 = w.c0
  x1 : st.regs.X1 = w.c1
  x20 : st.regs.X20.toBitVec = recordAddr v
  x21 : st.regs.X21.toBitVec = BitVec.ofNat 64 v
  x27 : st.regs.X27 = (firstWin v).len.toUInt64
  x28 : st.regs.X28.toBitVec = eqA m

end

public section

variable [Host] {k : Nat} {a : Region} {s : TState} {inst iw weights inputRow row p sl : Array EW}
  {first claim : KeccakClaimW} {m : MachineData} {t : TState} {gamma value : EW}

/-- Loading the descriptor and its weights uses these three subregions of the caller's areas. -/
structure Geometry [Labels] (m : MachineData) (v : Nat) : Prop where
  frame : Region.Ok m.dmem ⟨fbA m, 272⟩
  record : Region.Ok m.dmem ⟨recordAddr v, 64⟩
  iw : Region.Ok m.dmem ⟨iwCell m v, 16⟩
  frameRecord : Apart (fbA m) 272 (recordAddr v) 64
  frameIw : Apart (fbA m) 272 (iwCell m v) 16
  slots : ∀ i < 64, Region.Ok m.dmem ⟨eqCell m i, 16⟩ ∧
    Apart (fbA m) 272 (eqCell m i) 16 ∧ Apart (recordAddr v) 64 (eqCell m i) 16

theorem geometry (h : KeccakOpenPre a s inst first claim iw m) {v : Nat} (hv : v < 21) : Geometry m v := by
  have ha := pre_areas h
  have hr : inputWindowsRegion ∈ rsOf a inst.size m := by simp
  have hi : ewsRegion (iwA m) keccakInputWords ∈ rsOf a inst.size m := by simp
  have hf := frame_ok h.1 frame_le
  have hs := noWrap_stackBelow h.1
  have hW : Region.Ok m.dmem ⟨inputWindowsAddr, 1344⟩ := by
    have := Areas.ok ha (.inr hr)
    simpa only [inputWindowsRegion, tableBytes] using this
  have hi' : Region.Ok m.dmem ⟨iwA m, 336⟩ := Areas.ok ha (.inr hi)
  have heq : Region.Ok m.dmem ⟨eqA m, 1024⟩ := Areas.ok ha (.inl mem_eq)
  have hfb : stackBelow m keccakOpenStack + BitVec.ofNat 64 (keccakOpenStack - 272) = fbA m := by
    unfold stackBelow fbA
    rw [show BitVec.ofNat 64 keccakOpenStack =
      BitVec.ofNat 64 (keccakOpenStack - 272) + 272#64 from rfl]
    bv_omega
  have hst {b : BitVec 64} {n o z : Nat} (hap : Apart (stackBelow m keccakOpenStack) keccakOpenStack b n)
      (hn : NoWrap b n) (ho : o + z ≤ n) (hz : 0 < z) : Apart (fbA m) 272 (off b o) z := by
    have hp := KeccakGkr.Apart.sub hap hs hn (o := keccakOpenStack - 272) (n := 272) (o' := o)
      (show keccakOpenStack - 272 + 272 ≤ keccakOpenStack by decide) ho (by decide) hz
    rwa [hfb] at hp
  have hapr := Areas.stack_rs ha hr
  change Apart (stackBelow m keccakOpenStack) keccakOpenStack inputWindowsAddr
    (NativeRustcVm.Data.Item.bytes .keccakInputWindows).length at hapr
  rw [tableBytes] at hapr
  have hapi := Areas.stack_rs ha hi
  change Apart (stackBelow m keccakOpenStack) keccakOpenStack (iwA m) 336 at hapi
  have hapes := Areas.apart_stack ha (mem_eq (m0 := m))
  change Apart (eqA m) 1024 (stackBelow m keccakOpenStack) keccakOpenStack at hapes
  have haper := Areas.apart_rs ha (mem_eq (m0 := m)) hr
  change Apart (eqA m) 1024 inputWindowsAddr (NativeRustcVm.Data.Item.bytes .keccakInputWindows).length at haper
  rw [tableBytes] at haper
  refine ⟨⟨hf.1, hf.2.1⟩, sub_ok hW (o := 64 * v) (n := 64) (by omega),
    sub_ok hi' (o := 16 * v) (n := 16) (by omega), hst hapr hW.2 (by omega) (by decide),
    hst hapi hi'.2 (by omega) (by decide), fun i hli ↦ ?_⟩
  exact ⟨sub_ok heq (o := 16 * i) (n := 16) (by omega), hst hapes.symm heq.2 (by omega) (by decide),
    KeccakGkr.Apart.sub haper.symm hW.2 heq.2 (by omega) (by omega) (by decide) (by decide)⟩

theorem table_at {st : MachineData} (h : KeccakOpenPre a s inst first claim iw m)
    (hb : Body m st) : NativeRustcVm.BytesAt st.dmem inputWindowsAddr
      (NativeRustcVm.Data.Item.bytes .keccakInputWindows) := by
  have hm : inputWindowsRegion ∈ rsOf a inst.size m := by simp
  have hlen : 0 + (NativeRustcVm.Data.Item.bytes .keccakInputWindows).length ≤ inputWindowsRegion.size := by
    change 0 + (NativeRustcVm.Data.Item.bytes .keccakInputWindows).length ≤
      (NativeRustcVm.Data.Item.bytes .keccakInputWindows).length
    rw [Nat.zero_add]
  have he := hb.bytesAt (pre_areas h) h.1 hm (o := 0)
    (bs := NativeRustcVm.Data.Item.bytes .keccakInputWindows) hlen
    (by simpa only [NativeRustcVm.addr_add_zero, inputWindowsRegion] using
      (show NativeRustcVm.BytesAt m.dmem inputWindowsAddr _ from h.2.2.1))
  simpa only [NativeRustcVm.addr_add_zero, inputWindowsRegion] using he

theorem wf_weight {v : Nat} {st : MachineData} (g : Geometry m v) (hb : Body m st) :
    (Env.ofMachine st [(fbA m, 272), (iwCell m v, 16)]).WF := by
  refine Env.wf_of ⟨⟨Mapped.kept' g.frame.1 hb.kept, g.frame.2⟩,
    ⟨Mapped.kept' g.iw.1 hb.kept, g.iw.2⟩, trivial⟩
    (List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩)
  intro e he
  simp only [List.mem_singleton] at he
  subst e
  exact g.frameIw

theorem wf_slot {v : Nat} {st : MachineData} (g : Geometry m v) (hb : Body m st) {i : Nat} (hi : i < 64) :
    (Env.ofMachine st [(fbA m, 272), (recordAddr v, 64), (eqCell m i, 16)]).WF := by
  obtain ⟨hok, hfa, hra⟩ := g.slots i hi
  refine Env.wf_of ⟨⟨Mapped.kept' g.frame.1 hb.kept, g.frame.2⟩,
    ⟨Mapped.kept' g.record.1 hb.kept, g.record.2⟩, ⟨Mapped.kept' hok.1 hb.kept, hok.2⟩, trivial⟩
    (List.pairwise_cons.mpr ⟨fun _ h ↦ ?_, List.pairwise_cons.mpr ⟨fun _ he ↦ ?_, List.pairwise_singleton _ _⟩⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact g.frameRecord
    · exact hfa
  · simp only [List.mem_singleton] at he
    subst he
    exact hra

omit [Host] in
theorem shl4_nat {n : Nat} (hn : n < 2 ^ 64) :
    UnOp.apply (.shift .LSL 4) .W64 (BitVec.ofNat 64 n) = BitVec.ofNat 64 (16 * n) := by
  simp only [UnOp.apply, low_W64, ext_W64, shiftW, NativeRustcVmArm.Arrays.shl4,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

omit [Host] in
theorem shl4_word {n : Nat} (hn : n < 2 ^ 64) :
    UnOp.apply (.shift .LSL 4) .W64 n.toUInt64.toBitVec = BitVec.ofNat 64 (16 * n) :=
  shl4_nat hn

omit [Host] in
theorem shl4_word_bits {n : Nat} (hn : n < 2 ^ 64) :
    n.toUInt64.toBitVec <<< (4 : Nat) = BitVec.ofNat 64 (16 * n) := by
  simpa only [UnOp.apply, low_W64, ext_W64, shiftW] using shl4_word (n := n) hn

/-- b23 multiplies gamma by the input weight at the current word. -/
theorem weight_mul (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m)
    (hmul : MulSpec) (hiw : iw.size = keccakInputWords) (hweights : weights.size = 64)
    (hin : inputRow.size = 64) (hrow : row.size = 64) {v : Nat} (hv : v < 21) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b23Offset)) (hI : Fixed a m t p sl gamma value iw weights inputRow st.data)
    (hx9 : st.data.regs.X9.toBitVec = BitVec.ofNat 64 v) (hx28 : st.data.regs.X28.toBitVec = eqA m)
    (hr : EWsAt st.data.dmem (comRowA m) row.toList) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b24Offset) ∧
      Fixed a m t p sl gamma value iw weights inputRow u.data ∧ EWsAt u.data.dmem (comRowA m) row.toList ∧
      u.data.regs.X0 = (wordWeight gamma iw v).c0 ∧ u.data.regs.X1 = (wordWeight gamma iw v).c1 ∧
      u.data.regs.X20.toBitVec = recordAddr v ∧ u.data.regs.X21.toBitVec = BitVec.ofNat 64 v ∧
      u.data.regs.X28.toBitVec = eqA m) st := by
  let env := Env.ofMachine st.data [(fbA m, 272), (iwCell m v, 16)]
  have he : env.WF := wf_weight (geometry h hv) hI.body
  have hw56 : env.load 0 56 8 = iwA m := Sumcheck.load_word hI.data.w56
  have hm : Match env inputWeightS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, rfl, nofun, trivial⟩
      (by rw [hI.body.sp]; simp [Sym.eval]) trivial trivial trivial
      ⟨by
        simp only [shl4, Sym.eval, Env.ofMachine_regs, BinOp.apply, low_W64, ext_W64]
        change env.load 0 56 8 + UnOp.apply (.shift .LSL 4) .W64 st.data.regs.X9.toBitVec = _
        rw [hw56, hx9, shl4_nat (by omega : v < 2 ^ 64)]
        change iwCell m v = iwCell m v + 0#64
        rw [BitVec.add_zero], trivial⟩
  refine exec_at (b23_in_code.trans hp.1 (by simp [b23])) e23 he hpc hm fun u hu hpu ↦ ?_
  have hb : Body m u.data := hI.body.of_block hm hu he rfl all_slots (by decide)
  have hd : u.data.dmem = st.data.dmem := hu.dmem_eq he rfl
  have hk := KeccakGkr.Match.regs_keep hm hu [.X19, .X24, .X26, .X28] (by decide)
  have hg0 : u.data.regs.X0 = gamma.c0 := UInt64.toBitVec_inj.mp
    ((hu.regs .X0 (.load 0 136 8) rfl).trans (Sumcheck.load_word hI.data.w136))
  have hg1 : u.data.regs.X1 = gamma.c1 := UInt64.toBitVec_inj.mp
    ((hu.regs .X1 (.load 0 128 8) rfl).trans (Sumcheck.load_word hI.data.w128))
  have hiw' := ewsAt_getD hI.iw (i := v) (by rw [hiw, wordCount]; exact hv)
  obtain ⟨hl, hh⟩ := load_ew (env := env) (r := 1) (o := 0) (x := iw.getD v 0)
    (by change NativeRustcVm.EWAt st.data.dmem (iwCell m v + 0#64) _; rwa [BitVec.add_zero])
  have hw0 : u.data.regs.X2 = (iw.getD v 0).c0 := UInt64.toBitVec_inj.mp ((hu.regs .X2 _ rfl).trans hl)
  have hw1 : u.data.regs.X3 = (iw.getD v 0).c1 := UInt64.toBitVec_inj.mp ((hu.regs .X3 _ rfl).trans hh)
  have hr20 : u.data.regs.X20.toBitVec = recordAddr v := by
    change (u.data.regs.getXReg .X20).toBitVec = _
    rw [hu.regs .X20 _ rfl]
    sym_simp
    change inputWindowsAddr + (st.data.regs.X9.toBitVec <<< 6) = _
    rw [hx9]
    apply congrArg (inputWindowsAddr + ·)
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
  have hr21 : u.data.regs.X21.toBitVec = BitVec.ofNat 64 v := (hu.regs .X21 (.reg .X9) rfl).trans hx9
  refine call_then hpu hmul (hb.stackOk h.1 (by decide) (by decide)) fun w hpw hw ↦ ?_
  obtain ⟨h0, h1, hs, hsv⟩ := hw
  rw [hg0, hg1, hw0, hw1] at h0 h1
  have hb' := call_body h hb hs hsv
  have hwR : SameOutside st.data.dmem w.data.dmem (WordWrites m) :=
    NativeRustcVm.SameOutside.mono (hd ▸ call_same hb hs) fun _ hx ↦ Or.inl hx
  have hk' : Kept st.data.dmem w.data.dmem := hd ▸ hsv.2.2
  have hI' := hI.advance h hiw hweights hin hb' hk' hwR
    ((hsv.1 .X19 rfl).trans (hk .X19 (by simp))) ((hsv.1 .X24 rfl).trans (hk .X24 (by simp)))
    ((hsv.1 .X26 rfl).trans (hk .X26 (by simp)))
  exact .done _ ⟨hpw, hI', row_keep_call h hrow (hd ▸ hr) hb hs, h0, h1,
    (congrArg UInt64.toBitVec (hsv.1 .X20 rfl)).trans hr20,
    (congrArg UInt64.toBitVec (hsv.1 .X21 rfl)).trans hr21,
    (congrArg UInt64.toBitVec ((hsv.1 .X28 rfl).trans (hk .X28 (by simp)))).trans hx28⟩

/-- b24–b25 check that a first window's bit range fits in the row. -/
theorem first_guards (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m)
    (hiw : iw.size = keccakInputWords) (hweights : weights.size = 64) (hin : inputRow.size = 64)
    {v : Nat} (hv : v < 21) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b24Offset))
    (hI : Fixed a m t p sl gamma value iw weights inputRow st.data)
    (hr : EWsAt st.data.dmem (comRowA m) row.toList)
    (h0 : st.data.regs.X0 = (wordWeight gamma iw v).c0) (h1 : st.data.regs.X1 = (wordWeight gamma iw v).c1)
    (h20 : st.data.regs.X20.toBitVec = recordAddr v) (h21 : st.data.regs.X21.toBitVec = BitVec.ofNat 64 v)
    (h28 : st.data.regs.X28.toBitVec = eqA m) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b26Offset) ∧
      Fixed a m t p sl gamma value iw weights inputRow u.data ∧ EWsAt u.data.dmem (comRowA m) row.toList ∧
      FirstArgs m v (wordWeight gamma iw v) u.data) st := by
  let g := geometry h hv
  let env := Env.ofMachine st.data [(recordAddr v, 64)]
  have he : env.WF := wf_one (Mapped.kept' g.record.1 hI.body.kept) g.record.2
  have hm : Match env recordS st.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨by change _ = recordAddr v + 0#64; rw [BitVec.add_zero]; exact h20, trivial⟩ trivial trivial trivial
  obtain ⟨_, hfrom, hlen⟩ := record_first hv (table_at h hI.body)
  have hf : env.load 0 8 8 = (firstWin v).fromBit.toUInt64.toBitVec := Sumcheck.load_word hfrom
  have hl : env.load 0 16 8 = (firstWin v).len.toUInt64.toBitVec := Sumcheck.load_word hlen
  obtain ⟨_, _, _, hfit⟩ := first_fits hv
  refine exec_at (b24_in_code.trans hp.1 (by simp [b24])) e24 he hpc hm fun u hu hpu ↦ ?_
  have hx8 : u.data.regs.X8 = (firstWin v).fromBit.toUInt64 :=
    UInt64.toBitVec_inj.mp ((hu.regs .X8 _ rfl).trans hf)
  have hx27 : u.data.regs.X27 = (firstWin v).len.toUInt64 :=
    UInt64.toBitVec_inj.mp ((hu.regs .X27 _ rfl).trans hl)
  have hx11 : u.data.regs.X11 = (wordWeight gamma iw v).c0 :=
    UInt64.toBitVec_inj.mp ((hu.regs .X11 _ rfl).trans (congrArg UInt64.toBitVec h0))
  have hsum : u.data.regs.X9.toBitVec = BitVec.ofNat 64 ((firstWin v).fromBit + (firstWin v).len) := by
    change (u.data.regs.getXReg .X9).toBitVec = _
    rw [hu.regs .X9 _ rfl]
    sym_simp
    rw [hl, hf]
    exact (BitVec.ofNat_add ..).symm.trans (congrArg (BitVec.ofNat 64) (Nat.add_comm ..))
  have hpu' : u.pc = Host.addrOf (k + b25Offset) := by
    simp only [PcOk] at hpu
    sym_simp at hpu
    rw [hl, hf] at hpu
    have hn : ¬ (BitVec.ofNat 64 (firstWin v).len + BitVec.ofNat 64 (firstWin v).fromBit).ult
        (BitVec.ofNat 64 (firstWin v).fromBit) = true := by
      rw [← BitVec.ofNat_add, BitVec.ult_iff_lt, BitVec.lt_def]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (firstWin v).len + (firstWin v).fromBit < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show (firstWin v).fromBit < 2 ^ 64 by omega)]
      omega
    exact (pc_cond hpu).2 hn
  have hb := hI.body.of_block hm hu he rfl all_slots (by decide)
  have hd := hu.dmem_eq he rfl
  have hk := KeccakGkr.Match.regs_keep hm hu [.X1, .X19, .X21, .X24, .X26, .X28] (by decide)
  let env' := Env.ofMachine u.data []
  have hm' : Match env' regsS u.data := match_ofMachine trivial rfl trivial trivial trivial trivial
  have he' : env'.WF := Env.wf_of trivial .nil
  refine exec_at (b25_in_code.trans hp.1 (by simp [b25])) e25 he' hpu' hm' fun w hw hpw ↦ ?_
  have hwpc : w.pc = Host.addrOf (k + b26Offset) := by
    simp only [PcOk] at hpw
    sym_simp at hpw
    rw [show env'.regs .X9 = _ from hsum] at hpw
    apply (pc_cond hpw).2
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
    intro ⟨hn, heq⟩
    have hlt : ¬ (firstWin v).fromBit + (firstWin v).len < 64 := by
      intro hlt
      have hbt : (BitVec.ofNat 64 ((firstWin v).fromBit + (firstWin v).len)).ult 64#64 = true := by
        rw [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hlt
      rw [hbt] at hn
      contradiction
    have he : (firstWin v).fromBit + (firstWin v).len = 64 := by omega
    exact heq (congrArg (BitVec.ofNat 64) he)
  have hbw := hb.of_block hm' hw he' rfl all_slots (by decide)
  have hd' := hw.dmem_eq he' rfl
  have hkw := KeccakGkr.Match.regs_keep hm' hw [.X1, .X8, .X11, .X19, .X20, .X21, .X24, .X26, .X27, .X28]
    (by decide)
  have heq := hd'.trans hd
  have keep (r : XReg) (hu' : r ∈ [.X1, .X19, .X21, .X24, .X26, .X28])
      (hw' : r ∈ [.X1, .X8, .X11, .X19, .X20, .X21, .X24, .X26, .X27, .X28]) :=
    (hkw r hw').trans (hk r hu')
  have hI' := hI.advance h hiw hweights hin hbw (heq ▸ fun _ h' ↦ h')
    (NativeRustcVm.SameOutside.of_eq heq _) (keep .X19 (by simp) (by simp))
    (keep .X24 (by simp) (by simp)) (keep .X26 (by simp) (by simp))
  exact .done _ ⟨hwpc, hI', heq ▸ hr,
    (hkw .X8 (by simp)).trans hx8, (hkw .X11 (by simp)).trans hx11, (keep .X1 (by simp) (by simp)).trans h1,
    (congrArg UInt64.toBitVec (hkw .X20 (by simp))).trans
      ((hu.regs .X20 (.ptr 0 0) rfl).trans (BitVec.add_zero _)),
    (congrArg UInt64.toBitVec (keep .X21 (by simp) (by simp))).trans h21,
    (hkw .X27 (by simp)).trans hx27, (congrArg UInt64.toBitVec (keep .X28 (by simp) (by simp))).trans h28⟩

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows
