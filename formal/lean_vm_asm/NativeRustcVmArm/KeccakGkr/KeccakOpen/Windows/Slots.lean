module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows.Front
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows.Bits

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVm (Region WordAt EWsAt)
open NativeRustcVm.KeccakGkr (off)
open NativeRustcVmArm.Vm.KeccakOpen

@[expose] public section

/-- The spill of the weight, descriptor and next word, written once per word by b26. -/
structure Spills [Labels] (m : MachineData) (v : Nat) (w : EW) (st : MachineData) : Prop where
  w64 : WordAt st.dmem (loc m 64) w.c1
  w72 : WordAt st.dmem (loc m 72) w.c0
  w80 : WordAt st.dmem (loc m 80) (UInt64.ofBitVec (recordAddr v))
  w120 : WordAt st.dmem (loc m 120) (UInt64.ofBitVec (BitVec.ofNat 64 (v + 1)))

end

public section

variable [Host] {k : Nat} {a : Region} {s : TState} {inst iw weights inputRow row p sl : Array EW}
  {first claim : KeccakClaimW} {m : MachineData} {t : TState} {gamma value : EW}

theorem Spills.keep {st st' : MachineData} {v : Nat} {w : EW}
    (h : KeccakOpenPre a s inst first claim iw m) (hs : SameOutside st.dmem st'.dmem (BitWrites m))
    (hi : Spills m v w st) : Spills m v w st' :=
  ⟨word_keep_bits h (by decide) hi.w64 hs, word_keep_bits h (by decide) hi.w72 hs,
    word_keep_bits h (by decide) hi.w80 hs, word_keep_bits h (by decide) hi.w120 hs⟩

omit [Host] in
private theorem startRow (m : MachineData) {x y : Nat} :
    cell m x + BitVec.ofNat 64 (16 * y) = cell m (x + y) := by
  change (comRowA m + BitVec.ofNat 64 (16 * x)) + BitVec.ofNat 64 (16 * y) = _
  rw [NativeRustcVm.addr_add_add, ← Nat.mul_add]

private theorem local_row_keep {st st' : MachineData} (h : KeccakOpenPre a s inst first claim iw m)
    (hrow : row.size = 64) (hr : EWsAt st.dmem (comRowA m) row.toList)
    (hs : SameOutside st.dmem st'.dmem (InRange (fbA m) 176)) :
    EWsAt st'.dmem (comRowA m) row.toList := by
  have ha := pre_areas h
  have hfull : NoWrap (inRowA m) 2048 := (Areas.ok ha (.inl (mem_rows (m0 := m)))).2
  have hp := Areas.apart_stack ha (mem_rows (m0 := m))
  change Apart (inRowA m) 2048 (stackBelow m keccakOpenStack) keccakOpenStack at hp
  have he : off (inRowA m) 1024 = comRowA m := NativeRustcVm.addr_add_add ..
  refine NativeRustcVm.BytesAt.of_sameOutside (a := comRowA m)
    (bs := row.toList.flatMap NativeRustcVm.ewBytes) hr hs fun i hi hc ↦ ?_
  rw [length_flatMap_ewBytes, Array.length_toList, hrow] at hi
  have ho : off (inRowA m) 1024 + BitVec.ofNat 64 i = off (inRowA m) (1024 + i) :=
    NativeRustcVm.addr_add_add ..
  rw [← he, ho] at hc
  have hn : InRange (inRowA m) 2048 (off (inRowA m) (1024 + i)) :=
    NativeRustcVm.inRange_add (by omega) (by omega)
  exact NativeRustcVm.Apart.not_inRange hp hfull (noWrap_stackBelow h.1) hn
    (local_inStack h.1 frame_le (lo := 176) (by decide) hc)

omit [Host] in
private theorem writes26 [Labels] {env : Env} (henv : env.regions[0]? = some (fbA m, 272))
    (hn : NoWrap (fbA m) 272) {q : BitVec 64} (hw : Written env (after b26 firstSlotS) q) :
    InRange (loc m 64) 24 q ∨ InRange (loc m 120) 8 q := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hw
  have ht : w.r = 0 ∧ ((64 ≤ w.off ∧ w.off + w.n ≤ 88) ∨ (120 ≤ w.off ∧ w.off + w.n ≤ 128)) := by
    rw [after_eq e26] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> decide
  have hw' : Written env { after b26 firstSlotS with mem := [w] } q :=
    ⟨w, List.mem_cons_self, b, sz, hb, h1, h2⟩
  rcases ht.2 with h | h
  · exact .inl (KeccakGkr.Written.inRange_sub (lo := 64) (hi := 88) henv hn (by decide)
      (fun z hz ↦ by simp only [List.mem_singleton] at hz; subst z; exact ⟨ht.1, h⟩) hw')
  · exact .inr (KeccakGkr.Written.inRange_sub (lo := 120) (hi := 128) henv hn (by decide)
      (fun z hz ↦ by simp only [List.mem_singleton] at hz; subst z; exact ⟨ht.1, h⟩) hw')

/-- b26 prepares the first factor and its spill; b27 initializes the first bit cursor. -/
theorem first_setup (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m)
    (hmul : MulSpec) (hiw : iw.size = LeanVM.Protocol.Verifier.keccakInputWords)
    (hweights : weights.size = 64) (hin : inputRow.size = 64) (hrow : row.size = 64)
    {v : Nat} (hv : v < 21) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b26Offset))
    (hI : Fixed a m t p sl gamma value iw weights inputRow st.data) (hr : EWsAt st.data.dmem (comRowA m) row.toList)
    (hargs : FirstArgs m v (wordWeight gamma iw v) st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b28Offset) ∧
      Fixed a m t p sl gamma value iw weights inputRow u.data ∧ Spills m v (wordWeight gamma iw v) u.data ∧
      u.data.regs.X23.toBitVec = BitVec.ofNat 64 v ∧
      BitsAt .first m (firstWin v) (scale gamma iw weights v (firstWin v)) row 0 u.data) st := by
  let w := firstWin v
  let g := geometry h hv
  obtain ⟨hslot, hlen, hto, hfit⟩ := first_fits hv
  let env := Env.ofMachine st.data [(fbA m, 272), (recordAddr v, 64), (eqCell m w.slot, 16)]
  have he : env.WF := wf_slot g hI.body hslot
  obtain ⟨hwslot, _, _⟩ := record_first hv (table_at h hI.body)
  have hwslot' : WordAt st.data.dmem (recordAddr v + BitVec.ofNat 64 0) w.slot.toUInt64 := by
    rw [NativeRustcVm.addr_add_zero]
    exact hwslot
  have hl : env.load 1 0 8 = w.slot.toUInt64.toBitVec :=
    Sumcheck.load_word (env := env) (r := 1) (off := 0) hwslot'
  have hm : Match env firstSlotS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, rfl, nofun, rfl, nofun, trivial⟩
      (by rw [hI.body.sp]; simp [Sym.eval])
      ⟨by change _ = recordAddr v + 0#64; rw [BitVec.add_zero]; exact hargs.x20, trivial⟩ trivial trivial
      ⟨by
        simp only [shl4, Sym.eval, Env.ofMachine_regs, BinOp.apply, low_W64, ext_W64]
        change st.data.regs.X28.toBitVec + UnOp.apply (.shift .LSL 4) .W64 (env.load 1 0 8) = _
        rw [hargs.x28, hl, shl4_word (Nat.lt_trans (show w.slot < 64 from hslot) (by decide))]
        change eqCell m w.slot = eqCell m w.slot + 0#64
        rw [BitVec.add_zero], trivial⟩
  refine exec_at (b26_in_code.trans hp.1 (by simp [b26])) e26 he hpc hm fun u hu hpu ↦ ?_
  have hw : ∀ q, Written env (after b26 firstSlotS) q → InRange (loc m 64) 24 q ∨ InRange (loc m 120) 8 q :=
    fun _ hq ↦ writes26 rfl g.frame.2 hq
  have hlocal (q : BitVec 64) (hq : Written env (after b26 firstSlotS) q) : InRange (fbA m) 176 q := by
    rcases hw q hq with hq | hq
    · exact inRange_mono hq (by decide)
    · exact inRange_mono hq (by decide)
  have hb : Body m u.data := hI.body.write_local h.1 frame_le slots_le (by decide)
    (wsOff_of_areas (pre_areas h) h.1) hm hu he rfl all_slots (by decide) fun q hq ↦ .inr (hlocal q hq)
  have hr' := local_row_keep h hrow hr (fun q hq ↦ hu.sameOutside he q fun hwq ↦ hq (hlocal q hwq))
  have hs : SameOutside st.data.dmem u.data.dmem (WordWrites m) :=
    fun q hq ↦ hu.sameOutside he q fun hwq ↦ hq (.inr (hw q hwq))
  have hk := KeccakGkr.Match.regs_keep hm hu [.X19, .X24, .X26, .X27] (by decide)
  have hIu := hI.advance h hiw hweights hin hb (hu.kept he) hs
    (hk .X19 (by simp)) (hk .X24 (by simp)) (hk .X26 (by simp))
  have hspill : Spills m v (wordWeight gamma iw v) u.data := by
    have h64 := Sumcheck.Match.wordAt_write hu (r := 0) (o := 64) rfl (by decide)
      (v := .reg .X1) (by decide +kernel)
    have h72 := Sumcheck.Match.wordAt_write hu (r := 0) (o := 72) rfl (by decide)
      (v := .reg .X11) (by decide +kernel)
    have h80 := Sumcheck.Match.wordAt_write hu (r := 0) (o := 80) rfl (by decide)
      (v := .ptr 1 0) (by decide +kernel)
    have h120 := Sumcheck.Match.wordAt_write hu (r := 0) (o := 120) rfl (by decide)
      (v := .bin .add .W64 (.reg .X21) (.lit 1)) (by decide +kernel)
    refine ⟨?_, ?_, ?_, ?_⟩
    · change WordAt u.data.dmem (loc m 64) (UInt64.ofBitVec st.data.regs.X1.toBitVec) at h64
      rwa [UInt64.ofBitVec_toBitVec, hargs.x1] at h64
    · change WordAt u.data.dmem (loc m 72) (UInt64.ofBitVec st.data.regs.X11.toBitVec) at h72
      rwa [UInt64.ofBitVec_toBitVec, hargs.x11] at h72
    · change WordAt u.data.dmem (loc m 80) (UInt64.ofBitVec (recordAddr v + 0#64)) at h80
      rwa [BitVec.add_zero] at h80
    · sym_simp at h120
      rw [show env.regs .X21 = _ from hargs.x21, ← BitVec.ofNat_add] at h120
      exact h120
  have hu0 : u.data.regs.X0 = (wordWeight gamma iw v).c0 := UInt64.toBitVec_inj.mp
    ((hu.regs .X0 (.reg .X11) rfl).trans (congrArg UInt64.toBitVec hargs.x11))
  have hu1 : u.data.regs.X1 = (wordWeight gamma iw v).c1 := UInt64.toBitVec_inj.mp
    ((hu.regs .X1 (.reg .X1) rfl).trans (congrArg UInt64.toBitVec hargs.x1))
  have hew := ewsAt_getD hI.weights (i := w.slot) (by rw [hweights]; exact hslot)
  obtain ⟨hl0, hl1⟩ := load_ew (env := env) (r := 2) (o := 0) (x := weights.getD w.slot 0)
    (by change NativeRustcVm.EWAt st.data.dmem (eqCell m w.slot + 0#64) _; rwa [BitVec.add_zero])
  have hu2 : u.data.regs.X2 = (weights.getD w.slot 0).c0 := UInt64.toBitVec_inj.mp ((hu.regs .X2 _ rfl).trans hl0)
  have hu3 : u.data.regs.X3 = (weights.getD w.slot 0).c1 := UInt64.toBitVec_inj.mp ((hu.regs .X3 _ rfl).trans hl1)
  have hu23 : u.data.regs.X23.toBitVec = BitVec.ofNat 64 v := (hu.regs .X23 (.reg .X21) rfl).trans hargs.x21
  have hu25 : u.data.regs.X25.toBitVec = cell m w.fromBit := by
    change (u.data.regs.getXReg .X25).toBitVec = _
    rw [hu.regs .X25 _ rfl]
    sym_simp
    rw [show env.regs .X8 = st.data.regs.X8.toBitVec from rfl, hargs.x8]
    have hfrom : w.fromBit < 2 ^ 64 := by change (firstWin v).fromBit < 2 ^ 64; omega
    rw [show w.fromBit.toUInt64.toBitVec <<< (4 : Nat) = BitVec.ofNat 64 (16 * w.fromBit) from
      shl4_word_bits (n := w.fromBit) hfrom]
    have hl96 : env.load 0 96 8 = comRowA m := Sumcheck.load_word hI.data.w96
    rw [hl96]
  refine call_then hpu hmul (hb.stackOk h.1 (by decide) (by decide)) fun z hpz hz ↦ ?_
  obtain ⟨hz0, hz1, hzs, hsv⟩ := hz
  rw [hu0, hu1, hu2, hu3] at hz0 hz1
  have hbz := call_body h hb hzs hsv
  have hsz := call_same hb hzs
  have hIz := hIu.advance h hiw hweights hin hbz hsv.2.2
    (NativeRustcVm.SameOutside.mono hsz fun _ hq ↦ .inl hq) (hsv.1 .X19 rfl) (hsv.1 .X24 rfl) (hsv.1 .X26 rfl)
  have hspz := hspill.keep h hsz
  have hrz := row_keep_call h hrow hr' hb hzs
  have hz25 : z.data.regs.X25.toBitVec = cell m w.fromBit :=
    (congrArg UInt64.toBitVec (hsv.1 .X25 rfl)).trans hu25
  have hz27 : z.data.regs.X27 = w.len.toUInt64 :=
    (hsv.1 .X27 rfl).trans ((hk .X27 (by simp)).trans hargs.x27)
  let env' := Env.ofMachine z.data []
  have hm' : Match env' regsS z.data := match_ofMachine trivial rfl trivial trivial trivial trivial
  have he' : env'.WF := Env.wf_of trivial .nil
  refine exec_at (b27_in_code.trans hp.1 (by simp [b27])) e27 he' hpz hm' fun u' hu' hpu' ↦ ?_
  have hb' := hbz.of_block hm' hu' he' rfl all_slots (by decide)
  have hd' := hu'.dmem_eq he' rfl
  have hk' := KeccakGkr.Match.regs_keep hm' hu' [.X19, .X23, .X24, .X25, .X26] (by decide)
  have hI' := hIz.advance h hiw hweights hin hb' (hd' ▸ fun _ hq ↦ hq)
    (NativeRustcVm.SameOutside.of_eq hd' _) (hk' .X19 (by simp)) (hk' .X24 (by simp)) (hk' .X26 (by simp))
  refine .done _ ⟨hpu', hI', hspz.keep h (NativeRustcVm.SameOutside.of_eq hd' _),
    (congrArg UInt64.toBitVec ((hk' .X23 (by simp)).trans (hsv.1 .X23 rfl))).trans hu23,
    hb', ?_, ?_, ?_, ?_, ?_, hI'.x26, hd' ▸ hrz⟩
  · exact (congrArg UInt64.toBitVec (hk' .X25 (by simp))).trans hz25
  · change (u'.data.regs.getXReg .X27).toBitVec = _
    rw [hu'.regs .X27 _ rfl]
    sym_simp
    rw [show env'.regs .X25 = z.data.regs.X25.toBitVec from rfl, hz25,
      show env'.regs .X27 = z.data.regs.X27.toBitVec from rfl, hz27]
    have hlen64 : w.len < 2 ^ 64 := by change (firstWin v).len < 2 ^ 64; omega
    rw [show w.len.toUInt64.toBitVec <<< (4 : Nat) = BitVec.ofNat 64 (16 * w.len) from
      shl4_word_bits (n := w.len) hlen64]
    exact startRow m
  · rw [show (firstWin v).toBit = 0 from hto]
    exact hu'.regs .X21 (.lit 0) rfl
  · exact UInt64.toBitVec_inj.mp ((hu'.regs .X28 (.reg .X0) rfl).trans (congrArg UInt64.toBitVec hz0))
  · exact UInt64.toBitVec_inj.mp ((hu'.regs .X29 (.reg .X1) rfl).trans (congrArg UInt64.toBitVec hz1))

/-- b31 and b32 initialize the second loop, which always starts at row entry zero. -/
theorem second_setup (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m)
    (hmul : MulSpec) (hiw : iw.size = LeanVM.Protocol.Verifier.keccakInputWords)
    (hweights : weights.size = 64) (hin : inputRow.size = 64) (hrow : row.size = 64)
    {v : Nat} (hv : v < 21) (hsplit : splitWord v) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b31Offset))
    (hI : Fixed a m t p sl gamma value iw weights inputRow st.data) (hr : EWsAt st.data.dmem (comRowA m) row.toList)
    (hsp : Spills m v (wordWeight gamma iw v) st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b33Offset) ∧
      Fixed a m t p sl gamma value iw weights inputRow u.data ∧ Spills m v (wordWeight gamma iw v) u.data ∧
      BitsAt .second m (secondWin v) (scale gamma iw weights v (secondWin v)) row 0 u.data) st := by
  let w := secondWin v
  let g := geometry h hv
  obtain ⟨hslot, hlen, hfrom, hfit⟩ := second_fits hv hsplit
  let env := Env.ofMachine st.data [(fbA m, 272), (recordAddr v, 64), (eqCell m w.slot, 16)]
  have he : env.WF := wf_slot g hI.body hslot
  obtain ⟨hwslot, hwlen, hwto⟩ := record_second hv (table_at h hI.body)
  have hl : env.load 1 32 8 = w.slot.toUInt64.toBitVec := Sumcheck.load_word hwslot
  have h88 : env.load 0 88 8 = eqA m := Sumcheck.load_word hI.data.w88
  have h80 : env.load 0 80 8 = recordAddr v := Sumcheck.load_word hsp.w80
  have hm : Match env secondSlotS st.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 frame_le rfl, rfl, nofun, rfl, nofun, trivial⟩
      (by rw [hI.body.sp]; simp [Sym.eval]) trivial trivial trivial
      ⟨by change env.load 0 80 8 = recordAddr v + 0#64; rw [BitVec.add_zero]; exact h80,
       by
        simp only [shl4, Sym.eval, BinOp.apply, low_W64, ext_W64]
        change env.load 0 88 8 + UnOp.apply (.shift .LSL 4) .W64 (env.load 1 32 8) = _
        rw [h88, hl, shl4_word (Nat.lt_trans (show w.slot < 64 from hslot) (by decide))]
        change eqCell m w.slot = eqCell m w.slot + 0#64
        rw [BitVec.add_zero], trivial⟩
  refine exec_at (b31_in_code.trans hp.1 (by simp [b31])) e31 he hpc hm fun u hu hpu ↦ ?_
  have hb := hI.body.of_block hm hu he rfl all_slots (by decide)
  have hd : u.data.dmem = st.data.dmem := hu.dmem_eq he rfl
  have hk := KeccakGkr.Match.regs_keep hm hu [.X19, .X24, .X26] (by decide)
  have u0 : u.data.regs.X0 = (wordWeight gamma iw v).c0 := UInt64.toBitVec_inj.mp
    ((hu.regs .X0 _ rfl).trans (Sumcheck.load_word hsp.w72))
  have u1 : u.data.regs.X1 = (wordWeight gamma iw v).c1 := UInt64.toBitVec_inj.mp
    ((hu.regs .X1 _ rfl).trans (Sumcheck.load_word hsp.w64))
  have hew := ewsAt_getD hI.weights (i := w.slot) (by rw [hweights]; exact hslot)
  obtain ⟨hl0, hl1⟩ := load_ew (env := env) (r := 2) (o := 0) (x := weights.getD w.slot 0)
    (by change NativeRustcVm.EWAt st.data.dmem (eqCell m w.slot + 0#64) _; rwa [BitVec.add_zero])
  have u2 : u.data.regs.X2 = (weights.getD w.slot 0).c0 := UInt64.toBitVec_inj.mp ((hu.regs .X2 _ rfl).trans hl0)
  have u3 : u.data.regs.X3 = (weights.getD w.slot 0).c1 := UInt64.toBitVec_inj.mp ((hu.regs .X3 _ rfl).trans hl1)
  have u20 : u.data.regs.X20 = w.len.toUInt64 := UInt64.toBitVec_inj.mp
    ((hu.regs .X20 _ rfl).trans (Sumcheck.load_word hwlen))
  have u28 : u.data.regs.X28.toBitVec = BitVec.ofNat 64 w.toBit :=
    (hu.regs .X28 _ rfl).trans (Sumcheck.load_word hwto)
  refine call_then hpu hmul (hb.stackOk h.1 (by decide) (by decide)) fun z hpz hz ↦ ?_
  obtain ⟨z0, z1, hzs, hsv⟩ := hz
  rw [u0, u1, u2, u3] at z0 z1
  have hbz := call_body h hb hzs hsv
  have hsz := call_same hb hzs
  have hIz := hI.advance h hiw hweights hin hbz (hd ▸ hsv.2.2)
    (NativeRustcVm.SameOutside.mono (hd ▸ hsz) fun _ hq ↦ .inl hq)
    ((hsv.1 .X19 rfl).trans (hk .X19 (by simp))) ((hsv.1 .X24 rfl).trans (hk .X24 (by simp)))
    ((hsv.1 .X26 rfl).trans (hk .X26 (by simp)))
  have hspz := hsp.keep h (hd ▸ hsz)
  have hrz := row_keep_call h hrow (hd ▸ hr) hb hzs
  obtain ⟨he', hm'⟩ := match_body h hbz
  refine exec_at (b32_in_code.trans hp.1 (by simp [b32])) e32 he' hpz hm' fun u' hu' hpu' ↦ ?_
  have hb' := hbz.of_block hm' hu' he' rfl all_slots (by decide)
  have hd' : u'.data.dmem = z.data.dmem := hu'.dmem_eq he' rfl
  have hk' := KeccakGkr.Match.regs_keep hm' hu' [.X19, .X24, .X26, .X28] (by decide)
  have hI' := hIz.advance h hiw hweights hin hb' (hd' ▸ fun _ hq ↦ hq)
    (NativeRustcVm.SameOutside.of_eq hd' _) (hk' .X19 (by simp)) (hk' .X24 (by simp)) (hk' .X26 (by simp))
  have h96 : (Env.ofMachine z.data [(fbA m, 296)]).load 0 96 8 = comRowA m := Sumcheck.load_word hIz.data.w96
  refine .done _ ⟨hpu', hI', hspz.keep h (NativeRustcVm.SameOutside.of_eq hd' _),
    hb', ?_, ?_, ?_, ?_, ?_, hI'.x26, hd' ▸ hrz⟩
  · rw [show (secondWin v).fromBit = 0 from hfrom]
    exact (hu'.regs .X21 (.load 0 96 8) rfl).trans (by
      change (Env.ofMachine z.data [(fbA m, 296)]).load 0 96 8 = _
      simpa only [cell, off, Nat.mul_zero, Nat.zero_add, NativeRustcVm.addr_add_zero] using h96)
  · change (u'.data.regs.getXReg .X29).toBitVec = _
    rw [hu'.regs .X29 _ rfl]
    sym_simp
    have hz20 : z.data.regs.X20 = w.len.toUInt64 := (hsv.1 .X20 rfl).trans u20
    have hshift : z.data.regs.X20.toBitVec <<< (4 : Nat) = BitVec.ofNat 64 (16 * w.len) := by
      rw [hz20]
      have hlen64 : w.len < 2 ^ 64 := by change (secondWin v).len < 2 ^ 64; omega
      exact shl4_word_bits (n := w.len) hlen64
    rw [h96, show (Env.ofMachine z.data [(fbA m, 296)]).regs .X20 = z.data.regs.X20.toBitVec from rfl, hshift]
    rw [hfrom, Nat.zero_add]
  · exact (congrArg UInt64.toBitVec ((hk' .X28 (by simp)).trans (hsv.1 .X28 rfl))).trans u28
  · exact UInt64.toBitVec_inj.mp ((hu'.regs .X25 (.reg .X0) rfl).trans (congrArg UInt64.toBitVec z0))
  · exact UInt64.toBitVec_inj.mp ((hu'.regs .X27 (.reg .X1) rfl).trans (congrArg UInt64.toBitVec z1))

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows
