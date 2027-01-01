module

public import NativeRustcVmX64.Whir.VerifyStackedOpening.Window
public import Bridge.NativeRustcVmX64.Code.Vm.Ladder.Names
public import NativeRustcVmX64.Layout.Ladder.Table

/-! Finish batching, prepare the basis, then obtain the ladder or reject. -/

namespace NativeRustcVmX64.Whir.VerifyStackedOpening

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Transcript NativeRustcVm.Whir NativeRustcVmX64.Vm.VerifyStackedOpening
open LeanVM.Parameters
open NativeRustcVm.Layout (layoutBytes)

@[expose] public section

/-- The spill of the three limbs, used to initialize the fresh WHIR claim. -/
def claimW (c : EW) : List (Nat × UInt64) := [(24, c.c0), (32, c.c1), (40, c.c2)]

/-- After accepting the ladder tag, before copying the seven physical level slots. -/
structure AtB45 [Labels] (a : NativeRustcVm.Region) (s : TState) (layout : LayoutW) (target : EW)
    (cs : Array ColumnClaimW) (value : EW) (ls : List Whir.Level) (m0 st : MachineData) : Prop where
  ok : Ok m0 st 8
  out : Outs a s layout cs m0 st.dmem
  fw : FW st.dmem m0 (fwL m0 ++ claimW (claimOf s layout target cs value) ++ basisW m0 layout cs)
  rbx : reg st .rbx = layout.stackLog.toUInt64.toBitVec
  lad : Whir.ladder layout.stackLog (reg m0 .rdx).toNat = some ls
  lat : NativeRustcVm.Layout.LadderAt st.dmem (win m0 184) (some ls)

end

public section

/-- A word copied by a block from the frame. -/
theorem fw_copy [Labels] {m0 st st' : MachineData} {rest : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (frameEnv m0 st 608 rest vars ret) S st') {o o' : Nat} (ho : o + 8 ≤ 616)
    (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = some (.load 0 o' 8, i))
    {L : List (Nat × UInt64)} (hL : FW st.dmem m0 L) {w : UInt64} (hp : (o', w) ∈ L) :
    NativeRustcVm.WordAt st'.dmem (win m0 o) w := by
  have hw' := fw_write hm ho hw
  have e : (Sym.load 0 o' 8).eval (frameEnv m0 st 608 rest vars ret) = w.toBitVec := fw_load hL hp
  rw [e, UInt64.ofBitVec_toBitVec] at hw'
  exact hw'

/-- A register stored by a block in the frame. -/
theorem fw_reg [Labels] {m0 st st' : MachineData} {rest : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (frameEnv m0 st 608 rest vars ret) S st') {o : Nat} (ho : o + 8 ≤ 616) {r : Reg64}
    (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = some (.reg r, i)) {x : BitVec 64}
    (hx : reg st r = x) : NativeRustcVm.WordAt st'.dmem (win m0 o) (UInt64.ofBitVec x) := by
  have hw' := fw_write hm ho hw
  rw [← hx]
  exact hw'

theorem size_claims_le {layout : LayoutW} {cs : Array ColumnClaimW} (hn : cs.size ≤ 160)
    (target : EW) (point coefficients z : Array EW) (value : EW) :
    (stackClaims layout target point coefficients cs z value).size ≤ 512 := by
  rw [size_stackClaims]
  have := placedOf_le_self (layout := layout) (cs := cs) cs.size
  omega

private theorem xor_finish (x y : UInt64) : x.toBitVec ^^^ (y ^^^ x).toBitVec = y.toBitVec := by
  rw [UInt64.toBitVec_xor, BitVec.xor_comm y.toBitVec, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {layout : LayoutW} {target : EW}
  {coefficients point slices : Array EW} {cs : Array ColumnClaimW} {z : Array EW} {value : EW}
  {m0 : MachineData}

/-- `b43` finishes the claim and calls `ladder`; `b44` rejects a zero tag. -/
theorem ladder_b43 (h : Parts a s layout target coefficients point slices cs z value m0)
    (hp : Placed code k) (hlad : Spec (Labels.label NativeRustcVmX64.Vm.Ladder.entryLabel) LadderPre LadderPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b43Offset))
    (hA : AtB43 a s layout target cs value m0 st.data)
    (cont : ∀ ls st', st'.pc = Host.addrOf (k + b45Offset) →
      AtB45 a s layout target cs value ls m0 st'.data →
      Eventually (step1 Host.exe) (Goal a s layout target coefficients point cs z value m0) st') :
    Eventually (step1 Host.exe) (Goal a s layout target coefficients point cs z value m0) st := by
  have hok := hA.ok
  have hl := (h.ins _ mem_lay).1
  have hbytes : NativeRustcVm.Layout.layoutBytes = lit% layoutBytes := rfl
  simp only [hbytes] at hl
  have hlay := hok.lay h
  have hwf1 : ∀ ret, (frameEnv m0 st.data 608 [(layA m0, 24)] (fun _ ↦ 0) ret).WF := fun _ ↦
    hok.wf1 h (fun i hi ↦ hl.1.1 i (by omega))
      (NativeRustcVm.NoWrap.mono hl.1.2 (by omega))
      (NativeRustcVm.Apart.mono hl.2 le_rfl (Nat.add_le_add_left (by omega) _) le_rfl le_rfl)
  have hm1 : ∀ ret, Match (frameEnv m0 st.data 608 [(layA m0, 24)] (fun _ ↦ 0) ret) layS st.data :=
    fun _ ↦ match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hok.fr.rsp_eval, trivial⟩ trivial trivial
      ⟨by show reg st.data .r15 = _
          rw [hA.r15, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl, trivial⟩
  have hlog : ∀ ret, (frameEnv m0 st.data 608 [(layA m0, 24)] (fun _ ↦ 0) ret).load 1 16 8 =
      layout.stackLog.toUInt64.toBitVec := fun _ ↦ load_ofMachine (r := 1) rfl hlay.stack_log
  refine h.run hp b43_in_code (List.cons_ne_nil _ _) hpc hok (hwf1 _) (hm1 _) run_b43 (o := 0)
    (by decide +kernel) (by decide +kernel) fun st1 hok1 hs1 hm1' hpc1 ↦ ?_
  have hout1 := Outs.keep h hA.out (hm1'.kept (hwf1 _)) (h.blk_stack hs1)
  have hfwL := FW.block_os (hwf1 _) hm1' rfl hA.fw.left [48, 56, 64, 80, 112] rfl (by decide +kernel)
  have hbw : FW st1.data.dmem m0 (basisW m0 layout cs) := by
    refine FW.cons (fw_copy hm1' (o' := 88) (by omega) (by decide +kernel) hA.fw (by simp [fwA]))
      (FW.cons (fw_copy hm1' (o' := 96) (by omega) (by decide +kernel) hA.fw (by simp [fwA]))
      (FW.cons (fw_reg hm1' (by omega) (r := .r15) (by decide +kernel) hA.r15)
      (FW.cons (fw_copy hm1' (o' := 64) (by omega) (by decide +kernel) hA.fw (by simp [fwA, fwL]))
      (FW.cons (fw_copy hm1' (o' := 56) (by omega) (by decide +kernel) hA.fw (by simp [fwA, fwL]))
      (FW.cons (fw_copy hm1' (o' := 104) (by omega) (by decide +kernel) hA.fw (by simp [fwA]))
      (FW.one (fw_reg hm1' (by omega) (r := .r14) (by decide +kernel) hA.r14)))))))
  have hlp := ew_loads (r := 0) (o := 392) (rs := [(fb m0, 616), (layA m0, 24)])
    (vs := fun _ ↦ 0) (ret := (Host.addrOf (k + b43Offset + b43.length)).toBitVec) rfl hA.product
  have hclaim : FW st1.data.dmem m0 (claimW (claimOf s layout target cs value)) := by
    have w0 := fw_write hm1' (o := 24) (v := .bin .xor .W64 (.reg .r12) (.load 0 392 8))
      (by omega) (by decide +kernel)
    have w1 := fw_write hm1' (o := 32) (v := .bin .xor .W64 (.reg .rbp) (.load 0 400 8))
      (by omega) (by decide +kernel)
    have w2 := fw_write hm1' (o := 40) (v := .bin .xor .W64 (.reg .rbx) (.load 0 408 8))
      (by omega) (by decide +kernel)
    let e := frameEnv m0 st.data 608 [(layA m0, 24)] (fun _ ↦ 0)
      (Host.addrOf (k + b43Offset + b43.length)).toBitVec
    rw [eval_xor64, show (Sym.reg .r12).eval e = _ from hA.r12,
      show (Sym.load 0 392 8).eval e = _ from hlp.1] at w0
    rw [eval_xor64, show (Sym.reg .rbp).eval e = _ from hA.rbp,
      show (Sym.load 0 400 8).eval e = _ from hlp.2.1] at w1
    rw [eval_xor64, show (Sym.reg .rbx).eval e = _ from hA.rbx,
      show (Sym.load 0 408 8).eval e = _ from hlp.2.2] at w2
    let c := claimOf s layout target cs value
    let p := accOf s layout target cs value (1 + placedOf layout cs cs.size)
    rw [show (c + p).c0 = c.c0 ^^^ p.c0 from rfl, xor_finish] at w0
    rw [show (c + p).c1 = c.c1 ^^^ p.c1 from rfl, xor_finish] at w1
    rw [show (c + p).c2 = c.c2 ^^^ p.c2 from rfl, xor_finish] at w2
    exact FW.cons w0 (FW.cons w1 (FW.one w2))
  have e1_rdi : reg st1.data .rdi = win m0 184 := (hm1'.regs .rdi _ rfl).trans (eval_ptr0 184)
  have e1_rbx : reg st1.data .rbx = layout.stackLog.toUInt64.toBitVec :=
    (hm1'.regs .rbx _ rfl).trans (hlog _)
  have e1_rsi : (reg st1.data .rsi).toNat = layout.stackLog := by
    rw [show reg st1.data .rsi = _ from hm1'.regs .rsi _ rfl]
    show ((frameEnv m0 st.data 608 _ (fun _ ↦ 0) _).load 1 16 8).toNat = _
    rw [hlog]
    exact u64n hlay.stack_log_lt
  have e1_rdx : reg st1.data .rdx = reg m0 .rdx := by
    rw [show reg st1.data .rdx = _ from hm1'.regs .rdx _ rfl]
    exact fw_load hA.fw (o := 112) (v := UInt64.ofBitVec (reg m0 .rdx)) (by simp [fwA, fwL])
  have hN : 608 + ladderStack ≤ verifyStackedOpeningStack := by rw [stack_eq]; decide
  have hpre : LadderPre st1.data := by
    unfold LadderPre
    rw [e1_rdi]
    have hw := hok1.win_in h (lo := 184) (n := 184) (by omega) (by omega) hN
    exact ⟨hok1.stackOk h hN, hok1.rodataAt h hN, hw.1, hw.2,
      fun t ↦ h.win_apart (lo := 184) (n := 184) (by omega) (RodataAt.apart h.wt.2.2.1 t)⟩
  refine call_then (P := LadderPre) (Q := LadderPost) hpc1 hlad hpre
    fun st2 hpc2 hrsp2 ⟨hlat, hch, hsv⟩ ↦ ?_
  rw [e1_rdi, e1_rsi, e1_rdx] at hlat
  have hch' : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem
      (fun q ↦ NativeRustcVm.InRange (win m0 184) 184 q ∨
        NativeRustcVm.InRange (stackBelow st1.data ladderStack) ladderStack q) := by
    unfold Changes at hch
    rw [e1_rdi] at hch
    exact hch
  obtain ⟨hok2, hs2⟩ := hok1.callWin h hsv hrsp2 hN (lo := 184) (n := 184) (by omega) hch'
  have hout2 := Outs.keep h hout1 hsv.2 hs2
  have hfw2 := FW.callWin h hok1 hN (by omega) hch' ((hfwL.append hclaim).append hbw)
    (fun p hp ↦ by
      have hm : p.1 ∈ [48, 56, 64, 80, 112, 24, 32, 40, 128, 136, 144, 152, 160, 168, 176] :=
        List.mem_map.mpr ⟨p, hp, rfl⟩
      exact (by decide : ∀ x ∈ [48, 56, 64, 80, 112, 24, 32, 40, 128, 136, 144, 152, 160, 168, 176],
        x + 8 ≤ 184 ∨ 184 + 184 ≤ x) _ hm)
    (le_of_map [48, 56, 64, 80, 112, 24, 32, 40, 128, 136, 144, 152, 160, 168, 176] rfl (by decide))
  refine h.run hp b44_in_code (List.cons_ne_nil _ _)
    (by rw [hpc2, Nat.add_assoc, b43_next]) hok2 (vars := fun _ ↦ 0) (hok2.wf0 h)
    hok2.m_reg run_b44 (o := 8) (by decide +kernel) (by decide) fun st3 hok3 _ hm3 hpc3 ↦ ?_
  have hd3 := hm3.dmem_eq (hok2.wf0 h) rfl
  simp only [PcOk] at hpc3
  cases hls : Whir.ladder layout.stackLog (reg m0 .rdx).toNat with
  | none =>
    rw [hls] at hlat
    have hl1 := load1_of_tag (env := frameEnv m0 st2.data 608 [] (fun _ ↦ 0)
      (Host.addrOf (k + b44Offset + b44.length)).toBitVec) (r := 0) (o := 184) (Or.inl rfl) hlat
    have hc : (SBool.cmp .eq .W8 (.load 0 184 1) (.lit 0)).eval (frameEnv m0 st2.data 608 []
        (fun _ ↦ 0) (Host.addrOf (k + b44Offset + b44.length)).toBitVec) = true := by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, hl1]; decide
    rw [hc] at hpc3
    simp only [↓reduceIte] at hpc3
    rw [hp.label label_41_at] at hpc3
    refine fail_b51 h hp hpc3 hok3 ?_
    unfold runOf
    rw [vso_run _ _ _ (size_claims_le h.n_le target point coefficients z value), hls]
    rfl
  | some ls =>
    rw [hls] at hlat
    have hl1 := load1_of_tag (env := frameEnv m0 st2.data 608 [] (fun _ ↦ 0)
      (Host.addrOf (k + b44Offset + b44.length)).toBitVec) (r := 0) (o := 184) (Or.inr rfl) hlat.1
    have hc : (SBool.cmp .eq .W8 (.load 0 184 1) (.lit 0)).eval (frameEnv m0 st2.data 608 []
        (fun _ ↦ 0) (Host.addrOf (k + b44Offset + b44.length)).toBitVec) = false := by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, hl1]; decide
    rw [hc] at hpc3
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc3
    refine cont ls st3 (by rw [hpc3, Nat.add_assoc, b44_next])
      ⟨hok3, hd3.symm ▸ hout2, hd3.symm ▸ hfw2, ?_, hls, hd3.symm ▸ hlat⟩
    exact (regKeep hm3 .rbx rfl).trans ((hsv.1 .rbx rfl).trans e1_rbx)

end

end NativeRustcVmX64.Whir.VerifyStackedOpening
