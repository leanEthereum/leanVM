module

public import X86.Pilot.WhirCommitPDTXDKit2
public import X86.Pilot.WhirCommitPDTXWalks
public import X86.Pilot.WhirCommitPDTB
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: the blocks' and the rows' `free`

`xF` (`XFOk`): from `D507`, `x507` (the blocks' capacity `2^split` is not zero) and `free` of the blocks' `Vec`, to
`F511`. `xG` (`XGOk`): from `F511`, `x511`: `free` of the rows' block when their capacity is not zero, to `F516`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The blocks' `free`**: `x507`. -/
theorem tXF {SX k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hSX : 296 ≤ SX) (hS : stack + 304 ≤ SX) {m : MachineData} (hpre : Pre SX m) {p q : BitVec 64}
    {st : MachineState} (hD : D507 SX k m p q st) : Eventually stepX (F511 SX k m p) st := by
  have g := geo hpre (by omega)
  have hx := hD.xr
  have hk := hx.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hD.rsp.trans (G_B0 m)
  have hld := (cwN hpre).ld
  have hsp : (argsOf m).split ≤ (argsOf m).ld := by
    have := hpre.lirl; unfold Args.split; split <;> omega
  have hnb : (argsOf m).nbk ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) (by omega)
  have hnb0 : 0 < (argsOf m).nbk := Nat.two_pow_pos _
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 511)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E V0 st.data := by match_with using [V0] [hrsp] [hz0]
  have l24 : E.load 0 24 8 = BitVec.ofNat 64 (argsOf m).nbk := by
    rw [load_eq rfl hBm (by omega), show (24 : Nat) = 8 + 16 from rfl, ← fwB]; exact hD.w8
  ok_split w507_ok with cs0 k0 rsp0 mem0 rg0 cs1 k1 rdi1 rsp1 ret1 ww1 rg1
  wc_open hp x507 hwf hD.pc hm [] as st1 hm1 hc1 hpc1
  · -- no blocks: refuted
    exfalso
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, l24, CmpOp.apply, low_W64, beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [tnl (by omega), tnl (by decide)] at this
    omega
  · -- the blocks' `free`
    obtain ⟨hf1, hk1, hcf1, hlv1⟩ := walk_ret hpre (by omega) hx.fx.cf hm1 hwf ww1 rfl rfl
    have hq1 : Blk m.dmem st1.data.dmem q (32 * (argsOf m).nbk) := hD.qb.keep hk1 (hlv1 _)
    refine xr_free hpre hSX hS hfree hcf1 hpc1 ((reg_of hm1 rsp1).trans (eval_ptr (sz := 1168) rfl 8)) hq1
      (by omega) (by rw [reg_of hm1 rdi1]; exact hD.rbx) fun st' hpc' hsp' hcf' hf' hk' hlv' hcs hrgF => .done _ ?_
    have hfc : SameOutside st.data.dmem st'.data.dmem (fun x => InRange q (32 * (argsOf m).nbk) x ∨
        LoW SX m st.data.dmem x) := (hf1.trans hf').mono fun x hx' => by
      rcases hx' with h | h | h
      · exact .inr h
      · exact .inl h
      · exact .inr (lo_back hk1 h)
    obtain ⟨hxr, fK⟩ := hx.free hpre (by omega) hcf' hD.qb hD.qp hD.qL hD.qR hfc
      (fun x hx' hm' => hk' x hx' (hk1 x hm')) (fun x hx' hm' => (hlv' x hx' (hk1 x hm')).trans (hlv1 x))
      (hrgF ∘ rgOf hlv1 hk1)
    have hcs1 : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
      reg_cs hm1 cs1 hr
    refine ⟨hpc', hxr, hsp', ?_, ?_⟩
    · rw [hcs .rbp rfl, hcs1 .rbp rfl]; exact hD.rbp
    · rw [hcs .r13 rfl, hcs1 .r13 rfl, fK 176 (by omega)]; exact hD.r13

/-- **`XFOk`**: `tXF`. -/
theorem xF {SX k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hSX : 296 ≤ SX) (hS : stack + 304 ≤ SX) : XFOk SX k :=
  fun _ hpre _ _ _ hD => tXF hp hfree hSX hS hpre hD

/-- **The rows' `free`**: `x511`. -/
theorem tXG {SX k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hSX : 296 ≤ SX) (hS : stack + 304 ≤ SX) {m : MachineData} (hpre : Pre SX m) {p : BitVec 64}
    {st : MachineState} (hF : F511 SX k m p st) : Eventually stepX (F516 SX k m p) st := by
  have g := geo hpre (by omega)
  have hx := hF.xr
  have hk := hx.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hF.rsp.trans (G_B0 m)
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 516)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E V0 st.data := by match_with using [V0] [hrsp] [hz0]
  have l128 : E.load 0 128 8 = fw m st.data.dmem 112 := by
    rw [load_eq rfl hBm (by omega), show (128 : Nat) = 112 + 16 from rfl, ← fwB]
  have l136 : E.load 0 136 8 = fw m st.data.dmem 120 := by
    rw [load_eq rfl hBm (by omega), show (136 : Nat) = 120 + 16 from rfl, ← fwB]
  ok_split w511_ok with cs0 k0 rsp0 mem0 rg0 cs1 k1 rdi1 rsp1 ret1 ww1 rg1
  wc_open hp x511 hwf hF.pc hm [] as st1 hm1 hc1 hpc1
  · -- no rows' block
    have hnil : x511.S0.mem = [] := by
      cases h : x511.S0.mem with
      | nil => rfl
      | cons a l => rw [h] at mem0; simp at mem0
    have hw0 : writesWithin x511.S0 [] = true := by unfold writesWithin; rw [hnil]; rfl
    obtain ⟨hf1, hk1, hcf1, hlv1⟩ := walk_ret hpre (by omega) hx.fx.cf hm1 hwf hw0 rfl rfl
    obtain ⟨hxr, fK⟩ := hx.toXR.keepR hpre (by omega) hcf1 (Rf := fun _ => False) (fun _ h => h.elim)
      (fun _ h => h.elim) (fun _ h => h.elim) (hf1.mono fun _ h => .inr h) (fun x _ hm' => hk1 x hm')
      (fun x _ _ => hlv1 x) (rgOf hlv1 hk1)
    have hcs0 : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
      reg_cs hm1 cs0 hr
    refine .done _ ⟨hpc1, hxr, (reg_of hm1 rsp0).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm), ?_, ?_⟩
    · rw [hcs0 .rbp rfl]; exact hF.rbp
    · rw [hcs0 .r13 rfl, fK 176 (by omega)]; exact hF.r13
  · -- the rows' `free`
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, l128, CmpOp.apply, low_W64, beq_eq_false_iff_ne,
      ne_eq] at h
    have h0 : (fw m st.data.dmem 112).toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have hrb := hx.rbk h0
    obtain ⟨hf1, hk1, hcf1, hlv1⟩ := walk_ret hpre (by omega) hx.fx.cf hm1 hwf ww1 rfl rfl
    have hr1 : Blk m.dmem st1.data.dmem (fw m st.data.dmem 120) (8 * (fw m st.data.dmem 112).toNat) :=
      hrb.keep hk1 (hlv1 _)
    refine xr_free hpre hSX hS hfree hcf1 hpc1 ((reg_of hm1 rsp1).trans (eval_ptr (sz := 1168) rfl 8)) hr1
      (by omega) (by rw [reg_of hm1 rdi1]; exact l136) fun st' hpc' hsp' hcf' hf' hk' hlv' hcs hrgF => .done _ ?_
    have hfc : SameOutside st.data.dmem st'.data.dmem (fun x =>
        InRange (fw m st.data.dmem 120) (8 * (fw m st.data.dmem 112).toNat) x ∨ LoW SX m st.data.dmem x) :=
      (hf1.trans hf').mono fun x hx' => by
        rcases hx' with h | h | h
        · exact .inr h
        · exact .inl h
        · exact .inr (lo_back hk1 h)
    obtain ⟨hxr, fK⟩ := hx.toXR.free hpre (by omega) hcf' hrb (hx.rp h0) (hx.rl h0) hfc
      (fun x hx' hm' => hk' x hx' (hk1 x hm')) (fun x hx' hm' => (hlv' x hx' (hk1 x hm')).trans (hlv1 x))
      (hrgF ∘ rgOf hlv1 hk1)
    have hcs1 : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
      reg_cs hm1 cs1 hr
    refine ⟨hpc', hxr, hsp', ?_, ?_⟩
    · rw [hcs .rbp rfl, hcs1 .rbp rfl]; exact hF.rbp
    · rw [hcs .r13 rfl, hcs1 .r13 rfl, fK 176 (by omega)]; exact hF.r13

/-- **`XGOk`**: `tXG`. -/
theorem xG {SX k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hSX : 296 ≤ SX) (hS : stack + 304 ≤ SX) : XGOk SX k :=
  fun _ hpre _ _ hF => tXG hp hfree hSX hS hpre hF

end

end

end X86.Pilot.WhirCommit
