module

public import X86.Pilot.WhirCommitPDTXH1
public import X86.Pilot.DispatchAlloc
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: the levels' `malloc`

`N521`: back from `malloc(24)`, the levels' block at RAX = `r` (`Blk`, apart from the leaves' and the codeword's),
`cwLen` at `G + 88`. `hMal`: from `F516`, `x516` and `malloc` (libc's contract), to `N521`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Back from the levels' `malloc`**: the block at RAX = `r`. -/
structure N521 (SX k : Nat) (m : MachineData) (p r : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 521)
  xr : XR SX m p st.data
  rsp : rspOf st.data = G m
  w88 : fw m st.data.dmem 88 = BitVec.ofNat 64 (argsOf m).cwLen
  rb : Blk m.dmem st.data.dmem r 24
  apL : Apart r 24 (fw m st.data.dmem 176) (32 * 2 ^ (argsOf m).ld)
  apC : Apart r 24 p (32768 * (argsOf m).items)
  rax : st.data.regs.get64 .rax = r
  r13 : st.data.regs.get64 .r13 = fw m st.data.dmem 176
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 24
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).cwLen

/-- **The levels' `malloc`**: `x516`, then `malloc(24)`. -/
theorem hMal {SX k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost))
    (hSX : 296 ≤ SX) (hS : stack + 304 ≤ SX) {m : MachineData} (hpre : Pre SX m) {p : BitVec 64}
    {st : MachineState} (hF : F516 SX k m p st) : Eventually stepX (fun st' => ∃ r, N521 SX k m p r st') st := by
  have g := geo hpre (by omega)
  have hx := hF.xr
  have hk := hx.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hF.rsp.trans (G_B0 m)
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 521)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E V0 st.data := by match_with using [V0] [hrsp] [hz0]
  ok_split WhirCommitPDTWalks.w516_ok with k0 di0 sp0 r140 ret0 m104 ww0 rg0
  wc_open hp x516 hwf hF.pc hm [] as st1 hm1 hc1 hpc1
  obtain ⟨hx1, hf1⟩ := XR.walk hpre (by omega) hx hm1 hwf ww0 rfl rfl rfl (by decide)
  have hk1 := hx1.fx.cf.kept
  have e8 : (B0 m + BitVec.ofNat 64 8).toNat = (B0 m).toNat + 8 := frame_nat hBn (by decide)
  have hs1 : rspOf st1.data = B0 m + BitVec.ofNat 64 8 := (reg_of hm1 sp0).trans (eval_ptr (sz := 1168) rfl 8)
  have hW : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
      (loadSym x516.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg0]; rfl) rfl ho
  have h88 : fw m st1.data.dmem 88 = BitVec.ofNat 64 (argsOf m).cwLen := by
    rw [fwB, hW 104 (by omega), m104]; exact hF.rbp
  have f176 : fw m st1.data.dmem 176 = fw m st.data.dmem 176 := hf1.word fun j hj hx' => by
    obtain ⟨r, hr, h1, h2⟩ := hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [frame_word_nat hBn (by omega) hj] at h1 h2
    rcases hr with rfl | rfl <;> simp only at h1 h2 <;> omega
  have hkp : ∀ r, r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] →
      st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k0 hr
  have hdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 24 := reg_of hm1 di0
  have h14 : st1.data.regs.get64 .r14 = BitVec.ofNat 64 24 := reg_of hm1 r140
  have hwa : (B0 m + BitVec.ofNat 64 8 - BitVec.ofNat 64 stack).toNat = (B0 m).toNat + 8 - stack := by
    rw [toNat_below (by rw [e8]; omega_only [g.hB, g.sp, hS]), e8]
  have eWin : win st1.data = B0 m + BitVec.ofNat 64 8 - BitVec.ofNat 64 stack := by unfold win; rw [hs1]
  obtain ⟨wM, wN⟩ := part_ok hpre.wMap hpre.wNw hk1 (b := B0 m + BitVec.ofNat 64 8 - BitVec.ofNat 64 stack)
    (n := stack + 8) (by omega_only [hwa, g.hB, g.hW, g.sp, hS]) (by omega_only [hwa, g.hB, g.hW, g.sp, hS])
  have hP : MallocPre st1.data := by
    refine ⟨by rw [hs1, e8]; omega_only [g.hB, g.sp, hS], by rw [eWin]; exact wM, by rw [eWin]; exact wN, ?_,
      hx1.fx.cf.df.trans hpre.df⟩
    rw [eWin]; unfold Apart; rw [hwa]; omega_only [g.wG, g.hW, g.hB, g.sp, g.w0, hS]
  have hXq : ∀ d' : MachineData, MallocPost st1.data d' → reg d' .rax ≠ 0 →
      SameOutside st1.data.dmem d'.dmem (LoW SX m st1.data.dmem) := by
    intro d' hq' h0
    obtain ⟨-, hok, -⟩ := hq'
    obtain ⟨hF', -, -, hfr⟩ := hok h0
    refine hfr.mono fun q hq'' => ?_
    rcases hq'' with hq'' | hq'' | hq''
    · left
      obtain ⟨i, hi, rfl⟩ := DispatchAlloc.inRange_rep hq''
      exact hF'.2.1 i hi
    · exact .inr (.inl hq'')
    · rw [eWin, inRange_iff (by omega_only [hwa, g.hB, g.sp, hS, g.w0, g.hW]), hwa] at hq''
      exact .inr (.inr ⟨by omega_only [hq'', g.hB, g.hW, g.sp, hS], by omega_only [hq'', g.hB, g.hG, g.sp, hS]⟩)
  refine CallFrame.step hx1.fx.cf hpc1 hmal hP (X := LoW SX m st1.data.dmem)
    (fun d' hq' => ⟨hXq d' hq'.1 hq'.2, hq'.1.2.2⟩) (lo_ws hpre (by omega) hk1 fun _ h => h)
    fun st' hpc' hsp' hq' hcf' hcs => .done _ ⟨st'.data.regs.get64 .rax, ?_⟩
  have hf' := hXq _ hq'.1 hq'.2
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq'
  obtain ⟨hF', -, hadd, -⟩ := hok h0
  have hsz : (reg st1.data .rdi).toNat = 24 := by
    show (st1.data.regs.get64 .rdi).toNat = 24
    rw [hdi]; rfl
  rw [hsz] at hF' hadd
  have hlv : ∀ x, (st1.data.dmem.get? x).isSome → live st'.data.dmem x = live st1.data.dmem x := fun x hx' =>
    hadd.2 x fun e => by
      rw [e, ← BitVec.add_zero (reg st'.data .rax), hF'.2.1 0 (by decide)] at hx'
      exact absurd hx' (by decide)
  have hx2 := hx1.keep hpre (by omega) hcf' hf' hsv.2.1 hlv (fun x hx' => notXR_lo hpre (by omega) hx1 hx')
    fun r => Reg0Alloc.regInv_adds r hsv.2.1 (by decide) hF' hadd
  have fK : ∀ o, o + 8 ≤ 1152 → fw m st'.data.dmem o = fw m st1.data.dmem o := fun o ho =>
    fw_keep hf' (lo_fw hpre (by omega) hk1 ho)
  have hpos : 0 < 32 * 2 ^ (argsOf m).ld := by have := Nat.two_pow_pos (argsOf m).ld; omega
  have cn := cwN hpre
  refine ⟨hpc', hx2, ?_, by rw [fK 88 (by omega)]; exact h88,
    ⟨h0, hF'.1, hF'.2.2.1, hF'.2.2.2, fun j hj => ?_, hadd.1⟩, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · rw [hsp', hs1, G_B0, BitVec.add_assoc]; rfl
  · cases hm' : m.dmem.get? (reg st'.data .rax + BitVec.ofNat 64 j) with
    | none => rfl
    | some x =>
      have := hk1 _ (by rw [hm']; rfl)
      rw [hF'.2.1 j hj] at this
      exact absurd this (by decide)
  · rw [fK 176 (by omega)]
    exact fresh_apart hx1.lb.map hx1.lb.nw hF'.2.1 hpos (by decide)
  · exact fresh_apart hx1.db.map hx1.db.nw hF'.2.1 (by have := cn.c0; have := cn.it; omega) (by decide)
  · rw [hcs .r13 rfl, hkp .r13 (by simp), hF.r13, fK 176 (by omega), f176]
  · rw [hcs .r14 rfl, h14]
  · rw [hcs .rbp rfl, hkp .rbp (by simp), hF.rbp]

end

end

end X86.Pilot.WhirCommit
