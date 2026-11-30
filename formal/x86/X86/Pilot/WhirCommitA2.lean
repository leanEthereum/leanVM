module

public import X86.Pilot.WhirCommitA0
public import X86.Pilot.Permute
public import X86.Pilot.HasherUpdate
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the keccak loop

`zero_prefix_state(zb)`: a turn (`kTurn`, `keccak_f` on the state at `G + 336`, from RSP `G - 8`, its 288 bytes of
stack below that in the window) and the back edge (`kBack`, R12 counted down: the next head, or after the last turn
the hasher's copy, `toH50`).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Keccak X86.Code.F.Whir_commit_words
open X86.Pilot.WhirCommitWalks X86.Pilot.HashManyCall
open X86.Pilot.KeccakF (tbl rcL rcBytes lanesAt)

@[expose] public section

/-- `keccak_f`'s label. -/
def kfL : Label := "_RNvCs2PBT4gprX9H_9keccak2568keccak_f"

section
variable [XHost] [AllocModel]

/-- `zb` below `2^61`. -/
theorem zb_lt {SX : Nat} {m : MachineData} (hpre : Pre SX m) : (argsOf m).zb < 2 ^ 61 := by
  have an := argN hpre
  have := an.lw8
  unfold Args.zb
  omega

/-- The round constants keep their bytes. -/
theorem rc_keep {SX : Nat} {m d : MachineData} (hpre : Pre SX m) (hfx : Fx SX m d) :
    BytesAt d.dmem (tbl rcL) rcBytes := by
  have t := hpre.tabs
  have hl : rcBytes.length = 192 := rc_len
  refine BytesAt.keep t.rcAt hfx.fr fun i hi hx => ?_
  rw [hl] at hi
  rcases hx with hx | hx | hx
  · exact hpre.tW.rc.symm.notIn0 hpre.wNw t.rcNw (by omega) hi hx
  · exact hpre.tG.rc.symm.notIn0 base_nw t.rcNw (Nat.le_refl _) hi hx
  · have := t.rcAt i (by rw [hl]; exact hi)
    rw [hx] at this
    cases this

/-- **A turn**: `keccak_f` on the state, to `C40`. -/
theorem kTurn {SX k : Nat} (hp : Placed code k) (hkf : Spec (Labels.label kfL) Permute.Pre Permute.Post)
    (hSX : 296 ≤ SX) : KTurnOk SX k := by
  intro m hpre j st hK
  have g := geo hpre (by omega)
  have hk := hK.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hK.kr.rsp.trans (G_B0 m)
  have hrbx : st.data.regs.get64 .rbx = B0 m + BitVec.ofNat 64 352 := hK.rbx.trans (G_off m 336)
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 40)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E S36 st.data := by match_with using [S36] [hrsp, hrbx] [hz0]
  ok_split w36_ok with kp rbx1 rdi1 rsp1 ret1 ww1 rg1
  wc_open hp w36 hwf hK.pc hm [] as st1 hm1 hc1 hpc1
  obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hK.fx hm1 hwf ww1 rfl rfl rfl rfl rfl
  have ha : KeccakF.a st1.data = B0 m + BitVec.ofNat 64 352 := by
    unfold KeccakF.a; rw [reg, reg_of hm1 rdi1]; exact eval_ptr (sz := 1168) rfl 352
  have hs1 : rspOf st1.data = B0 m + BitVec.ofNat 64 8 := (reg_of hm1 rsp1).trans (eval_ptr (sz := 1168) rfl 8)
  have hrs : (rspOf st1.data).toNat = (B0 m).toNat + 8 := by rw [hs1]; exact frame_nat hBn (by decide)
  have eG : Permute.G st1.data = B0 m - BitVec.ofNat 64 280 := by
    unfold Permute.G; rw [hs1]; bv_omega
  have hgn : (B0 m - BitVec.ofNat 64 280).toNat = (B0 m).toNat - 280 := toNat_below (by omega_only [g.hB, g.sp, hSX])
  have k1 := hfx1.cf.kept
  obtain ⟨gM, gN⟩ := part_ok hpre.wMap hpre.wNw k1 (b := B0 m - BitVec.ofNat 64 280) (n := 296)
    (by omega_only [hgn, g.hB, g.hW, g.sp, hSX]) (by omega_only [hgn, g.hB, g.hW, g.sp, hSX])
  obtain ⟨aM, aN⟩ := frame_part (frame_ok hpre (by omega) k1).1 hBn (Kept.refl _) (o := 352) (n := 200)
    (by decide) (by decide)
  have e352 := frame_nat hBn (o := 352) (by decide)
  have t := hpre.tabs
  have rW := hpre.tW.rc
  have rN := t.rcNw
  unfold Apart at rW
  unfold NoWrap at rN
  have hP : Permute.Pre st1.data := by
    refine ⟨by rw [ha]; exact aM, by rw [ha]; exact aN, by omega_only [hrs, g.hB, g.sp, hSX], by rw [eG]; exact gM,
      by rw [eG]; exact gN, ?_, rc_keep hpre hfx1, t.rcNw, ?_, ?_⟩
    · rw [ha, eG]; unfold Apart; omega_only [e352, hgn, g.hB, g.sp, hSX]
    · rw [ha]; unfold Apart; omega_only [rW, rN, e352, g.hB, g.hW, g.sp, hSX]
    · rw [eG]; unfold Apart; omega_only [rW, rN, hgn, g.hB, g.hW, g.sp, hSX]
  have hX : ∀ q, InRange (B0 m + BitVec.ofNat 64 352) 200 q ∨ InRange (B0 m - BitVec.ofNat 64 280) 288 q →
      CalleeW SX m q := fun q h => by
    unfold CalleeW
    rcases h with h | h
    · rw [inRange_iff (by omega_only [e352, hBn']), e352] at h; omega_only [h, g.hB, g.hW, g.sp, hSX]
    · rw [inRange_iff (by omega_only [hgn, g.hB, g.sp, hSX, g.w0, g.hW]), hgn] at h
      omega_only [h, g.hB, g.hW, g.sp, hSX]
  refine CallFrame.step hfx1.cf hpc1 hkf hP (X := fun q => InRange (B0 m + BitVec.ofNat 64 352) 200 q ∨
    InRange (B0 m - BitVec.ofNat 64 280) 288 q) (fun d' hq => ⟨hq.2.1.mono fun q h => by
      rw [ha, eG] at h; exact h, hq.2.2⟩) (ws_notX hBn hX) fun st' hpc' hsp' hq hcf' hcs => .done _ ?_
  obtain ⟨hlan, hf0, hsv⟩ := hq
  have hf' : SameOutside st1.data.dmem st'.data.dmem (fun q => InRange (B0 m + BitVec.ofNat 64 352) 200 q ∨
      InRange (B0 m - BitVec.ofNat 64 280) 288 q) := hf0.mono fun q h => by rw [ha, eG] at h; exact h
  have hfx' := hfx1.callW hpre (by omega) hcf' hf' hX
  have hA : KeccakF.A st1.data = Args.permN j := by
    unfold KeccakF.A
    rw [ha]
    refine HasherUpdate.lanesAt_eq fun l hl => ?_
    have h0 := hK.st l hl
    unfold fw at h0
    rw [G_off, show 336 + 8 * l + 16 = 352 + 8 * l by omega, add_ofNat_add] at h0
    rw [← h0]
    refine hf1.word fun i hi ⟨p, hp, h1, h2⟩ => ?_
    simp only [List.mem_singleton] at hp
    subst hp
    rw [← add_ofNat_add, ← add_ofNat_add, frame_nat hBn (by omega_only [hl, hi])] at h1 h2
    dsimp only at h1 h2
    omega_only [h1, h2, hi]
  have hkp : ∀ r, r ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] →
      calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r := fun r hr hc =>
    (hcs r hc).trans (reg_all hm1 kp hr)
  refine ⟨hpc', hfx', ⟨?_, (hkp .r13 (by simp) rfl).trans hK.kr.r13, (hkp .r14 (by simp) rfl).trans hK.kr.r14,
    (hkp .r15 (by simp) rfl).trans hK.kr.r15, (hkp .rbp (by simp) rfl).trans hK.kr.rbp⟩, hK.lt,
    (hcs .rbx rfl).trans ((reg_of hm1 rbx1).trans ((eval_ptr (sz := 1168) rfl 352).trans (G_off m 336).symm)),
    (hkp .r12 (by simp) rfl).trans hK.r12, fun l hl => ?_⟩
  · rw [hsp', hs1, G_B0, BitVec.add_assoc]; rfl
  · unfold fw
    have := hlan l hl
    rw [ha, hA] at this
    rw [G_off, show 336 + 8 * l + 16 = 352 + 8 * l by omega, add_ofNat_add, this]
    rfl


omit [XHost] [AllocModel] in
/-- `R12 - 1` on a count `1 <= n`. -/
theorem dec_eval [Labels] (E : Env) {n : Nat} (h : E.regs .r12 = BitVec.ofNat 64 n) (h1 : 1 ≤ n) (h2 : n < 2 ^ 64) :
    (Sym.bin .sub .W64 (.reg .r12) (.lit 1)).eval E = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h, BitVec.toNat_sub, BitVec.toNat_ofNat]
  show (2 ^ 64 - 1 % 2 ^ 64 + n % 2 ^ 64) % 2 ^ 64 = (n - 1) % 2 ^ 64
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64),
    show 2 ^ 64 - 1 + n = n - 1 + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)]

omit [XHost] [AllocModel] in
/-- The back edge's test. -/
theorem decz_eval [Labels] (E : Env) {n : Nat} (h : E.regs .r12 = BitVec.ofNat 64 n) (h1 : 1 ≤ n) (h2 : n < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r12) (.lit 1)) (.lit 0)).eval E = decide (n = 1) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rw [dec_eval E h h1 h2]
  show (BitVec.ofNat 64 (n - 1) == BitVec.ofNat 64 0) = decide (n = 1)
  by_cases hn : n = 1
  · subst hn; rfl
  · have hne : BitVec.ofNat 64 (n - 1) ≠ BitVec.ofNat 64 0 := fun he => by
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)] at this
      exact hn (by omega)
    simp [hne, hn]

/-- **The back edge**: the next head, or after the last turn the hasher's copy. -/
theorem kBack {SX k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hSX : 296 ≤ SX) : KBackOk SX k := by
  intro m hpre j st hC
  have g := geo hpre (by omega)
  have hk := hC.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hC.kr.rsp.trans (G_B0 m)
  have hrbx : st.data.regs.get64 .rbx = B0 m + BitVec.ofNat 64 352 := hC.rbx.trans (G_off m 336)
  have hzl := zb_lt hpre
  have hlt := hC.lt
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 50)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E S40 st.data := by match_with using [S40] [hrsp, hrbx] [hz0]
  have hdz := decz_eval E (n := (argsOf m).zb - j) hC.r12 (by omega) (by omega)
  have hst : ∀ (d : MachineData) (lim : List (Nat × Nat × Nat)), SameOutside st.data.dmem d.dmem
      (fun q => ∃ p ∈ lim, (B0 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + p.2.2) →
      lim.all (fun p => decide (p.2.2 ≤ 352)) = true → StAt m d.dmem 336 (Args.permN (j + 1)) := by
    intro d lim hf hs l hl
    rw [← hC.st l hl]
    unfold fw
    refine hf.word fun i hi ⟨p, hp, h1, h2⟩ => ?_
    have := List.all_eq_true.mp hs p hp
    simp only [decide_eq_true_eq] at this
    rw [G_off, ← add_ofNat_add, frame_nat hBn (by omega_only [hl, hi])] at h1 h2
    omega_only [h1, h2, this]
  ok_split w40_ok with k0 rbx0 rsp0 r120 mem0 rg0 k1 rbx1 rdx1 rsi1 rdi1 rsp1 r121 ret1 ww1 rg1
  wc_open hp w40 hwf hC.pc hm [] as st1 hm1 hc1 hpc1
  · -- the next head
    have h1 : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .r12) (.lit 1)) (.lit 0))).eval E = true := hc1.1
    rw [SBool.eval, hdz] at h1
    have h1' : ¬((argsOf m).zb - j = 1) := by simpa using h1
    have ww0 : writesWithin w40.S0 [] = true := by
      unfold writesWithin; rw [mem0]; rfl
    obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hC.fx hm1 hwf ww0 rfl rfl rfl rfl rfl
    have hkp : ∀ r, r ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k0 hr
    exact .done _ (.inl ⟨hpc1, hfx1, ⟨(reg_of hm1 rsp0).trans (hrsp.symm.trans hC.kr.rsp),
      (hkp .r13 (by simp)).trans hC.kr.r13, (hkp .r14 (by simp)).trans hC.kr.r14,
      (hkp .r15 (by simp)).trans hC.kr.r15, (hkp .rbp (by simp)).trans hC.kr.rbp⟩, by omega,
      (reg_of hm1 rbx0).trans ((eval_ptr (sz := 1168) rfl 352).trans (G_off m 336).symm),
      (reg_of hm1 r120).trans ((dec_eval E hC.r12 (by omega) (by omega)).trans (by congr 1)),
      hst _ [] hf1 rfl⟩)
  · -- the last turn: the copy
    have h1 : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .r12) (.lit 1)) (.lit 0))).eval E = false := hc1.1
    rw [SBool.eval, hdz] at h1
    have h1' : (argsOf m).zb - j = 1 := by simpa using h1
    have hj : j + 1 = (argsOf m).zb := by omega
    obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hC.fx hm1 hwf ww1 rfl rfl rfl rfl rfl
    have hkp : ∀ r, r ∈ [Reg64.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k1 hr
    refine Eventually.mono (toH50 hmc hpre hSX hfx1 hpc1
      ((reg_of hm1 rdi1).trans ((eval_ptr (sz := 1168) rfl 880).trans (G_off m 864).symm))
      ((reg_of hm1 rsi1).trans ((eval_ptr (sz := 1168) rfl 352).trans (G_off m 336).symm))
      ((reg_of hm1 rdx1).trans rfl) ((reg_of hm1 rsp1).trans (eval_ptr (sz := 1168) rfl 8))
      ((hkp .r13 (by simp)).trans hC.kr.r13) ((hkp .r14 (by simp)).trans hC.kr.r14)
      ((hkp .r15 (by simp)).trans hC.kr.r15) ((hkp .rbp (by simp)).trans hC.kr.rbp)
      ((reg_of hm1 rbx1).trans ((eval_ptr (sz := 1168) rfl 880).trans (G_off m 864).symm))
      ((reg_of hm1 r121).trans ((eval_ptr (sz := 1168) rfl 352).trans (G_off m 336).symm)) ?_) fun _ h => .inr h
    unfold Args.hst
    rw [← hj]
    exact hst _ _ hf1 rfl
end

end

end X86.Pilot.WhirCommit
