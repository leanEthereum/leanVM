module

public import X86.Pilot.WhirCommitPBC
public import X86.Pilot.Memset
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: `s` cleared

`pbSet`: from `P96`, `w96` calls `memset(G + 336, 0, 504)` (its red zone below `G - 8`), to `P101`: RBX 0 and R14
504, as the walk of `s`'s powers starts.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitWalks

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Back from `memset`**: `NFix`, RBX 0, R14 504. -/
structure P101 (SX k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 101)
  fx : Fx SX m st.data
  nf : NFix m st.data.dmem
  rsp : rspOf st.data = G m
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 0
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 504
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 336

/-- **`s` cleared**: `w96` and `memset`. -/
theorem pbSet {SX k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m) {st : MachineState} (hP : P96 SX k m st) :
    Eventually stepX (P101 SX k m) st := by
  have g := geo hpre (by omega)
  have hk := hP.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hP.rsp.trans (G_B0 m)
  have hr12 : st.data.regs.get64 .r12 = B0 m + BitVec.ofNat 64 352 := by rw [hP.r12, G_off]
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 101)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E S96 st.data := by match_with using [S96] [hrsp, hr12] [hz0]
  ok_split w96_ok with k0 rdx0 rsi0 rdi0 rsp0 r120 r140 ret0 ww0 rg0
  wc_open hp w96 hwf hP.pc hm [] as st1 hm1 hc1 hpc1
  obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hP.fx hm1 hwf ww0 rfl rfl rfl rfl rfl
  obtain ⟨hn1, -, -⟩ := frameKeep hpre (by omega) hP.nf hf1 (hm1.kept hwf) rfl
  have hk1 := hfx1.cf.kept
  obtain ⟨hBm1, -⟩ := frame_ok hpre (by omega) hk1
  have hs1 : rspOf st1.data = B0 m + BitVec.ofNat 64 8 := (reg_of hm1 rsp0).trans (eval_ptr (sz := 1168) rfl 8)
  have hdst : Memset.dst st1.data = G m + BitVec.ofNat 64 336 := by
    unfold Memset.dst; rw [reg]
    exact (reg_of hm1 rdi0).trans ((eval_ptr (sz := 1168) rfl 352).trans (G_off m 336).symm)
  have hlen : Memset.len st1.data = 504 := by unfold Memset.len; rw [reg, reg_of hm1 rdx0]; rfl
  have eZ : Memset.zone st1.data = B0 m - BitVec.ofNat 64 32 := by
    unfold Memset.zone; rw [hs1]; bv_omega
  have hzn : (B0 m - BitVec.ofNat 64 32).toNat = (B0 m).toNat - 32 := toNat_below (by omega_only [g.hB, g.sp, hSX])
  obtain ⟨zM, zN⟩ := part_ok hpre.wMap hpre.wNw hk1 (b := B0 m - BitVec.ofNat 64 32) (n := 48)
    (by omega_only [hzn, g.hB, g.hW, g.sp, hSX]) (by omega_only [hzn, g.hB, g.hW, g.sp, hSX])
  have hdN : (G m + BitVec.ofNat 64 336).toNat = (B0 m).toNat + 352 := by rw [G_off, frame_nat hBn (by omega)]
  obtain ⟨dM, dN⟩ : Mapped st1.data.dmem (G m + BitVec.ofNat 64 336) 504 ∧
      NoWrap (G m + BitVec.ofNat 64 336) 504 := by
    rw [G_off]; exact frame_part hBm1 hBn (Kept.refl _) (by omega) (by omega)
  have hrs : (rspOf st1.data).toNat = (B0 m).toNat + 8 := by rw [hs1]; exact frame_nat hBn (by decide)
  have hPre : Memset.Pre st1.data := by
    refine ⟨by rw [hdst, hlen]; exact dM, by rw [hdst, hlen]; exact dN, by rw [eZ]; exact zM, by rw [eZ]; exact zN,
      ?_, by omega_only [hrs, hz0], hfx1.cf.df.trans hpre.df⟩
    rw [hdst, hlen, eZ]; unfold Apart; rw [hdN, hzn]; omega_only [g.hB, g.sp, hSX]
  let X : BitVec 64 → Prop := fun q => InRange (G m + BitVec.ofNat 64 336) 504 q ∨
    ((W SX m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat)
  have hXq : ∀ d', Memset.Post st1.data d' → SameOutside st1.data.dmem d'.dmem X := fun d' hq =>
    hq.2.2.1.mono fun q h => by
      rcases h with h | h
      · rw [hdst, hlen] at h; exact .inl h
      · rw [eZ, inRange_iff (by omega_only [hzn, g.hB, g.sp, hSX, g.w0, g.hW]), hzn] at h
        exact .inr ⟨by omega_only [h, g.hB, g.hW, g.sp, hSX], by omega_only [h, g.hB, g.hG, g.sp, hSX]⟩
  have hXo : ∀ o, o + 8 ≤ 1152 → (o + 8 ≤ 336 ∨ 840 ≤ o) → ∀ j < 8,
      ¬X (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o ho h2 j hj hx => by
    have e := frame_word_nat hBn ho hj
    rcases hx with hx | hx
    · rw [inRange_iff (by omega_only [hdN, hBn']), hdN, e] at hx
      omega_only [hx, h2, hj]
    · rw [e] at hx
      omega_only [hx, g.hB, g.hG, g.sp, ho, hj]
  refine CallFrame.step hfx1.cf hpc1 hms hPre (X := X) (fun d' hq => ⟨hXq d' hq, hq.2.2.2⟩)
    (fun w hw j hj hx => ?_) fun st' hpc' hsp' hq hcf' hcs => .done _ ?_
  · have ho : w.1 + 8 ≤ 1152 ∧ 840 ≤ w.1 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact hXo _ ho.1 (.inr ho.2) j hj hx
  have hf' := hXq _ hq
  obtain ⟨-, -, -, hsv⟩ := hq
  have hlv : ∀ q, live st'.data.dmem q = live st1.data.dmem q := MallocKit.live_eq hf' fun i hi hx => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
    rcases hx with hx | hx
    · rw [inRange_iff (by omega_only [hdN, hBn']), hdN, e] at hx
      omega_only [hx, hi, g.w0, g.wG, g.hB, g.hW, g.sp, hSX]
    · rw [e] at hx
      omega_only [hx, hi, g.w0, g.wG, g.hG, g.hW, g.sp]
  have hfx' : Fx SX m st'.data := by
    refine hfx1.call hcf' hf' (fun q h => ?_) (fun w hw j hj hx => ?_) (fun q _ => hlv q)
      fun r => Reg0Alloc.regInv_same r hlv hsv.2.1
    · rcases h with h | h
      · rw [inRange_iff (by omega_only [hdN, hBn']), hdN] at h
        exact .inl ((inW hpre (by omega)).mpr (by omega_only [h, g.hB, g.hW, g.sp, hSX]))
      · exact .inl ((inW hpre (by omega)).mpr (by omega_only [h, g.hG, g.hW, g.sp]))
    · have ho : w.1 + 8 ≤ 336 := by
        simp only [etbl, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp
      exact hXo _ (by omega) (.inl ho) j hj hx
  have hlb := hn1.lb
  have hnw := hlb.nw
  unfold NoWrap at hnw
  have hn0 : 0 < 32 * 2 ^ (argsOf m).ld := by have := Nat.two_pow_pos (argsOf m).ld; omega
  have hout := blk_out hpre hlb hn0
  have hn' : NFix m st'.data.dmem := hn1.keep hf' hsv.2.1 hlv
    (fun o ho j hj => hXo o (by unfold nfO at ho; omega) (by unfold nfO at ho; omega) j hj) fun i hi hx => by
      have e : (fw m st1.data.dmem 176 + BitVec.ofNat 64 i).toNat = (fw m st1.data.dmem 176).toNat + i :=
        toNat_add_ofNat _ _ (by omega)
      rcases hx with hx | hx
      · rw [inRange_iff (by omega_only [hdN, hBn']), hdN, e] at hx
        omega_only [hx, hi, hout, g.hB, g.hW, g.sp, hSX]
      · rw [e] at hx
        omega_only [hx, hi, hout, g.hG, g.hW, g.sp]
  refine ⟨hpc', hfx', hn', ?_, ?_, ?_, ?_⟩
  · rw [hsp', hs1, G_B0, BitVec.add_assoc]; rfl
  · rw [hcs .rbx rfl, reg_all hm1 k0 (q := .rbx) (by simp)]; exact hP.rbx
  · rw [hcs .r14 rfl, reg_of hm1 r140]; rfl
  · rw [hcs .r12 rfl]
    exact (reg_of hm1 r120).trans ((eval_ptr (sz := 1168) rfl 352).trans (G_off m 336).symm)

end

end

end X86.Pilot.WhirCommit
