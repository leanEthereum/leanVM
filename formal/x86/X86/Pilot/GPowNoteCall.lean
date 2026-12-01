module

public import X86.Pilot.GPowNoteMemB
public import X86.Cfg.Tac2Kit
public meta import X86.Code.F.Note_4e443e88
public meta import X86.Sym

/-!
# `GPow::note`: `extend`'s call

From the entry walk's call leaf (`k ≥ len`): `extend(k)` (its precondition from the entry's, the pushes aside), back
at directive 11 with the registers, the frame's words and the memory (`MemB`): `At11`.
-/

namespace X86.Pilot.GPowN

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit X86.Pilot.GPowX X86.Cfg
  X86.Code.F.Note_4e443e88 X86.Pilot.GPowNoteWalks

@[expose] public section

/-- The caller's words in the frame: the pushed RBX and R14, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(16, reg m .rbx), (24, reg m .r14), (32, word m.dmem (rspOf m))]

section
variable [AllocModel] [XHostV]

/-- **Back from `extend`** at directive 11: the registers, the frame's words, the memory. -/
structure At11 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 11)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (upOf m)
  r14 : st.data.regs.get64 .r14 = selfOf m
  rbp : st.data.regs.get64 .rbp = reg m .rbp
  r12 : st.data.regs.get64 .r12 = reg m .r12
  r13 : st.data.regs.get64 .r13 = reg m .r13
  r15 : st.data.regs.get64 .r15 = reg m .r15
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  mem : MemB m st.data.dmem

/-- **`extend`'s call**, from the entry walk's leaf, to directive 11. -/
theorem extCall {k : Nat} (hext : Spec (Labels.label extL) GPowX.Pre GPowX.Post)
    {m : MachineData} (hpre : Pre m) {st1 : MachineState} (hm1 : Match (EA k m) wA.S1 st1.data)
    (hpc1 : Stop.Ok (EA k m) k st1 (.call extL 11)) : Eventually (stepX) (At11 k m) st1 := by
  have hwf := EA_wf (k := k) hpre
  have g := hpre.geo
  have gb := g.b
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have gal := g.al
  have gp := hpre.gp
  ok_split wA_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
  have wN' : NoWrap (WN m) (stack + 312) := hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)
  have wG' : Apart (WN m) (stack + 312) base size :=
    hpre.wG.mono (Nat.add_le_add_left (by decide) stack) (Nat.le_refl _)
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (WN m) (stack + 312)) :=
    (frR hm1 hwf b9 (r := 0) rfl rfl).mono fun q ⟨pr, hpr, h1, h2⟩ => by
      simp only [List.mem_singleton] at hpr
      subst hpr
      dsimp only at h1 h2
      rw [inRange_iff wN']
      omega_only [h1, h2, gb, gw, glo]
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have aw312 : Away m.dmem (selfOf m) (WN m) (stack + 312) :=
    awaySub hpre.aw (Nat.le_refl _) (Nat.add_le_add_left (Nat.add_le_add_left (by decide) stack) _)
  obtain ⟨gp1, e8, ec, -, -, hiIs1, hiP1, hcIs1, hcP1⟩ := GPowOk.frame gp aw312 wN' wG' hf1 hk1
  have hiN1 : mN st1.data.dmem (selfOf m + BitVec.ofNat 64 24) = mN m.dmem (selfOf m + BitVec.ofNat 64 24) :=
    hiIs1.1
  have hcN1 : mN st1.data.dmem (selfOf m + BitVec.ofNat 64 56) = mN m.dmem (selfOf m + BitVec.ofNat 64 56) :=
    hcIs1.1
  have aw1 := awayCongr hpre.aw e8 ec hiP1 hiN1 hcP1 hcN1
  have wM1 : Mapped st1.data.dmem (WN m) (stack + 320) := hpre.wMap.of_kept hk1
  obtain ⟨fM1, -⟩ := win_part hpre wM1 (x := B m) (n := 40) (by omega_only [gb, gw, glo])
    (by omega_only [gb, gw, glo, gtop])
  have hself : selfOf st1.data = selfOf m := reg_all hm1 b1 (q := .rdi) (by simp)
  have hup1 : upOf st1.data = upOf m := by
    show (st1.data.regs.get64 .rsi).toNat = (m.regs.get64 .rsi).toNat
    rw [reg_all hm1 b1 (q := .rsi) (by simp)]
    rfl
  have hsp1 : rspOf st1.data = B m :=
    (hm1.regs .rsp _ b3).trans ((eval_ptr (env := EA k m) (sz := 40) rfl 0).trans (BitVec.add_zero _))
  have hWE : WE st1.data = WN m := by
    unfold WE WN
    rw [hsp1]
    unfold B
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega_only [glo, gtop]
  have hpre1 : GPowX.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hm1.df.trans hpre.df, ?_, ?_, ?_, ?_⟩
    · rw [hsp1, gb]
      omega_only [glo]
    · rw [hsp1, gb]
      omega_only [glo, gal]
    · rw [hWE]
      exact (hpre.wMap.mono (Nat.add_le_add_left (by decide) stack)).of_kept hk1
    · rw [hWE]
      exact hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)
    · rw [hWE]
      exact hpre.wG.mono (Nat.add_le_add_left (by decide) stack) (Nat.le_refl _)
    · rw [hself]
      exact gp1
    · rw [hself, hWE]
      exact awaySub aw1 (Nat.le_refl _) (Nat.add_le_add_left (Nat.add_le_add_left (by decide) stack) _)
    · rw [hup1]
      exact hpre.up
    · rw [hself, hcIs1.2.1]
      exact hpre.cl
  have hw : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym wA.S1.mem 0 o 8).eval (EA k m) := fun o ho => hm1.word hwf (r := 0) (sz := 40) (by rw [b10]; rfl) rfl ho
  have hws : WordsAt st1.data.dmem (B m) (ws m) := by
    intro p hp
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [hw 16 (by decide), b7]
      rfl
    · rw [hw 24 (by decide), b8]
      rfl
    · dsimp only
      rw [hf1.word fun i hi hx => ?_]
      · unfold B
        rw [below_add]
      · have e1 : (B m + BitVec.ofNat 64 32).toNat = (B m).toNat + 32 :=
          toNat_add_ofNat _ _ (by omega_only [gb, glo, gtop])
        have e2 : (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 i).toNat = (B m).toNat + 32 + i := by
          rw [toNat_add_ofNat _ _ (by omega_only [e1, gb, glo, gtop, hi]), e1]
        rw [inRange_iff wN', e2] at hx
        omega_only [hx, gb, gw, glo, hi]
  have hcf : CallFrame m (B m) (ws m) st1.data := ⟨hws, hm1.df, hk1⟩
  have sn := gp.sNw
  have sn' : (selfOf m).toNat + 88 ≤ 2 ^ 64 := sn
  have s56 : (selfOf m + BitVec.ofNat 64 56).toNat = (selfOf m).toNat + 56 := toNat_add_ofNat _ _ (by omega)
  refine X86.Cfg.CallFrame.free hcf hpc1 hext hpre1 (X := Chg st1.data.dmem (selfOf m) (WN m) (stack + 280))
    (Rf := Fr st1.data.dmem (selfOf m)) (fun d' hq => ?_) (fun p hp j hj hx => ?_)
    fun st2 hpc2 hsp2 hq hcfo hcs => ?_
  · obtain ⟨-, -, -, -, -, -, hgl, hcs, hdf⟩ := hq
    rw [hself, hWE] at hgl
    exact ⟨hgl.so, hcs, hgl.mp, hdf⟩
  · have ho : 16 ≤ p.1 ∧ p.1 ≤ 32 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp
    have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + p.1 + j := by
      have e1 : (B m + BitVec.ofNat 64 p.1).toNat = (B m).toNat + p.1 :=
        toNat_add_ofNat _ _ (by omega_only [gb, glo, gtop, ho])
      rw [toNat_add_ofNat _ _ (by omega_only [e1, gb, glo, gtop, ho, hj]), e1]
    have sW := aw1.hs
    have pW := aw1.hp
    have wG := hpre.wG
    unfold Apart at sW pW wG
    rcases hx with hx | hx | hx | hx | hx | hx
    · rw [inRange_iff (gp.sNw.mono (by decide)), e] at hx
      omega_only [hx, sW, gb, gw, glo, ho, hj]
    · rw [inRange_iff (gp.sNw.shift (by decide) (by decide)), s56, e] at hx
      omega_only [hx, sW, gb, gw, glo, ho, hj]
    · rcases hx with hx | hx
      · rw [inRange_iff gp1.pNw, e] at hx
        omega_only [hx, pW, gb, gw, glo, ho, hj]
      · by_cases hn : mN st1.data.dmem (selfOf m + BitVec.ofNat 64 56) = 0
        · rw [hn] at hx
          unfold InRange at hx
          omega
        · have cW := aw1.hc hn
          unfold Apart at cW
          rw [inRange_iff (gp1.crs.tbl hn).2.1, e] at hx
          omega_only [hx, cW, gb, gw, glo, ho, hj]
    · rw [inRange_iff base_nw, e] at hx
      omega_only [hx, wG, gb, gw, glo, ho, hj]
    · rw [inRange_iff (hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)), e] at hx
      omega_only [hx, gb, gw, glo, ho, hj]
    · have h := fM1 (p.1 + j) (by omega_only [ho, hj])
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hx] at h
      exact absurd h (by simp)
  · obtain ⟨gp2, hlen, hpv, hcrs, hpNew, hcNew, hgl, -, -⟩ := hq
    rw [hself] at gp2 hlen hpv hcrs hpNew hcNew hgl
    rw [hup1] at hlen hpv hcrs
    rw [hWE] at hgl
    refine .done _ ⟨hpc2, hsp2.trans (by rw [hsp1]), (hcs .rbx rfl).trans ((hm1.regs .rbx _ b2).trans (hsi_of m)),
      (hcs .r14 rfl).trans (hm1.regs .r14 _ b4), (hcs .rbp rfl).trans (reg_all hm1 b1 (q := .rbp) (by simp)),
      (hcs .r12 rfl).trans (reg_all hm1 b1 (q := .r12) (by simp)),
      (hcs .r13 rfl).trans (reg_all hm1 b1 (q := .r13) (by simp)),
      (hcs .r15 rfl).trans (reg_all hm1 b1 (q := .r15) (by simp)), hcfo.words, hcfo.df,
      memB hpre hf1 hk1 gp2 hlen hpv hcrs hpNew hcNew hgl⟩

end

end

end X86.Pilot.GPowN
