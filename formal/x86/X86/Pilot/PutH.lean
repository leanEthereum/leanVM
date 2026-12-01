module

public import X86.Pilot.PutFree

/-!
# `Mem::put`: the exits

`stepH`: `w95` from `A95` frees the work list and `w101` returns the box (the model failed). `stepG`: `w85` from `H85`:
a nonempty list back to the outer loop's head (`H36`), else `free` and `w92` return `Ok(())` with the model's `Mem`.
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Code.F.Put_b99e3a94 X86.Pilot.PutWalks

@[expose] public section

variable [AllocModel] [XHostV]

theorem stepH {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {st : MachineState} {P : BitVec 64} {cap : Nat} (hA : A95 k m st P cap) :
    Eventually (stepX) (Ret m) st := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hko : KeptOut m.dmem st.data.dmem (InMem m.dmem (MOf m)) := fun q hq hs => hA.cf.kept q hq hs
  have hFm := fr_kept hpre hko
  have mFn := (fr_map hpre).2
  let E := Env.ofMachine st.data [(F m, 120)] (fun _ => 0) (Host.addrOf (k + 101)).toBitVec
  have hwf : E.WF := by env_with [⟨hFm, mFn⟩] []
  have hm : Match E S95 st.data := by match_with using [S95] [hA.rsp] []
  ok_split w95_ok with k0 ax0 bx0 bp0 sp0 r120 r130 r140 r150 mem0 rg0 k1 bx1 di1 sp1 ra1 ww1 rg1
  have hrets := rets_ok
  simp only [Bool.and_eq_true] at hrets
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, -⟩, p101⟩ := hrets
  have hl16 : E.load 0 16 8 = BitVec.ofNat 64 cap := by
    rw [load_eq (r := 0) rfl hFm (by decide)]; exact hA.capw
  have hcB := hA.cB
  have hc1 := hA.c1
  walk_open hp w95 hwf hA.pc hm [] [] as st1 hm1 hc1' hpc1
  · have hc := hc1'.1
    simp only [SBool.eval, Sym.eval, hl16, CmpOp.apply, low_W64, beq_iff_eq] at hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    omega
  · have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hF8 : NoWrap (F m) 8 := mFn.mono (by decide)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m) 8) :=
      (frR hm1 hwf ww1 (r := 0) rfl rfl).mono fun q ⟨p', hp', h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        subst hp'
        unfold NoWrap at hF8
        rw [X86.Sym.inRange_iff hF8]
        dsimp only at h1 h2
        omega
    have hY1 : ∀ q, InRange (F m) 8 q → Win m q := fun q h => by
      obtain ⟨hk', he'⟩ := inRange_eq h
      rw [← he']
      exact fr_win hpre (by omega)
    have hcf1 : CallFrame st.data (F m) (ws m) st1.data :=
      CallFrame.walk (CallFrame.rebase hA.cf hA.cf.df (Kept.refl _)) hm1 hwf ww1 (r := 0) rfl
        (by simp [wordsAvoid, ws]) fun q hq hne => absurd (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]) hne
    have hsp1 : rspOf st1.data = F m := by reg_fast [] []
    have hdi1 : reg st1.data .rdi = P := by
      show st1.data.regs.get64 _ = _
      rw [reg_of hm1 di1]
      exact (load_eq (r := 0) rfl hFm (by decide)).trans hA.ptrw
    have hko1 : KeptOut m.dmem st1.data.dmem (InMem m.dmem (MOf m)) := fun q hq hs => hk1 q (hko q hq hs)
    have hl1 : live st1.data.dmem P = some (cap * 4) := by
      rw [live_eq hf1 fun i hi h => not_inRange_of_apart (apart_symm hpre.call.stk.wG) base_nw
        hpre.call.stk.wNw hi (hY1 _ h)]
      exact hA.bl
    have hP := freePre hpre hsp1 hdi1 hko1 (hm1.df.trans hA.cf.df) hc1 hl1 (hA.bm.of_kept hk1) hA.bn hA.bg
      hA.bold
    have aBF : Apart P (cap * 4) (F m) 120 :=
      frold_apart hA.bold hA.bn (by omega) (by decide) (fr_map hpre).1 (fr_map hpre).2 fun q hq hin => by
        obtain ⟨hk', he⟩ := inRange_eq hin
        rw [← he] at hq
        exact win_notMemQ hpre (fr_win hpre hk') hq
    refine CallFrame.free hcf1 hpc1 hfree hP (X := fun q => InRange P (cap * 4) q ∨ InRange base size q ∨
      InRange (win st1.data) stack q) (Rf := InRange P (cap * 4))
      (fun d' hq => ⟨(freePost hdi1 hA.bnz hl1 hq).2.1, (freePost hdi1 hA.bnz hl1 hq).2.2⟩)
      (fun p hp j hj => ?_) fun st2 hpc2 hsp2 hq hcfo hcs2 => ?_
    · have hp1 : 64 ≤ p.1 ∧ p.1 ≤ 112 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rintro (h | h | h)
      · exact not_inRange_of_apart (apart_symm aBF) mFn hA.bn (by omega) h
      · obtain ⟨hk', he⟩ := inRange_eq h
        exact not_inRange_of_apart (apart_symm hpre.call.stk.wG) base_nw hpre.call.stk.wNw hk'
          (by rw [he]; exact fr_win hpre (by omega))
      · exact allocWin_fr hpre hsp1 (by omega) (by omega) h
    have hko2 : KeptOut m.dmem st2.data.dmem (InMem m.dmem (MOf m)) := fun q hq hs => by
      refine hcfo.kept q (fun h => ?_) (hko q hq hs)
      obtain ⟨hk', he⟩ := inRange_eq h
      rcases hA.bold _ hk' with h' | h'
      · rw [he] at h'; exact hq h'
      · rw [he] at h'; rw [h'] at hs; exact absurd hs (by decide)
    have hFm2 := fr_kept hpre hko2
    let E2 := Env.ofMachine st2.data [(F m, 120)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_with [⟨hFm2, mFn⟩] []
    have hsp2' : rspOf st2.data = F m + BitVec.ofNat 64 8 := by rw [hsp2, hsp1]
    have hm2 : Match E2 S101 st2.data := by match_with using [S101] [hsp2'] []
    ok_split w101_ok with k9 ax9 bx9 bp9 sp9 r129 r139 r149 r159 mem9 rg9
    walk_open hp w101 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    obtain ⟨e1, e2, e3⟩ := exitR (Rf := InMem m.dmem (MOf m))
      ⟨hcfo.words, hcfo.df.trans hA.cf.df, hko2⟩ hFm2 hm3 sp9 p101 hpc3
    obtain ⟨x, hR⟩ := hA.err
    exact .done _ ⟨e1, e2, fun mw h => absurd h (post_err hR mw), e3⟩

theorem stepG {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {st : MachineState} {f : Nat} (hH : H85 k m st f) :
    Eventually (stepX) (fun s => Ret m s ∨ H36 k m s f) st := by
  obtain ⟨hpc, P, cap, n, mw, hR, hM, hS⟩ := hH
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hko : KeptOut m.dmem st.data.dmem (InMem m.dmem (MOf m)) := fun q hq hs => hR.cf.kept q hq hs
  have hFm := fr_kept hpre hko
  have mFn := (fr_map hpre).2
  let E := Env.ofMachine st.data [(F m, 120)] (fun _ => 0) (Host.addrOf (k + 92)).toBitVec
  have hwf : E.WF := by env_with [⟨hFm, mFn⟩] []
  have hm : Match E S85 st.data := by match_with using [S85] [hR.rsp] []
  ok_split w85_ok with cs0 k0 sp0 mem0 rg0 k1 ax1 bx1 bp1 sp1 r121 r131 r141 r151 mem1 rg1 cs2 k2 di2 sp2 ra2 ww2
    rg2
  have hrets := rets_ok
  simp only [Bool.and_eq_true] at hrets
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, p92⟩, -⟩, -⟩ := hrets
  have hl16 : E.load 0 16 8 = BitVec.ofNat 64 cap := by
    rw [load_eq (r := 0) rfl hFm (by decide)]; exact hR.capw
  have hbp : E.regs .rbp = BitVec.ofNat 64 n := hR.rbp
  have hcB := hM.cB
  have hc1 := hM.c1
  have hle := hM.le
  walk_open hp w85 hwf hpc hm [] [] as st1 hm1 hc1' hpc1
  · have hc := hc1'.1
    simp only [SBool.eval, Sym.eval, hbp, CmpOp.apply, BinOp.apply, low_W64, BitVec.and_self, Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq] at hc
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · exact absurd (by rw [h]; rfl) hc
      · exact h
    have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hrg1 : Rg m st1 P cap n := hR.keep hd1 hm1.df
      ((show rspOf st1.data = F m + BitVec.ofNat 64 8 by reg_fast [] []).trans hR.rsp.symm)
      (by show st1.data.regs.get64 _ = _; reg_fast [] []) (by show st1.data.regs.get64 _ = _; reg_fast [] [])
      (by show st1.data.regs.get64 _ = _; reg_fast [] []) (by show st1.data.regs.get64 _ = _; reg_fast [] [])
    exact .done _ (.inr ⟨hpc1, P, cap, n, mw, hrg1, by rw [hd1]; exact hM, hn1, by rw [hd1]; exact hS⟩)
  · have hc := hc1'.1
    simp only [SBool.eval, Sym.eval, hl16, CmpOp.apply, low_W64, beq_iff_eq] at hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    omega
  · have hc := hc1'.2.1
    simp only [SBool.eval, Sym.eval, hbp, CmpOp.apply, BinOp.apply, low_W64, BitVec.and_self, Bool.not_eq_false',
      beq_iff_eq] at hc
    have hn0 : n = 0 := by
      have h0 : BitVec.ofNat 64 n = BitVec.ofNat 64 0 := hc
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this
      omega
    subst hn0
    have hR0 : R0 m = some (.ok mw) := by rw [← hS]; unfold todoL; cases f <;> rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hF8 : NoWrap (F m) 8 := mFn.mono (by decide)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m) 8) :=
      (frR hm1 hwf ww2 (r := 0) rfl rfl).mono fun q ⟨p', hp', h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        subst hp'
        unfold NoWrap at hF8
        rw [X86.Sym.inRange_iff hF8]
        dsimp only at h1 h2
        omega
    have hY1 : ∀ q, InRange (F m) 8 q → Win m q := fun q h => by
      obtain ⟨hk', he'⟩ := inRange_eq h
      rw [← he']
      exact fr_win hpre (by omega)
    have hM1 : Mm m st1.data.dmem P cap 0 mw := hM.keepW hpre hf1 hY1 hk1
    have hcf1 : CallFrame st.data (F m) (ws m) st1.data :=
      CallFrame.walk (CallFrame.rebase hR.cf hR.cf.df (Kept.refl _)) hm1 hwf ww2 (r := 0) rfl
        (by simp [wordsAvoid, ws]) fun q hq hne => absurd (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]) hne
    have hsp1 : rspOf st1.data = F m := by reg_fast [] []
    have hdi1 : reg st1.data .rdi = P := by
      show st1.data.regs.get64 _ = _
      rw [reg_of hm1 di2]
      exact (load_eq (r := 0) rfl hFm (by decide)).trans hR.ptrw
    have hko1 : KeptOut m.dmem st1.data.dmem (InMem m.dmem (MOf m)) := fun q hq hs => hk1 q (hko q hq hs)
    have hP := freePre hpre hsp1 hdi1 hko1 (hm1.df.trans hR.cf.df) hc1 hM1.plive hM1.pmap hM1.pnw hM1.pg
      hM1.pold
    have aBF := buf_fr hpre hM1
    refine CallFrame.free hcf1 hpc1 hfree hP (X := fun q => InRange P (cap * 4) q ∨ InRange base size q ∨
      InRange (win st1.data) stack q) (Rf := InRange P (cap * 4))
      (fun d' hq => ⟨(freePost hdi1 hM1.pnz hM1.plive hq).2.1, (freePost hdi1 hM1.pnz hM1.plive hq).2.2⟩)
      (fun p hp j hj => ?_) fun st2 hpc2 hsp2 hq hcfo hcs2 => ?_
    · have hp1 : 64 ≤ p.1 ∧ p.1 ≤ 112 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rintro (h | h | h)
      · exact not_inRange_of_apart (apart_symm aBF) mFn hM1.pnw (by omega) h
      · obtain ⟨hk', he⟩ := inRange_eq h
        exact not_inRange_of_apart (apart_symm hpre.call.stk.wG) base_nw hpre.call.stk.wNw hk'
          (by rw [he]; exact fr_win hpre (by omega))
      · exact allocWin_fr hpre hsp1 (by omega) (by omega) h
    obtain ⟨hlv, hsame, hsv⟩ := freePost hdi1 hM1.pnz hM1.plive hq
    obtain ⟨hi2, -, he2, eD2⟩ := memFree hpre hM1 (Z := fun q => InRange (win st1.data) stack q)
      (fun q h => allocWin hpre hsp1 (by unfold InRange at h ⊢; omega)) hsame hlv hsv.2.1
    have hko2 : KeptOut m.dmem st2.data.dmem (InMem m.dmem (MOf m)) := fun q hq hs => by
      refine hcfo.kept q (fun h => ?_) (hko q hq hs)
      obtain ⟨hk', he⟩ := inRange_eq h
      rcases hM.pold _ hk' with h' | h'
      · rw [he] at h'; exact hq h'
      · rw [he] at h'; rw [h'] at hs; exact absurd hs (by decide)
    have hFm2 := fr_kept hpre hko2
    let E2 := Env.ofMachine st2.data [(F m, 120)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_with [⟨hFm2, mFn⟩] []
    have hsp2' : rspOf st2.data = F m + BitVec.ofNat 64 8 := by rw [hsp2, hsp1]
    have hm2 : Match E2 S92 st2.data := by match_with using [S92] [hsp2'] []
    ok_split w92_ok with k9 ax9 bx9 bp9 sp9 r129 r139 r149 r159 mem9 rg9
    walk_open hp w92 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 mem9
    obtain ⟨e1, e2, e3⟩ := exitR (Rf := InMem m.dmem (MOf m))
      ⟨hcfo.words, hcfo.df.trans hR.cf.df, hko2⟩ hFm2 hm3 sp9 p92 hpc3
    have hax : reg st3.data .rax = 0 := by show st3.data.regs.get64 _ = _; rw [reg_of hm3 ax9]; rfl
    have hR' : R0 m = some (.ok (memOf st2.data.dmem (MOf m))) := by rw [eD2, hM1.dec]; exact hR0
    exact .done _ (.inl ⟨e1, e2, fun mw' h => ⟨hax, by rw [hd3]; exact post_ok hi2 he2 hR' mw' h⟩, e3⟩)

end

end X86.Pilot.Put
