module

public import X86.Pilot.PutGrowOne

/-!
# `Mem::put`: the push's capacity test

`stepGrow`: `w73` from `Ap 73`: room left (to `Ap 78` with the same block), or a full block: `grow_one(&todo)` moves
it (`mm_grow`) and `w77` reloads its pointer, to `Ap 78` with the new block and capacity.
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Code.F.Put_b99e3a94 X86.Pilot.PutWalks

@[expose] public section

variable [AllocModel] [XHostV]

theorem stepGrow {k : Nat} (hp : Placed code k) (hgo : Spec (Labels.label goL) (GrowOne.PreNN 4 4) (GrowOne.Post 4 4))
    {m : MachineData} (hpre : Pre m) {st : MachineState} {P : BitVec 64} {cap n : Nat} {mw : MemW} {f g p nx : Nat}
    (hA : Ap 73 k m st P cap n mw f g p nx) :
    Eventually (stepX) (fun s => ∃ P' cap', Ap 78 k m s P' cap' n mw f g p nx ∧ n < cap') st := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hR := hA.rg
  have hM := hA.mm
  have hko : KeptOut m.dmem st.data.dmem (InMem m.dmem (MOf m)) := fun q hq hs => hR.cf.kept q hq hs
  have hFm := fr_kept hpre hko
  have mFn := (fr_map hpre).2
  let E := Env.ofMachine st.data [(F m, 120)] (fun _ => 0) (Host.addrOf (k + 77)).toBitVec
  have hwf : E.WF := by env_with [⟨hFm, mFn⟩] []
  have hm : Match E S73 st.data := by match_with using [S73] [hR.rsp] []
  ok_split w73_ok with cs0 k0 sp0 mem0 rg0 cs1 k1 di1 sp1 ra1 ww1 rg1
  have hl16 : E.load 0 16 8 = BitVec.ofNat 64 cap := by
    rw [load_eq (r := 0) rfl hFm (by decide)]; exact hR.capw
  have hbp : E.regs .rbp = BitVec.ofNat 64 n := hR.rbp
  have hle := hM.le
  have hcB := hM.cB
  walk_open hp w73 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hc := hc1.1
    simp only [SBool.eval, Sym.eval, hl16, hbp, CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne,
      ne_eq] at hc
    have hlt : n < cap := by
      rcases Nat.lt_or_ge n cap with h | h
      · exact h
      · exact absurd (by rw [show n = cap by omega]) hc
    have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hrg1 : Rg m st1 P cap n := hR.keep hd1 hm1.df
      ((show rspOf st1.data = F m + BitVec.ofNat 64 8 by reg_fast [] []).trans hR.rsp.symm)
      (by show st1.data.regs.get64 _ = _; reg_fast [] []) (by show st1.data.regs.get64 _ = _; reg_fast [] [])
      (by show st1.data.regs.get64 _ = _; reg_fast [] []) (by show st1.data.regs.get64 _ = _; reg_fast [] [])
    exact .done _ ⟨P, cap, ⟨hpc1, hrg1,
      (show st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 by reg_fast [] []).trans hA.r12,
      (show st1.data.regs.get64 .r13 = st.data.regs.get64 .r13 by reg_fast [] []).trans hA.r13,
      by rw [hd1]; exact hM, hA.p32, hA.nx32, hA.nlc1, by rw [hd1]; exact hA.R⟩, hlt⟩
  · have hc := hc1.1
    simp only [SBool.eval, Sym.eval, hl16, hbp, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at hc
    have hnc : n = cap := by
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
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
    have hM1 : Mm m st1.data.dmem P cap n mw := hM.keepW hpre hf1 hY1 hk1
    have hbk1 := buf_keep hpre hM hf1 hY1
    have hFq : ∀ t, t < 120 → (F m + BitVec.ofNat 64 t).toNat = (F m).toNat + t := fun t ht =>
      toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ht])
    have hwk1 : ∀ t, 8 ≤ t → t + 8 ≤ 120 →
        word st1.data.dmem (F m + BitVec.ofNat 64 t) = word st.data.dmem (F m + BitVec.ofNat 64 t) :=
      fun t h1 h2 => hf1.word fun i hi h => by
        unfold NoWrap at hF8
        rw [X86.Sym.inRange_iff hF8, BitVec.add_assoc, ← BitVec.ofNat_add, hFq _ (by omega)] at h
        omega
    have hcf1 : CallFrame st.data (F m) (ws m) st1.data :=
      CallFrame.walk (CallFrame.rebase hR.cf hR.cf.df (Kept.refl _)) hm1 hwf ww1 (r := 0) rfl
        (by simp [wordsAvoid, ws]) fun q hq hne => absurd (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]) hne
    have hsp1 : rspOf st1.data = F m := by reg_fast [] []
    have hself : GrowOne.selfOf st1.data = F m + BitVec.ofNat 64 16 := by
      unfold GrowOne.selfOf; show st1.data.regs.get64 _ = _; reg_fast [] []
    have hko1 : KeptOut m.dmem st1.data.dmem (InMem m.dmem (MOf m)) := fun q hq hs => hk1 q (hko q hq hs)
    have hFm1 : Mapped st1.data.dmem (F m) 120 := hFm.of_kept hk1
    have hcap1 : GrowOne.capOf st1.data = cap := by
      unfold GrowOne.capOf; rw [hself, hwk1 16 (by decide) (by decide), hR.capw, BitVec.toNat_ofNat]; omega
    have hptr1 : GrowOne.ptrOf st1.data = P := by
      unfold GrowOne.ptrOf; rw [hself, BitVec.add_assoc, ← BitVec.ofNat_add, hwk1 24 (by decide) (by decide)]
      exact hR.ptrw
    have hosz : GrowOne.osz 4 st1.data = cap * 4 := by
      unfold GrowOne.osz; rw [hcap1]; have := hM.c1; simp only [show cap ≠ 0 by omega, ↓reduceIte]
    have hcs : cStk = 4096 := rfl
    have hGW : (GrowOne.W st1.data).toNat = (rspOf m).toNat - (stack + 328) := by
      unfold GrowOne.W; rw [hsp1, toNat_below (by omega_only [g2, g3]), g2]; omega_only [g3]
    have hGWm : Mapped m.dmem (GrowOne.W st1.data) (stack + 224) :=
      mapped_sub hpre.call.stk.wMap hpre.call.stk.wNw (by rw [hGW, g1]; omega_only [g3])
        (by rw [hGW, g1]; omega_only [g3, hcs])
    have hGWin : ∀ q, InRange (GrowOne.W st1.data) (stack + 224) q → Win m q := fun q h => by
      rw [X86.Sym.inRange_iff (by rw [hGW]; omega_only [g1, g3, g4]), hGW] at h
      exact win_of hpre (by omega_only [h, g3]) (by omega_only [h, g3])
    have hnl := hA.nlc1
    have hnewc : cap < GrowOne.newCap 4 st1.data ∧ GrowOne.newCap 4 st1.data ≤ 2 * cap + 4 := by
      unfold GrowOne.newCap GrowAmortized.minNZ; rw [hcap1]; simp only [show (4 : Nat) ≠ 1 by decide,
        show (4 : Nat) < 1025 by decide, ↓reduceIte]
      have := hM.c1; omega
    have hlc := lc_le mw
    have aBF := buf_fr hpre hM1
    unfold Apart at aBF
    have hPn := hM.pnw
    unfold NoWrap at hPn
    have hGWn : NoWrap (GrowOne.W st1.data) (stack + 224) := by unfold NoWrap; rw [hGW]; omega_only [g1, g3, g4]
    have hGWnm : ∀ q, InRange (GrowOne.W st1.data) (stack + 224) q → ¬InMem m.dmem (MOf m) q := fun q h =>
      win_notMemQ hpre (hGWin q h)
    have hGW1 : Mapped st1.data.dmem (GrowOne.W st1.data) (stack + 224) := fun i hi =>
      hko1 _ (hGWnm _ (inRange_self hGWn hi)) (hGWm i hi)
    have hGWg : Apart (GrowOne.W st1.data) (stack + 224) base size :=
      apart_symm (LogBelow.apart_in (apart_symm hpre.call.stk.wG) (by rw [hGW, g1]; omega_only [g3])
        (by rw [hGW, g1]; omega_only [g3, hcs]))
    have h16 := hFq 16 (by decide)
    have hSm : Mapped st1.data.dmem (F m + BitVec.ofNat 64 16) 16 :=
      mapped_sub hFm1 mFn (by rw [h16]; omega) (by rw [h16]; omega)
    have hSn : NoWrap (F m + BitVec.ofNat 64 16) 16 := by unfold NoWrap; rw [h16]; unfold NoWrap at mFn; omega
    have hSg : Apart (F m + BitVec.ofNat 64 16) 16 base size :=
      apart_symm (LogBelow.apart_in (apart_symm hpre.call.stk.wG) (by rw [h16, g1, g2]; omega_only [g3])
        (by rw [h16, g1, g2]; omega_only [g3, g4, hcs]))
    have hSW : Apart (F m + BitVec.ofNat 64 16) 16 (GrowOne.W st1.data) (stack + 224) := by
      unfold Apart; rw [h16, hGW, g2]; omega_only [g3]
    have hBW : Apart P (cap * 4) (GrowOne.W st1.data) (stack + 224) :=
      frold_apart hM1.pold hM1.pnw (by have := hM.c1; omega) (by omega) hGWm hGWn fun q hq hin => by
        obtain ⟨hk', he⟩ := inRange_eq hin
        rw [← he] at hq
        exact hGWnm _ (inRange_self hGWn hk') hq
    have hBS : Apart P (cap * 4) (F m + BitVec.ofNat 64 16) 16 := by unfold Apart; rw [h16]; omega
    have hP : GrowOne.PreNN 4 4 st1.data := by
      refine ⟨⟨by rw [hcap1]; omega, by rw [hsp1, g2]; omega_only [g3], ?_, hGW1, hGWn, hGWg,
        by rw [hself]; exact hSm, by rw [hself]; exact hSn, by rw [hself]; exact hSg, by rw [hself]; exact hSW,
        fun _ => ?_, (hm1.df.trans hR.cf.df).trans hpre.call.stk.df⟩, by omega⟩
      · rw [hsp1, g2]; have := hpre.al; omega_only [this, g3]
      · rw [hcap1, hptr1, hself]
        exact ⟨hM1.pnz, hM1.plive, hM1.pmap, hM1.pnw, hM1.pg, hBW, hBS⟩
    have hfrX : ∀ t, 32 ≤ t → t < 120 → ¬(InRange (F m + BitVec.ofNat 64 16) 16 (F m + BitVec.ofNat 64 t) ∨
        InRange P (cap * 4) (F m + BitVec.ofNat 64 t) ∨ st1.data.dmem.get? (F m + BitVec.ofNat 64 t) = none ∨
        InRange base size (F m + BitVec.ofNat 64 t) ∨
        InRange (GrowOne.W st1.data) (stack + 216) (F m + BitVec.ofNat 64 t)) := fun t h1 h2 h => by
      rcases h with h | h | h | h | h
      · rw [X86.Sym.inRange_iff hSn, h16, hFq t h2] at h; omega
      · rw [X86.Sym.inRange_iff hM1.pnw, hFq t h2] at h; omega
      · have := hFm1 t h2; rw [h] at this; exact absurd this (by decide)
      · exact win_near hpre hM1.eff (fr_win hpre h2) (.inr (.inr h))
      · rw [X86.Sym.inRange_iff (by rw [hGW]; omega_only [g1, g3, g4]), hGW, hFq t h2, g2] at h
        omega_only [h, g3, h1]
    refine CallFrame.free hcf1 hpc1 hgo hP (X := fun q => InRange (F m + BitVec.ofNat 64 16) 16 q ∨
      InRange P (cap * 4) q ∨ st1.data.dmem.get? q = none ∨ InRange base size q ∨
      InRange (GrowOne.W st1.data) (stack + 216) q) (Rf := InRange P (cap * 4)) (fun d' hq => ⟨?_, ?_⟩)
      (fun p hp j hj => ?_) fun st2 hpc2 hsp2 hq hcfo hcs2 => ?_
    · obtain ⟨-, hmv, hsame, -⟩ := hq
      rw [hself, hptr1, hosz] at hmv hsame
      refine hsame.mono fun q h => ?_
      rcases h with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · by_cases ho : InRange P (cap * 4) q
        · exact .inr (.inl ho)
        · obtain ⟨hk', he⟩ := inRange_eq h
          exact .inr (.inr (.inl (by rw [← he]; exact hmv.2.2.2.2.2.2.1 _ hk' (by rw [he]; exact ho))))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))
    · obtain ⟨-, -, -, hsv⟩ := hq
      rw [hosz, hptr1] at hsv
      exact hsv
    · have hp1 : 64 ≤ p.1 ∧ p.1 ≤ 112 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hfrX _ (by omega) (by omega)
    obtain ⟨hc', hmv, hsame, hsv⟩ := hq
    rw [hself] at hc' hmv hsame
    rw [hptr1, hosz] at hmv hsame hsv
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hmv hsame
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
    have hm2 : Match E2 S77 st2.data := by match_with using [S77] [hsp2'] []
    ok_split w77_ok with k7 bx7 sp7 mem7 rg7
    walk_open hp w77 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 mem7
    obtain ⟨hM2, hcopy⟩ := mm_grow hpre hM1 (Nat.le_of_lt hnewc.1) (by omega) hmv
      (Z := fun q => InRange (F m + BitVec.ofNat 64 16) 16 q ∨ InRange (GrowOne.W st1.data) (stack + 216) q)
      (fun q h => h.elim (fun h => by
        obtain ⟨hk', he⟩ := inRange_eq h
        rw [← he, BitVec.add_assoc, ← BitVec.ofNat_add]; exact fr_win hpre (by omega))
        fun h => hGWin q (by unfold InRange at h ⊢; omega))
      (hsame.mono fun q h => by
        rcases h with h | h | h | h | h
        · exact .inl (.inl h)
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h))
        · exact .inl (.inr h)) hsv.2.1
    have hw40 : word st2.data.dmem (F m + BitVec.ofNat 64 40) = word st.data.dmem (F m + BitVec.ofNat 64 40) := by
      rw [← hwk1 40 (by decide) (by decide)]
      refine hsame.word fun i hi h => hfrX (40 + i) (by omega) (by omega) ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      rcases h with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · by_cases ho : InRange P (cap * 4) (F m + BitVec.ofNat 64 (40 + i))
        · exact .inr (.inl ho)
        · obtain ⟨hk', he⟩ := inRange_eq h
          exact .inr (.inr (.inl (by rw [← he]; exact hmv.2.2.2.2.2.2.1 _ hk' (by rw [he]; exact ho))))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))
    have hle2 := hM.le
    have htd : todoL st3.data.dmem (word st2.data.dmem (F m + BitVec.ofNat 64 24)) n = todoL st.data.dmem P n :=
      todoL_congr fun j hj => by rw [hd3, hcopy j (by omega), hbk1 j (by omega)]
    refine .done _ ⟨word st2.data.dmem (F m + BitVec.ofNat 64 24), GrowOne.newCap 4 st1.data, ⟨hpc3,
      ⟨by reg_fast [] [], ?_, ?_, ?_, ?_, by rw [hd3, hw40]; exact hR.vhi, by rw [hd3]; exact hc',
        by rw [hd3], ⟨by rw [hd3]; exact hcfo.words, hm3.df.trans (hcfo.df.trans hR.cf.df),
          fun q hq hs => by rw [hd3]; exact hko2 q hq hs⟩⟩, ?_, ?_, by rw [hd3]; exact hM2, hA.p32, hA.nx32,
      hA.nlc1, by rw [htd]; exact hA.R⟩, by rw [← hnc] at hnewc; exact hnewc.1⟩
    · show st3.data.regs.get64 _ = _
      rw [show st3.data.regs.get64 .r15 = st2.data.regs.get64 .r15 by reg_fast [] [], hcs2 .r15 rfl]
      exact (show st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 by reg_fast [] []).trans hR.r15
    · show st3.data.regs.get64 _ = _
      rw [show st3.data.regs.get64 .r14 = st2.data.regs.get64 .r14 by reg_fast [] [], hcs2 .r14 rfl]
      exact (show st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 by reg_fast [] []).trans hR.r14
    · show st3.data.regs.get64 _ = _
      rw [reg_of hm3 bx7]
      exact load_eq (r := 0) rfl hFm2 (by decide)
    · show st3.data.regs.get64 _ = _
      rw [show st3.data.regs.get64 .rbp = st2.data.regs.get64 .rbp by reg_fast [] [], hcs2 .rbp rfl]
      exact (show st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp by reg_fast [] []).trans hR.rbp
    · show st3.data.regs.get64 _ = _
      rw [show st3.data.regs.get64 .r12 = st2.data.regs.get64 .r12 by reg_fast [] [], hcs2 .r12 rfl]
      exact (show st1.data.regs.get64 .r12 = st.data.regs.get64 .r12 by reg_fast [] []).trans hA.r12
    · show st3.data.regs.get64 _ = _
      rw [show st3.data.regs.get64 .r13 = st2.data.regs.get64 .r13 by reg_fast [] [], hcs2 .r13 rfl]
      exact (show st1.data.regs.get64 .r13 = st.data.regs.get64 .r13 by reg_fast [] []).trans hA.r13
