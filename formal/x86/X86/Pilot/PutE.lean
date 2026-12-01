module

public import X86.Pilot.PutD2

/-!
# `Mem::put`: an edge's `store`

`stepE`: `w56` from `H56` reads edge `e` (in range, the model's walk being defined) and calls `store(p, v)` on its
cell; `A69` is the point after it returns: on the tag 1 the model's `store` failed, else it gave the decoded `Mem`.
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Code.F.Put_b99e3a94 X86.Pilot.PutWalks

@[expose] public section

variable [AllocModel]

/-- The work list's bytes miss the `Mem`, its header and the registry. -/
theorem buf_notNear {m : MachineData} (hpre : Pre m) {d : DataMem} {P : BitVec 64} {cap n : Nat} {mw : MemW}
    (hM : Mm m d P cap n mw) {i : Nat} (hi : i < cap * 4) : ¬Near d (MOf m) (P + BitVec.ofNat 64 i) := by
  rintro (h | h | h)
  · exact not_inRange_of_apart (buf_hdr hpre hM) hM.pnw hpre.call.hNw hi h
  · exact hM.paway i hi h
  · exact not_inRange_of_apart hM.pg hM.pnw base_nw hi h

/-- The work list's bytes miss the window. -/
theorem buf_notWin {m : MachineData} (hpre : Pre m) {d : DataMem} {P : BitVec 64} {cap n : Nat} {mw : MemW}
    (hM : Mm m d P cap n mw) {i : Nat} (hi : i < cap * 4) : ¬Win m (P + BitVec.ofNat 64 i) := fun h =>
  (win_away hpre hM h).2 i hi rfl

variable [XHostV]

/-- Back from an edge's `store(p, v)`, `nx` the next edge; the work list's block as before. -/
structure A69 (k : Nat) (m : MachineData) (st : MachineState) (P : BitVec 64) (cap n : Nat) (mw : MemW)
    (f g e p nx : Nat) : Prop where
  pc : st.pc = Host.addrOf (k + 69)
  rsp : rspOf st.data = F m + BitVec.ofNat 64 8
  r15 : reg st.data .r15 = MOf m
  r14 : reg st.data .r14 = (vOf m).1
  rbx : reg st.data .rbx = P
  rbp : reg st.data .rbp = BitVec.ofNat 64 n
  r12 : reg st.data .r12 = BitVec.ofNat 64 nx
  r13 : reg st.data .r13 = BitVec.ofNat 64 p
  vhi : word st.data.dmem (F m + BitVec.ofNat 64 40) = (vOf m).2
  capw : word st.data.dmem (F m + BitVec.ofNat 64 16) = BitVec.ofNat 64 cap
  ptrw : word st.data.dmem (F m + BitVec.ofNat 64 24) = P
  cf : CallFrameOut m (F m) (ws m) (InMem m.dmem (MOf m)) st.data
  edge : mw.edges e = (p, nx)
  p32 : p < 2 ^ 32
  nx32 : nx < 2 ^ 32
  ne : e ≠ noEdge
  elt : ¬mw.ned ≤ e
  bnz : P ≠ 0
  bl : live st.data.dmem P = some (cap * 4)
  bm : Mapped st.data.dmem P (cap * 4)
  bn : NoWrap P (cap * 4)
  bg : Apart P (cap * 4) base size
  bold : ∀ i < cap * 4, InMem m.dmem (MOf m) (P + BitVec.ofNat 64 i) ∨ m.dmem.get? (P + BitVec.ofNat 64 i) = none
  le : n ≤ cap
  c1 : 1 ≤ cap
  cB : cap ≤ 2 ^ 34
  nlc : n + lc mw ≤ 2 ^ 32 + 1
  err : wordN st.data.dmem (F m + BitVec.ofNat 64 48) 1 = 1#64 → ∃ x, mw.store p (vOf m) = .error x
  ok : wordN st.data.dmem (F m + BitVec.ofNat 64 48) 1 ≠ 1#64 → ∃ lk : Bool,
    mw.store p (vOf m) = .ok (lk, memOf st.data.dmem (MOf m)) ∧
    wordN st.data.dmem (F m + BitVec.ofNat 64 49) 1 = (if lk then 1#64 else 0#64) ∧
    Mm m st.data.dmem P cap n (memOf st.data.dmem (MOf m))
  R : contW (vOf m) f (walkE (vOf m) (g + 1) e (todoL st.data.dmem P n) mw) = R0 m

theorem stepE {k : Nat} (hp : Placed code k) (hst : Spec (Labels.label storeL) Store.Pre Store.PostX)
    {m : MachineData} (hpre : Pre m) {st : MachineState} {f g e : Nat} (hH : H56 k m st f g e) :
    Eventually (stepX) (fun s => ∃ P cap n mw g' p nx, g = g' + 1 ∧ A69 k m s P cap n mw f g' e p nx) st := by
  obtain ⟨hpc, P, cap, n, mw, hR, hM, hr12, he32, hne, hW⟩ := hH
  rcases g with _ | g'
  · exact absurd (by rw [← hW]; simp [walkE, hne, contW]) hpre.fit
  have hdec := hM.dec
  have hned : e < lenAt st.data.dmem (at' (MOf m) 80) := by
    rcases Nat.lt_or_ge e (lenAt st.data.dmem (at' (MOf m) 80)) with h | h
    · exact h
    · have h' : mw.ned ≤ e := by rw [← hdec]; exact h
      exact absurd (by rw [← hW]; simp [walkE, hne, h', contW]) hpre.fit
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hko : KeptOut m.dmem st.data.dmem (InMem m.dmem (MOf m)) := fun q hq hs => hR.cf.kept q hq hs
  have hFm := fr_kept hpre hko
  have mFn := (fr_map hpre).2
  have hMm := hdr_kept hpre hko
  have hC := ExecScalarsKeep.vec_part hM.inv.edges
  have hc0 : (vblk st.data.dmem (at' (MOf m) 80) 8).2 ≠ 0 := by omega
  have hCo := hM.inv.own _ mem_edges hc0
  have hCv : (vblk st.data.dmem (at' (MOf m) 80) 8).1 = ptrAt st.data.dmem (at' (MOf m) 80) := rfl
  have hCn : (ptrAt st.data.dmem (at' (MOf m) 80)).toNat + (vblk st.data.dmem (at' (MOf m) 80) 8).2 ≤ 2 ^ 64 :=
    hCo.2
  have eB : (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * e)).toNat =
      (ptrAt st.data.dmem (at' (MOf m) 80)).toNat + 8 * e := toNat_add_ofNat _ _ (by omega)
  have hEm : Mapped st.data.dmem (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * e)) 8 :=
    mapped_sub hCo.1 hCo.2 (by rw [hCv, eB]; omega) (by rw [hCv, eB]; omega)
  have hEn : NoWrap (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * e)) 8 := by
    unfold NoWrap; rw [eB]; omega
  have hcs : cStk = 4096 := rfl
  have aW := blk_win hpre hM.eff hM.inv mem_edges hc0
  have aWF := LogBelow.apart_in aW (b := F m) (k := 120) (by rw [g1, g2]; omega_only [g3])
    (by rw [g1, g2]; omega_only [g3, g4, hcs])
  have aFE : Apart (F m) 120 (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * e)) 8 :=
    LogBelow.apart_in (apart_symm aWF) (by rw [hCv, eB]; omega) (by rw [hCv, eB]; omega)
  have aFM : Apart (F m) 120 (MOf m) 104 := apart_symm ((fr_hdr hpre).mono (by decide) (Nat.le_refl _))
  have aME : Apart (MOf m) 104 (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * e)) 8 :=
    (LogBelow.apart_in (apart_symm (hM.hdr _ mem_edges hc0))
      (b := ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * e)) (k := 8) (by rw [hCv, eB]; omega)
      (by rw [hCv, eB]; omega)).mono (by decide) (Nat.le_refl _)
  have aFE' := aFE
  unfold Apart at aFE aFM aME
  let E := Env.ofMachine st.data [(F m, 120), (MOf m, 104),
    (ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * e), 8)] (fun _ => 0) (Host.addrOf (k + 69)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hFm, mFn⟩, ⟨hMm.mono (by decide), hpre.call.hNw.mono (by decide)⟩, ⟨hEm, hEn⟩]
      [aFE, aFM, aME]
  have hm : Match E S56 st.data := by
    match_with using [S56] [hR.rsp, hR.r15] []
    have hb2 : E.base 2 = ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * e) := Env.base_eq rfl
    have hl88 : E.load 1 88 8 = ptrAt st.data.dmem (at' (MOf m) 80) := by
      rw [load_eq (r := 1) rfl (hMm.mono (by decide)) (by decide)]
      unfold ptrAt at'
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h12 : E.regs .r12 = BitVec.ofNat 64 e := hr12
    have i0 : BitVec.ofInt 64 0 = BitVec.ofNat 64 0 := by decide
    rw [hb2]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hl88, h12, i0, Store.trunc32]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
    omega
  ok_split w56_ok with cs0 k0 ax0 sp0 mem0 rg0 k1 ax1 cx1 dx1 si1 di1 sp1 r81 r121 r131 ra1 ww1 rg1
  have hl96 : E.load 1 96 8 = BitVec.ofNat 64 (lenAt st.data.dmem (at' (MOf m) 80)) := by
    rw [load_eq (r := 1) rfl (hMm.mono (by decide)) (by decide)]
    unfold lenAt at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h12 : E.regs .r12 = BitVec.ofNat 64 e := hr12
  have hlenB : lenAt st.data.dmem (at' (MOf m) 80) < 2 ^ 64 := (word st.data.dmem _).isLt
  have hedge : mw.edges e = ((E.load 2 0 4).toNat, (E.load 2 4 4).toNat) := by
    rw [load_eqN (r := 2) rfl hEm (by decide), load_eqN (r := 2) rfl hEm (by decide), BitVec.add_zero, ← hdec]
    show pairAt _ _ _ e = _
    unfold pairAt u32
    simp only [hned, ↓reduceIte]
    rw [show at' (ptrAt st.data.dmem (at' (MOf m) 80)) (8 * e + 4) =
      ptrAt st.data.dmem (at' (MOf m) 80) + BitVec.ofNat 64 (8 * e) + BitVec.ofNat 64 4 by
        unfold at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    rfl
  walk_open hp w56 hwf hpc hm [] [] as st1 hm1 hc1 hpc1
  · have hc := hc1.1
    simp only [SBool.eval, Sym.eval, hl96, h12, Store.trunc32, CmpOp.apply, low_W64, Bool.or_eq_true, beq_iff_eq,
      BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Width.bits] at hc
    rcases hc with h | h
    · omega
    · have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hF8 : NoWrap (F m) 8 := mFn.mono (by decide)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m) 8) :=
    (frR hm1 hwf ww1 (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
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
  have hwk1 : ∀ t, 8 ≤ t → t + 8 ≤ 120 →
      word st1.data.dmem (F m + BitVec.ofNat 64 t) = word st.data.dmem (F m + BitVec.ofNat 64 t) :=
    fun t h1 h2 => hf1.word fun i hi h => by
      unfold NoWrap at hF8
      rw [X86.Sym.inRange_iff hF8, BitVec.add_assoc, ← BitVec.ofNat_add,
        toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, h2, hi])] at h
      omega
  have hcf1 : CallFrame st.data (F m) (ws m) st1.data :=
    CallFrame.walk (CallFrame.rebase hR.cf hR.cf.df (Kept.refl _)) hm1 hwf ww1 (r := 0) rfl
      (by simp [wordsAvoid, ws]) fun q hq hne => absurd (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]) hne
  have hsp1 : rspOf st1.data = F m := by reg_fast [] []
  have hdi1 : reg st1.data .rdi = F m + BitVec.ofNat 64 48 := by show st1.data.regs.get64 _ = _; reg_fast [] []
  have hsi1 : reg st1.data .rsi = MOf m := by
    show st1.data.regs.get64 _ = _; rw [reg_of hm1 si1]; exact hR.r15
  have hko1 : KeptOut m.dmem st1.data.dmem (InMem m.dmem (MOf m)) := fun q hq hs => hk1 q (hko q hq hs)
  have hP := storePre hpre hsp1 (o := 48) (.inr rfl) hdi1 hsi1 hM1.inv hM1.eff hko1 (hm1.df.trans hR.cf.df)
  have hp32 := load4_lt E 2 0
  have hnx32 := load4_lt E 2 4
  have hcO : Store.cOf st1.data = (E.load 2 0 4).toNat := by
    unfold Store.cOf; rw [show reg st1.data .rdx = _ from reg_of hm1 dx1]; show (E.load 2 0 4).toNat % _ = _; omega
  have hsv1 : sv st1.data = vOf m := by
    unfold sv Store.vlo Store.vhi
    rw [show reg st1.data .rcx = _ from reg_of hm1 cx1, show reg st1.data .r8 = _ from reg_of hm1 r81]
    show (E.regs .r14, E.load 0 40 8) = _
    rw [load_eq (r := 0) rfl hFm (by decide)]
    exact Prod.ext hR.r14 hR.vhi
  have hFm1 : Mapped st1.data.dmem (F m) 120 := hFm.of_kept hk1
  have hfrX : ∀ t, 64 ≤ t → t < 120 → ¬(Near st1.data.dmem (MOf m) (F m + BitVec.ofNat 64 t) ∨
      SY st1.data (F m + BitVec.ofNat 64 t) ∨ st1.data.dmem.get? (F m + BitVec.ofNat 64 t) = none) :=
    fun t h1 h2 h => by
      rcases h with h | h | h
      · exact win_near hpre hM1.eff (fr_win hpre h2) h
      · exact notSY hpre hsp1 (.inr rfl) hdi1 (.inr h1) h2 h
      · have := hFm1 t h2; rw [h] at this; exact absurd this (by decide)
  refine CallFrame.free hcf1 hpc1 hst hP (X := fun q => Near st1.data.dmem (MOf m) q ∨ SY st1.data q ∨
    st1.data.dmem.get? q = none) (Rf := InArr st1.data.dmem (MOf m)) (fun d' hq => ⟨fun q hq' => ?_, ?_⟩)
    (fun p hp j hj => ?_) fun st2 hpc2 hsp2 hq hcfo hcs2 => .done _ ?_
  · have hs : (st1.data.dmem.get? q).isSome := by
      rcases h : st1.data.dmem.get? q with _ | x
      · exact absurd (.inr (.inr h)) hq'
      · rfl
    exact (storeAfter hpre hsp1 (.inr rfl) hdi1 hsi1 hM1.inv hM1.hdr hM1.eff hko1 (hm1.df.trans hR.cf.df)
      hq).2.2.2.1 q (fun h => hq' (.inl h)) (fun h => hq' (.inr (.inl h))) hs
  · obtain ⟨-, -, -, -, -, -, -, -, hsv⟩ := hq
    rwa [show Store.MOf st1.data = MOf m from hsi1] at hsv
  · have hp1 : 64 ≤ p.1 ∧ p.1 ≤ 112 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfrX _ (by omega) (by omega)
  obtain ⟨hE, hO, hW2, hK2, hL2, -, -, -⟩ :=
    storeAfter hpre hsp1 (.inr rfl) hdi1 hsi1 hM1.inv hM1.hdr hM1.eff hko1 (hm1.df.trans hR.cf.df) hq
  rw [hM1.dec, hcO, hsv1] at hE hO
  have hbq : ∀ i < cap * 4, st2.data.dmem.get? (P + BitVec.ofNat 64 i) = st1.data.dmem.get? (P + BitVec.ofNat 64 i) :=
    fun i hi => hK2 _ (buf_notNear hpre hM1 hi) (fun h => buf_notWin hpre hM1 hi (syWin hpre hsp1 (.inr rfl) hdi1 h))
      (hM1.pmap i hi)
  have hbl : live st2.data.dmem P = some (cap * 4) :=
    hL2 P (cap * 4) (by have := hM.c1; omega) hM1.plive hM1.pmap hM1.paway
  have hbm : Mapped st2.data.dmem P (cap * 4) := fun i hi => by rw [hbq i hi]; exact hM1.pmap i hi
  have hle := hM.le
  have htd2 : todoL st2.data.dmem P n = todoL st.data.dmem P n := todoL_congr fun j hj => by
    rw [← hbk1 j (by omega)]
    unfold u32 at'
    exact congrArg BitVec.toNat (wordN_congr fun t ht => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hbq _ (by omega))
  have hwk2 : ∀ t, 8 ≤ t → t + 8 ≤ 48 →
      word st2.data.dmem (F m + BitVec.ofNat 64 t) = word st.data.dmem (F m + BitVec.ofNat 64 t) := fun t h1 h2 => by
    rw [← hwk1 t h1 (by omega)]
    exact word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hW2 _ (fr_win hpre (by omega)) (notSY hpre hsp1 (.inr rfl) hdi1 (.inl (by omega)) (by omega))
        (hFm1 _ (by omega))
  have e49 : F m + BitVec.ofNat 64 48 + BitVec.ofNat 64 1 = F m + BitVec.ofNat 64 49 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨P, cap, n, mw, g', (E.load 2 0 4).toNat, (E.load 2 4 4).toNat, rfl, hpc2, by rw [hsp2, hsp1], ?_, ?_, ?_,
    ?_, ?_, ?_, by rw [hwk2 40 (by decide) (by decide)]; exact hR.vhi,
    by rw [hwk2 16 (by decide) (by decide)]; exact hR.capw, by rw [hwk2 24 (by decide) (by decide)]; exact hR.ptrw,
    ⟨hcfo.words, hcfo.df.trans hR.cf.df, fun q hq hs => ?_⟩, hedge, hp32, hnx32, hne, fun h => by
      rw [← hdec] at h
      have : (memOf st.data.dmem (MOf m)).ned = lenAt st.data.dmem (at' (MOf m) 80) := rfl
      omega, hM.pnz, hbl,
    hbm, hM.pnw, hM.pg, hM.pold, hM.le, hM.c1, hM.cB, hM.nlc, hE, fun h => ?_, by rw [htd2]; exact hW⟩
  · show st2.data.regs.get64 _ = _; rw [hcs2 .r15 rfl]
    exact (show st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 by reg_fast [] []).trans hR.r15
  · show st2.data.regs.get64 _ = _; rw [hcs2 .r14 rfl]
    exact (show st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 by reg_fast [] []).trans hR.r14
  · show st2.data.regs.get64 _ = _; rw [hcs2 .rbx rfl]
    exact (show st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx by reg_fast [] []).trans hR.rbx
  · show st2.data.regs.get64 _ = _; rw [hcs2 .rbp rfl]
    exact (show st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp by reg_fast [] []).trans hR.rbp
  · show st2.data.regs.get64 _ = _; rw [hcs2 .r12 rfl, reg_of hm1 r121, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  · show st2.data.regs.get64 _ = _; rw [hcs2 .r13 rfl, reg_of hm1 r131, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  · by_cases ha : InArr st1.data.dmem (MOf m) q
    · rcases hM1.eff.inMem ⟨_, mem_arr, ha⟩ with h | h
      · exact absurd h hq
      · rw [h] at hs; exact absurd hs (by decide)
    · exact hcfo.kept q ha (hR.cf.kept q hq hs)
  · obtain ⟨lk, h1, h2, h3, h4, h5, h6⟩ := hO h
    rw [e49] at h2
    have hlc := lc_store h1 hp32
    refine ⟨lk, h1, h2, h3, h4, h5, rfl, (store_fields h1).2.2.2.2.trans hM.ned, hM.pnz, hbl, hbm, hM.pnw, hM.pg,
      hM.pold, fun i hi hin => ?_, hM.le, hM.c1, hM.cB, by have := hM.nlc; omega⟩
    obtain ⟨b, hb, hb'⟩ := hin
    obtain ⟨hk', he'⟩ := inRange_eq hb'
    rcases h6 b hb _ hk' with h' | h'
    · rw [he'] at h'; exact hM1.paway i hi h'
    · rw [he'] at h'; have := hM1.pmap i hi; rw [h'] at this; exact absurd this (by decide)

end

end X86.Pilot.Put
