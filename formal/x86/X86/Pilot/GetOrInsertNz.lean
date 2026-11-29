module

public import X86.Pilot.GetOrInsert
public meta import X86.Code.F.Get_or_insert
public meta import X86.Sym
public meta import X86.Pilot.GetOrInsertOk

/-!
# `cpu::hints::WordMap::get_or_insert` with a nonnull table

`specNz`: `GetOrInsert.spec`'s composition again, the table pointer it leaves nonnull (`PostNz`), so that a caller
can call it again on the map. The last steps (`fin`, `end99`, `endFree`, `end93`) again, each also giving the
header's pointer word: the block the rehash allocated (nonnull by `__rust_alloc`'s contract), or the old one.
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

section
variable [AllocModel]

/-- The postcondition, the table nonnull. -/
def PostNz (m m' : MachineData) : Prop := Post m m' ∧ qOut m m' ≠ 0

variable [Host]

/-- The return, the header's pointer `Q`. -/
def RetQ (m : MachineData) (Q : BitVec 64) (st : MachineState) : Prop := Ret m st ∧ qOut m st.data = Q

/-- The pointer word after the final walk's insertion leaf. -/
theorem qS1 {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {d0 d : MachineData} (hA : AtFin m Q d0)
    (hd : d.dmem = d0.dmem) {st' : MachineState} (hm' : Match (EE m Q (jj m) d) wE.S1 st'.data) :
    qOut m st'.data = Q := by
  have N := hA.ne hpre
  have hj := N.j
  have qh := N.qh
  have qj := N.qj
  have hnw := N.hnw
  have hwf := EE_wf hpre hA hd N.j
  ok_split wE_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5
  have hf : SameOutside d0.dmem st'.data.dmem (fun q => ((Q + BitVec.ofNat 64 (24 * jj m)).toNat ≤ q.toNat ∧
      q.toNat < (Q + BitVec.ofNat 64 (24 * jj m)).toNat + 20) ∨
      ((selfOf m).toNat + 24 ≤ q.toNat ∧ q.toNat < (selfOf m).toNat + 32)) := by
    rw [← hd]
    refine (hm'.sameOutside_within hwf a8).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    · left; dsimp only at h1 h2; omega
    · right; dsimp only at h1 h2; omega
  unfold qOut
  refine (hf.word (a := selfOf m + BitVec.ofNat 64 8) fun b hb hx => ?_).trans hA.h8
  have e8 : (selfOf m + BitVec.ofNat 64 8).toNat = (selfOf m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have eb : (selfOf m + BitVec.ofNat 64 8 + BitVec.ofNat 64 b).toNat = (selfOf m).toNat + 8 + b := by
    rw [toNat_add_ofNat _ _ (by omega), e8]
  rw [eb] at hx
  omega

/-- The pointer word after the final walk's found leaf. -/
theorem qS2 {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {d0 d : MachineData} (hA : AtFin m Q d0)
    (hd : d.dmem = d0.dmem) {st' : MachineState} (hm' : Match (EE m Q (jj m) d) wE.S2 st'.data) :
    qOut m st'.data = Q := by
  have N := hA.ne hpre
  have hwf := EE_wf hpre hA hd N.j
  ok_split wE_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5
  unfold qOut
  rw [(Match.dmem_eq hm' hwf b4).trans hd]
  exact hA.h8

/-- `fin`, the pointer word `Q`. -/
theorem finNz {k : Nat} (hp : Placed code k)
    (hsl : Spec (Labels.label slotL) WordMapSlot.Pre WordMapSlot.Post) {m : MachineData} (hpre : Pre m)
    {Q : BitVec 64} {st : MachineState} (hA : AtFin m Q st.data)
    (hpc : st.pc = Labels.label slotL ∧ retOf st.data = Host.addrOf (k + 111)) :
    Eventually (step1 Host.exe) (RetQ m Q) st := by
  have N := hA.ne hpre
  have hj := N.j
  have qnw := N.qnw
  have n63 := N.n63
  refine call_leaf (env := EE m Q 0 st.data) (k := k) (i := 111) hpc hsl (finPre hpre hA)
    fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hax, hd, hsv⟩ := hq
  have hl : WordMapSlot.lenOf st.data = nnOf m := by
    show (reg st.data .rsi).toNat = _
    rw [hA.rsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hax' : reg st2.data .rax = BitVec.ofNat 64 (jj m) := by
    rw [show reg st2.data .rax = _ from hax, hl, show WordMapSlot.slotsOf st.data = Q from hA.rdi,
      show WordMapSlot.keyOf st.data = keyOf m from hA.rdx, finProbe hpre hA]
    rfl
  have hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r := hsv.1
  have hsp : rspOf st2.data = G m + BitVec.ofNat 64 16 := by
    rw [hsp2, hA.rsp, BitVec.add_assoc]
    rfl
  have hwf := EE_wf hpre hA hd hj
  have hm := EE_match hpre hA hcs hax' hsp
  have h13 : reg st2.data .r13 = BitVec.ofNat 64 (nnOf m) := (hcs .r13 rfl).trans hA.r13
  have m1 : Mapped st2.data.dmem (Q + BitVec.ofNat 64 (24 * jj m)) 24 := hd ▸ hA.map.shift (by omega)
  have ht := hA.tags _ hj
  unfold tagAt at ht
  rw [← hd] at ht
  have hl1 : (EE m Q (jj m) st2.data).load 1 0 1 = wordN st2.data.dmem (Q + BitVec.ofNat 64 (24 * jj m)) 1 := by
    rw [load_eqN (r := 1) rfl m1 (by decide), add_ofNat_zero]
  walk_leaves hp wE hwf hpc2 hm []
  · exfalso
    have h : (SBool.not (SBool.cmp .ult .W64 (.reg .rax) (.reg .r13))).eval (EE m Q (jj m) st2.data) = true := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, BitVec.ult, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    rw [show (EE m Q (jj m) st2.data).regs .rax = reg st2.data .rax from rfl, hax',
      show (EE m Q (jj m) st2.data).regs .r13 = reg st2.data .r13 from rfl, h13, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show jj m < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show nnOf m < 2 ^ 64 by omega)] at h
    exact h hj
  · have h0 := (tagByte (m1.mono (by decide)) ht hl1 hc.1).mp rfl
    refine .done _ ⟨finIns hpre hA hd hcs hsv.2.2 ?_ hm' hpc', qS1 hpre hA hd hm'⟩
    unfold tagAt
    rw [← hd]
    exact h0
  · have h0 := tagByte (m1.mono (by decide)) ht hl1 hc.1
    simp only [Bool.false_eq_true, false_iff] at h0
    refine .done _ ⟨finFound hpre hA hd hsv.2.2 ?_ hm' hpc', qS2 hpre hA hd hm'⟩
    unfold tagAt
    rw [← hd]
    exact ht.resolve_left h0

/-- `end99`, the pointer word `Q`. -/
theorem end99Nz {k : Nat} (hp : Placed code k) (hsl : Spec (Labels.label slotL) WordMapSlot.Pre WordMapSlot.Post)
    {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {d0 : MachineData} (hR : RC m Q (nOf m) d0)
    (hn : nOf m = 0) {st1 : MachineState} (hd : st1.data.dmem = d0.dmem) (hdf : st1.data.df = d0.df)
    (hsi : reg st1.data .rsi = Q) (hsp : rspOf st1.data = G m + BitVec.ofNat 64 16)
    (hpc : st1.pc = Host.addrOf (k + 99)) : Eventually (step1 Host.exe) (RetQ m Q) st1 := by
  have N := nq_of hpre hR.fresh
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hk1 : Kept m.dmem st1.data.dmem := hd ▸ hR.cf.kept
  have hwf := ER_wf hpre hk1 (ret := (Host.addrOf (k + 111)).toBitVec)
  have hm := ER_match hpre hsp (ret := (Host.addrOf (k + 111)).toBitVec)
  have hm0 := (stk hpre hk1 (b := G m) (n := 176) (by omega) (by omega)).1
  have hL : ∀ o, o + 8 ≤ 176 → (Sym.load 0 o 8).eval (ER m st1.data (Host.addrOf (k + 111)).toBitVec) =
      word d0.dmem (G m + BitVec.ofNat 64 o) := fun o ho => by
    rw [show (Sym.load 0 o 8).eval (ER m st1.data (Host.addrOf (k + 111)).toBitVec) = _ from
      load_eq (r := 0) rfl hm0 ho, hd]
  have hL4 : (Sym.load 0 20 4).eval (ER m st1.data (Host.addrOf (k + 111)).toBitVec) = valOf m := by
    rw [show (Sym.load 0 20 4).eval (ER m st1.data (Host.addrOf (k + 111)).toBitVec) = _ from
      load_eqN (r := 0) rfl hm0 (by decide), hd, hR.w20]
  ok_split w99_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  walk_leaves hp w99 hwf hpc hm []
  have hf := frR hm' hwf a11 (r := 0) rfl rfl
  rw [hd] at hf
  have hk' : Kept d0.dmem st'.data.dmem := by
    have h := hm'.kept hwf
    rw [show (ER m st1.data (Host.addrOf (k + 111)).toBitVec).mem0 = d0.dmem from hd] at h
    exact h
  refine finNz hp hsl hpre (atFin_of hpre hR (hf.mono fun q ⟨pr, hpr, h1, h2⟩ => ?_) (fun q _ hs => hk' q hs)
    (hm'.df.trans (hdf.trans hR.cf.df)) (fun p hp => ?_) ⟨?_, fun h => absurd hn h, fun q h1 _ => ?_⟩
    ((reg_of hm' a4).trans hsi) ((reg_of hm' a3).trans ((hL 24 (by decide)).trans hR.w24))
    ((reg_of hm' a2).trans ((hL 48 (by decide)).trans hR.w48))
    ((reg_of hm' a5).trans ((hL 48 (by decide)).trans hR.w48)) ((reg_of hm' a7).trans hsi)
    ((reg_of hm' a8).trans ((hL 24 (by decide)).trans hR.w24)) ((reg_of hm' a1).trans hL4)
    ((reg_of hm' a9).trans ((hL 40 (by decide)).trans hR.w40))
    ((reg_of hm' a10).trans ((hL 32 (by decide)).trans hR.w32)) ((reg_of hm' a6).trans (eval_ptr rfl 8))) hpc'
  · simp only [List.mem_singleton] at hpr
    subst hpr
    exact .inr (.inr ((inRange_iff (hpre.stk.wNw.mono (by omega))).mpr ⟨by dsimp only at h1; omega,
      by dsimp only at h2; omega⟩))
  · refine (hf.word fun b hb ⟨pr, hpr, h1, h2⟩ => ?_).trans (hR.cf.words p hp)
    have ho : 120 ≤ p.1 ∧ p.1 ≤ 168 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    simp only [List.mem_singleton] at hpr
    subst hpr
    dsimp only at h1 h2
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega
  · have hlv : ∀ q, live st'.data.dmem q = live d0.dmem q := live_eq hf fun b hb ⟨pr, hpr, h1, h2⟩ => by
      have kG := N.kG
      have bnw := N.bnw
      simp only [List.mem_singleton] at hpr
      subst hpr
      dsimp only at h1 h2
      rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
      omega
    rw [hlv]
    exact hR.adds.1
  · have hlv : ∀ q, live st'.data.dmem q = live d0.dmem q := live_eq hf fun b hb ⟨pr, hpr, h1, h2⟩ => by
      have kG := N.kG
      have bnw := N.bnw
      simp only [List.mem_singleton] at hpr
      subst hpr
      dsimp only at h1 h2
      rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
      omega
    rw [hlv]
    exact hR.adds.2 q h1

/-- `endFree`, the pointer word `Q`. -/
theorem endFreeNz {k : Nat} (hp : Placed code k)
    (hsl : Spec (Labels.label slotL) WordMapSlot.Pre WordMapSlot.Post)
    (hfr : Spec (Labels.label "free") FreePre FreePost) {m : MachineData} (hpre : Pre m) {Q : BitVec 64}
    {st : MachineState} (hR : RC m Q (nOf m) st.data) (hn : nOf m ≠ 0) {st1 : MachineState}
    (hm1 : Match (ER m st.data (Host.addrOf (k + 98)).toBitVec) w93.S1 st1.data)
    (hpc1 : st1.pc = Labels.label "free" ∧ retOf st1.data = Host.addrOf (k + 98)) :
    Eventually (step1 Host.exe) (RetQ m Q) st1 := by
  have N := nq_of hpre hR.fresh
  have O := no_of hpre hR.fresh hn
  have T := hpre.tbl hn
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have kG := N.kG
  have bnw := N.bnw
  have pW := O.pW
  have pG := O.pG
  have pQ := O.pQ
  have pnw := O.pnw
  have h63 := N.sz63
  have h16 := N.sz16
  have hk0 := hR.cf.kept
  have hwf := ER_wf hpre hk0 (ret := (Host.addrOf (k + 98)).toBitVec)
  ok_split w93_ok with c1 c2 c3 c4 d1 d2 d3 d4 d5
  have hf1' := frR hm1 hwf d4 (r := 0) rfl rfl
  have hf1 : SameOutside st.data.dmem st1.data.dmem (YF m) := hf1'.mono fun q ⟨pr, hpr, h1, h2⟩ => by
    simp only [List.mem_singleton] at hpr
    subst hpr
    exact .inr (.inr ⟨by dsimp only at h1; omega, by dsimp only at h2; omega⟩)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := (reg_of hm1 d2).trans (eval_ptr rfl 8)
  have hr1 : (rspOf st1.data).toNat = (rspOf m).toNat - 160 := by rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
  have hdi1 : reg st1.data .rdi = ptrW m := (reg_all hm1 d3 (by simp)).trans hR.rdi
  have hbx1 : reg st1.data .rbx = Q := (reg_of hm1 d1).trans hR.rsi
  have hPQ : ptrW m ≠ Q := fun h => by rw [h] at pQ; omega
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hf1' fun b hb ⟨pr, hpr, h1, h2⟩ => by
    simp only [List.mem_singleton] at hpr
    subst hpr
    dsimp only at h1 h2
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega
  have hlP : live st1.data.dmem (ptrW m) = some (24 * nOf m) := by
    rw [hlv1, hR.adds.2 _ hPQ]
    exact T.live
  have hwin : (win st1.data).toNat = (rspOf m).toNat - 160 - stack := by
    unfold win
    rw [toNat_below (by omega), hr1]
  have hpreF : FreePre st1.data := by
    refine ⟨⟨by omega, ?_, by unfold NoWrap; omega, by unfold Apart; omega,
      hm1.df.trans (hR.cf.df.trans hpre.stk.df)⟩, .inr ⟨24 * nOf m, ?_⟩⟩
    · exact (stk hpre (hk0.trans hk1) (b := win st1.data) (n := stack + 8) (by omega) (by omega)).1
    · rw [hdi1]
      exact ⟨hlP, T.map.of_kept (hk0.trans hk1), T.nw, T.tG, by unfold Apart; omega⟩
  refine call_leaf (env := ER m st.data (Host.addrOf (k + 98)).toBitVec) (k := k) (i := 98) hpc1 hfr hpreF
    fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨-, hq2⟩ := hq
  rw [hdi1] at hq2
  obtain ⟨hnone, hlPn, hlo, hafr, hsvo⟩ := hq2 _ hlP T.nz
  have hf2 : SameOutside st.data.dmem st2.data.dmem (YF m) := (hf1.trans hafr).mono fun q hq => by
    rcases hq with hq | hq | hq | hq
    · exact hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · rw [inRange_iff (by omega)] at hq
      exact .inr (.inr ⟨by omega, by omega⟩)
  have hko2 : ∀ q, ¬InRange (ptrW m) (24 * nOf m) q → (m.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome :=
    fun q hq hs => hsvo.2.1 q hq (hk1 q (hk0 q hs))
  have hsp2' : rspOf st2.data = G m + BitVec.ofNat 64 16 := by
    rw [hsp2, hsp1, BitVec.add_assoc]
    rfl
  have m0 : Mapped st2.data.dmem (G m) 176 := mapG hpre hko2
  have hwfF : (ER m st2.data (Host.addrOf (k + 111)).toBitVec).WF := by env_auto
  have hmF := ER_match hpre hsp2' (ret := (Host.addrOf (k + 111)).toBitVec)
  have hGw : ∀ o, 16 ≤ o → o + 8 ≤ 176 → word st2.data.dmem (G m + BitVec.ofNat 64 o) =
      word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o h1 h2 => hf2.word fun b hb => YF_G hpre h1 (by omega)
  have hL : ∀ o, 16 ≤ o → o + 8 ≤ 176 → (Sym.load 0 o 8).eval (ER m st2.data (Host.addrOf (k + 111)).toBitVec) =
      word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o h1 h2 => by
    rw [show (Sym.load 0 o 8).eval (ER m st2.data (Host.addrOf (k + 111)).toBitVec) = _ from
      load_eq (r := 0) rfl m0 h2, hGw o h1 h2]
  have hL4 : (Sym.load 0 20 4).eval (ER m st2.data (Host.addrOf (k + 111)).toBitVec) = valOf m := by
    rw [show (Sym.load 0 20 4).eval (ER m st2.data (Host.addrOf (k + 111)).toBitVec) = _ from
      load_eqN (r := 0) rfl m0 (by decide), hf2.wordN fun b hb => YF_G hpre (o := 20) (by decide) (by omega),
      hR.w20]
  have hbx2 : reg st2.data .rbx = Q := (hsvo.1 .rbx rfl).trans hbx1
  ok_split wF_ok with e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  walk_leaves hp wF hwfF hpc2 hmF []
  have hf3' := frR hm' hwfF e11 (r := 0) rfl rfl
  have hf3 : SameOutside st2.data.dmem st'.data.dmem (YF m) := hf3'.mono fun q ⟨pr, hpr, h1, h2⟩ => by
    simp only [List.mem_singleton] at hpr
    subst hpr
    exact .inr (.inr ⟨by dsimp only at h1; omega, by dsimp only at h2; omega⟩)
  have hlv3 : ∀ q, live st'.data.dmem q = live st2.data.dmem q := live_eq hf3' fun b hb ⟨pr, hpr, h1, h2⟩ => by
    simp only [List.mem_singleton] at hpr
    subst hpr
    dsimp only at h1 h2
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega
  have hk3 := hm'.kept hwfF
  have hf23 : SameOutside st.data.dmem st'.data.dmem (YF m) := (hf2.trans hf3).mono fun q hq => hq.elim id id
  refine finNz hp hsl hpre (atFin_of hpre hR (hf23.mono fun q hq => YF_XE hpre hq)
    (fun q hq hs => hk3 q (hsvo.2.1 q hq (hk1 q hs))) (hm'.df.trans (hsvo.2.2.trans (hm1.df.trans hR.cf.df)))
    (fun p hp => ?_) ⟨?_, fun _ => ⟨?_, fun i hi => ?_⟩, fun q h1 h2 => ?_⟩
    ((reg_of hm' e4).trans hbx2) ((reg_of hm' e3).trans ((hL 24 (by decide) (by decide)).trans hR.w24))
    ((reg_of hm' e2).trans ((hL 48 (by decide) (by decide)).trans hR.w48))
    ((reg_of hm' e5).trans ((hL 48 (by decide) (by decide)).trans hR.w48)) ((reg_of hm' e7).trans hbx2)
    ((reg_of hm' e8).trans ((hL 24 (by decide) (by decide)).trans hR.w24)) ((reg_of hm' e1).trans hL4)
    ((reg_of hm' e9).trans ((hL 40 (by decide) (by decide)).trans hR.w40))
    ((reg_of hm' e10).trans ((hL 32 (by decide) (by decide)).trans hR.w32)) ((reg_of hm' e6).trans (eval_ptr rfl 8)))
    hpc'
  · have ho : 120 ≤ p.1 ∧ p.1 ≤ 168 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact (hf23.word fun b hb => YF_G hpre (by omega) (by omega)).trans (hR.cf.words p hp)
  · rw [hlv3, hlo _ hPQ.symm, hlv1]
    exact hR.adds.1
  · rw [hlv3]
    exact hlPn
  · refine (hf3' _ fun hx => ?_).trans (hnone i hi)
    obtain ⟨pr, hpr, h1, h2⟩ := hx
    simp only [List.mem_singleton] at hpr
    subst hpr
    dsimp only at h1 h2
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega
  · rw [hlv3, hlo q (h2.resolve_left hn), hlv1]
    exact hR.adds.2 q h1

/-- `end93`, the pointer word `Q`. -/
theorem end93Nz {k : Nat} (hp : Placed code k) (hsl : Spec (Labels.label slotL) WordMapSlot.Pre WordMapSlot.Post)
    (hfr : Spec (Labels.label "free") FreePre FreePost) {m : MachineData} (hpre : Pre m) {Q : BitVec 64}
    {st : MachineState} (hR : RC m Q (nOf m) st.data) (hpc : st.pc = Host.addrOf (k + 93)) :
    Eventually (step1 Host.exe) (RetQ m Q) st := by
  have N := nq_of hpre hR.fresh
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hwf := ER_wf hpre hR.cf.kept (ret := (Host.addrOf (k + 98)).toBitVec)
  have hm := ER_match hpre hR.rsp (ret := (Host.addrOf (k + 98)).toBitVec)
  ok_split w93_ok with c1 c2 c3 c4 d1 d2 d3 d4 d5
  have hm0 := (stk hpre hR.cf.kept (b := G m) (n := 176) (by omega) (by omega)).1
  have hcap : (ER m st.data (Host.addrOf (k + 98)).toBitVec).load 0 56 8 = nW m := by
    rw [load_eq (r := 0) rfl hm0 (by decide), hR.w56]
    exact hpre.cap
  have hcz : ∀ b : Bool, (SBool.cmp .eq .W64 (.load 0 56 8) (.lit 0)).eval (ER m st.data
      (Host.addrOf (k + 98)).toBitVec) = b → (b = true ↔ nOf m = 0) := fun b h => by
    subst h
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hcap, beq_iff_eq, ← BitVec.toNat_inj,
      BitVec.toNat_ofNat, Nat.zero_mod]
    rfl
  walk_leaves hp w93 hwf hpc hm []
  · have hn := (hcz _ hc.1).mp rfl
    exact end99Nz hp hsl hpre hR hn (Match.dmem_eq hm' hwf c3) hm'.df ((reg_all hm' c2 (by simp)).trans hR.rsi)
      ((reg_of hm' c1).trans (eval_ptr rfl 16)) hpc'
  · have hn := hcz _ hc.1
    simp only [Bool.false_eq_true, false_iff] at hn
    exact endFreeNz hp hsl hfr hpre hR hn hm' hpc'

/-- **The contract, the table nonnull**: `spec`'s, the header's pointer word nonzero after the call. -/
theorem specNz {k : Nat} (hp : Placed code k)
    (hsl : Spec (Labels.label slotL) WordMapSlot.Pre WordMapSlot.Post)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hfr : Spec (Labels.label "free") FreePre FreePost) : Spec (Host.addrOf k) Pre PostNz := by
  intro m hpre
  have hwf := EA_wf (k := k) hpre
  have hm := EA_match (k := k) hpre
  have h16 : (EA k m).load 1 16 8 = nW m := EA_load hpre (o := 16) (by decide)
  have h24 : (EA k m).load 1 24 8 = lenW m := EA_load hpre (o := 24) (by decide)
  walk_leaves hp wA hwf rfl hm []
  · have hng := (grow_test h16 h24 hpre.lenB hc.1).mp rfl
    have hn : nOf m ≠ 0 := by unfold grOf grows at hng; omega
    exact X86.Eventually.mono (finNz hp hsl hpre (noGrow hpre hm' hng) hpc') fun _ ⟨⟨h1, h2, h3⟩, hq⟩ =>
      ⟨h1, h2, h3, hq ▸ (hpre.tbl hn).nz⟩
  · have hg := grow_test h16 h24 hpre.lenB hc.2.1
    simp only [Bool.false_eq_true, false_iff] at hg
    replace hg : grOf m := by unfold grOf at hg ⊢; exact Decidable.of_not_not hg
    refine X86.Eventually.bind (toAlloc hp hra hpre hm' hpc' hg) fun st2 ⟨hpc2, Q, hA⟩ => ?_
    refine X86.Eventually.bind (fromAlloc hp hpre hA hpc2) fun st3 hZ => ?_
    refine X86.Eventually.bind (zLoop hp hpre hZ) fun st4 ⟨hpc4, hR⟩ => ?_
    exact X86.Eventually.bind (rLoop hp hsl hpre hR hpc4) fun st5 ⟨hpc5, hR5⟩ =>
      X86.Eventually.mono (end93Nz hp hsl hfr hpre hR5 hpc5) fun _ ⟨⟨h1, h2, h3⟩, hq⟩ =>
        ⟨h1, h2, h3, hq ▸ hA.p0⟩
  · exfalso
    have h := magic_test h16 hc.1
    simp only [Bool.false_eq_true, false_iff] at h
    exact h hpre.big

end

end

end X86.Pilot.GetOrInsert
