module

public import X86.Pilot.SdHead0
public import X86.Cfg.Tac2Kit
public meta import X86.Code.F.Statement_statement_digest_33f03de4
public meta import X86.Sym

/-!
# `statement_digest`: out of the loop

From the head after the last turn: `w64` to the exit (86), `w86` to `free(cells)` (the cells' capacity is nonzero),
back at 91 (`E91`): the vector holds every word's bytes, the cells' block gone from the registry.
-/

namespace X86.Pilot.Sd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Statement_statement_digest_33f03de4 X86.Pilot.SdWalks
open X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.PushKit

@[expose] public section

/-- A zero test that held. -/
theorem cmpZT [Labels] {E : Env} {s : Sym} (hc : (SBool.cmp .eq .W64 s (.lit 0)).eval E = true) : s.eval E = 0 := by
  simp only [SBool.eval, eqN, decide_eq_true_eq] at hc
  exact BitVec.eq_of_toNat_eq hc

/-- A zero test (`test r, r`) that held. -/
theorem andT [Labels] {E : Env} {a : Reg64}
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg a) (.reg a)) (.lit 0)).eval E = true) : E.regs a = 0 := by
  have := cmpZT hc
  simp only [Sym.eval, andZ] at this
  exact this

section
variable [AllocModel]

/-- **The vector through writes** that keep every byte outside `Rf`, bytes of the entry's data memory off the header,
and keep the registry but at a block apart from the vector. -/
theorem vecOk_keepOut {G : ByteVecKit.Geo} {m : MachineData} {d d' : DataMem} {bs : List UInt8}
    (hv : VecOk G m d bs) {X Rf : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hk : ∀ q, ¬Rf q → (d.get? q).isSome → (d'.get? q).isSome)
    (hX : ∀ q, X q → ((m.dmem.get? q).isSome ∧ ¬InRange (V G m) 24 q) ∨ InRange base size q)
    (hR : ∀ q, Rf q → (m.dmem.get? q).isSome ∧ ¬InRange (V G m) 24 q)
    (hlv : live d' (ptrW d (V G m)) = live d (ptrW d (V G m))) : VecOk G m d' bs := by
  have hd := hv.hdr
  have hsN := hd.sNw
  unfold NoWrap at hsN
  have hs : ∀ i < 24, ¬X (V G m + BitVec.ofNat 64 i) := fun i hi hx => by
    rcases hX _ hx with h | h
    · exact h.2 (by rw [inRange_iff hsN, toNat_add_ofNat _ _ (by omega)]; omega)
    · have := hd.sG
      have b0 := base_nw (self := ‹AllocModel›)
      unfold Apart at this
      unfold NoWrap at b0
      rw [inRange_iff b0, toNat_add_ofNat _ _ (by omega)] at h
      omega
  have hw : ∀ o, o + 8 ≤ 24 → word d' (V G m + BitVec.ofNat 64 o) = word d (V G m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun j hj => by rw [← add_ofNat_add]; exact hs _ (by omega)
  have hc : capW d' (V G m) = capW d (V G m) := by
    have := hw 0 (by decide)
    rw [show V G m + BitVec.ofNat 64 0 = V G m from BitVec.add_zero _] at this
    unfold capW; rw [this]
  have hp : ptrW d' (V G m) = ptrW d (V G m) := hw 8 (by decide)
  have hl : lenW d' (V G m) = lenW d (V G m) := by unfold lenW; rw [hw 16 (by decide)]
  have hnone : ∀ i < capW d (V G m), ¬X (ptrW d (V G m) + BitVec.ofNat 64 i) ∧
      ¬Rf (ptrW d (V G m) + BitVec.ofNat 64 i) := fun i hi => by
    have hn := hv.fresh i hi
    refine ⟨fun hx => ?_, fun hr => by have := (hR _ hr).1; rw [hn] at this; exact absurd this (by decide)⟩
    rcases hX _ hx with h | h
    · have := h.1; rw [hn] at this; exact absurd this (by decide)
    · obtain ⟨-, -, -, hnw, hg, -, -⟩ := hd.own (by omega)
      have b0 := base_nw (self := ‹AllocModel›)
      unfold Apart at hg
      unfold NoWrap at b0 hnw
      rw [inRange_iff b0, toNat_add_ofNat _ _ (by omega)] at h
      omega
  refine ⟨⟨fun i hi => hk _ (fun hr => (hR _ hr).2 ?_) (hd.sMap i hi), hd.sNw, hd.sG, hd.sW,
    by rw [hc, hl]; exact hd.lenle, by rw [hc]; exact hd.capOk, fun h0 => ?_⟩, by rw [hl]; exact hv.len, ?_,
    by rw [hc, hp]; exact hv.fresh⟩
  · rw [inRange_iff hsN, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [hc] at h0 ⊢
    rw [hp, hlv]
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hd.own h0
    exact ⟨o1, o2, fun i hi => hk _ (hnone i (by omega)).2 (o3 i hi), o4, o5, o6, o7⟩
  · rw [hp, bytesOf_congr hf fun i hi => (hnone i (by have := hd.lenle; have := hv.len; omega)).1]
    exact hv.bytes

variable [XHostV]

/-- Back from `free(cells)` at directive 91. -/
structure E91 (k : Nat) (m : MachineData) (dw : Nat → BitVec 64) (d0 : DataMem) (c cw : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 91)
  rsp : rspOf st.data = Z m + BitVec.ofNat 64 16
  rbp : st.data.regs.get64 .rbp = Z m + BitVec.ofNat 64 48
  cf : CallFrame m (Z m) (wsL m dw c cw) st.data
  vec : VecOk Gv (mH m d0) st.data.dmem (bsP m dw (8 + (nC m + 1)))
  reg : ∀ q, q ≠ ptrW st.data.dmem (Z m + BitVec.ofNat 64 72) → live st.data.dmem q = live m.dmem q ∨
    live st.data.dmem q = none
  fr : SameOutside m.dmem st.data.dmem (Fr m)

/-- **Out of the loop.** -/
theorem exit64 {k : Nat} (hp : Placed code k) (hlibc : Alloc.Libc) {m : MachineData} (hpre : Pre m)
    {dw : Nat → BitVec 64} {d0 : DataMem} {c cw : BitVec 64} (fx : Fx m dw d0 c cw) (st : MachineState)
    (hH : Hd k m dw d0 c cw (8 + (nC m + 1)) st) : Eventually stepX (E91 k m dw d0 c cw) st := by
  have g := geo hpre.sp hpre.kNw
  have hZ := g.hZ; have hK := g.hK; have h0 := g.h0; have k0 := g.k0; have e0 := g.e0
  have hal := hpre.al
  obtain ⟨zM, zNw⟩ := kPart g hpre.kMap (fx.k0.trans hH.mid.cf.kept) (b := Z m) (n := 288)
    (by omega_only [hZ, hK, h0]) (by omega_only [hZ, hK, h0, k0])
  let E := Env.ofMachine st.data [(Z m, 288)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨zM, zNw⟩] []
  have hm : Match E S64 st.data := by match_with using [S64] [hH.rsp, hH.rbp] [hZ, hal, h0]
  ok_split w64_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
  have h14 : st.data.regs.get64 .r14 = 0 := by rw [hH.r14]; simp only [show ¬8 + (nC m + 1) ≤ 8 by omega, ↓reduceIte]
  have heq : st.data.regs.get64 .r12 = st.data.regs.get64 .rbx := by
    rw [hH.r12, hH.rbx]; simp only [show ¬8 + (nC m + 1) ≤ 8 by omega, ↓reduceIte]
    rw [show 8 + (nC m + 1) - 8 = nC m + 1 by omega]
  have hww0 : writesWithin w64.S0 [] = true := by simp only [writesWithin, a4, List.all_nil]
  walk_open hp w64 hwf hH.pc hm [] [] as st1 hm1 hc1 hpc1
  rotate_left
  · exact absurd heq (cmpEqF hc1.1)
  · exact absurd h14 (andF hc1.2.2.1)
  · exact absurd h14 (andF hc1.2.2.1)
  · exact absurd h14 (andF hc1.2.1)
  have hq1 : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q =>
    hm1.sameOutside_within hwf hww0 q fun ⟨_, hp, _⟩ => by simp at hp
  obtain ⟨hM1, hR1, hL1⟩ := memSame hq1 hm1.df hH.mid hH.reg hH.lc
  have hsp1 : rspOf st1.data = Z m + BitVec.ofNat 64 16 := (reg_of hm1 a3).trans (eval_ptr rfl 16)
  have hbp1 : st1.data.regs.get64 .rbp = Z m + BitVec.ofNat 64 48 := (reg_of hm1 a2).trans (eval_ptr rfl 48)
  -- `w86`
  have hk1 : Kept m.dmem st1.data.dmem := fx.k0.trans hM1.cf.kept
  obtain ⟨zM1, -⟩ := kPart g hpre.kMap hk1 (b := Z m) (n := 288) (by omega_only [hZ, hK, h0])
    (by omega_only [hZ, hK, h0, k0])
  let E1 := Env.ofMachine st1.data [(Z m, 288)] (fun _ => 0) (Host.addrOf (k + 91)).toBitVec
  have hwf1 : E1.WF := by env_with [⟨zM1, zNw⟩] []
  have hm1' : Match E1 S86 st1.data := by match_with using [S86] [hsp1, hbp1] [hZ, hal, h0]
  ok_split w86_ok with b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
  have hL : ∀ o, o + 8 ≤ 288 → E1.load 0 o 8 = word st1.data.dmem (Z m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl zM1 ho
  have hwL : ∀ p ∈ wsL m dw c cw, word st1.data.dmem (Z m + BitVec.ofNat 64 p.1) = p.2 := hM1.cf.words
  have hw24 : word st1.data.dmem (Z m + BitVec.ofNat 64 24) = cw := hwL (24, cw) (by simp [wsL])
  have hw32 : word st1.data.dmem (Z m + BitVec.ofNat 64 32) = c := hwL (32, c) (by simp [wsL])
  have cL := fx.cL
  walk_open hp w86 hwf1 hpc1 hm1' [] [] as st2 hm2 hc2 hpc2
  · exfalso
    have := cmpZT hc2.1
    change E1.load 0 24 8 = 0 at this
    rw [hL 24 (by decide), hw24] at this
    rw [this] at cL
    exact absurd cL (by simp)
  have hsp2 : rspOf st2.data = Z m + BitVec.ofNat 64 8 := (reg_of hm2 b9).trans (eval_ptr rfl 8)
  have hrdi : reg st2.data .rdi = c := by
    show st2.data.regs.get64 .rdi = c
    rw [reg_of hm2 b7]
    show E1.load 0 32 8 = _
    rw [hL 32 (by decide), hw32]
  have hf2 := frR hm2 hwf1 b11 (r := 0) rfl rfl
  have hX2 : ∀ q : BitVec 64, (∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))],
      (Z m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (Z m).toNat + p.2.2) →
      (Z m).toNat + 8 ≤ q.toNat ∧ q.toNat < (Z m).toNat + 16 := fun q hq => walkIv (by decide) hq
  have hM2 := Mid.walkX hM1 hf2 (hm2.kept hwf1) hm2.df
    (fun q hq => inWin hpre g fx (hX2 q hq).1 (by have := (hX2 q hq).2; omega)) fun p hp j hj hx => by
      have ho := wsL_off hp
      have hx' := hX2 _ hx
      rw [bZ, ← add_ofNat_add, zN g (a := p.1 + j) (by omega)] at hx'
      omega_only [hx', ho, hj]
  -- the stack, the cells' block and the registry, as numbers
  have kG := hpre.kG
  have b0 := base_nw (self := ‹AllocModel›)
  have cN := fx.cN
  have cG := fx.cG
  have aK := fresh_apart fx.cnone fx.cN hpre.kMap (by omega) (by omega)
  unfold Apart at kG cG aK
  unfold NoWrap at b0 cN
  have hk2 : Kept m.dmem st2.data.dmem := fx.k0.trans hM2.cf.kept
  have hwin : (win st2.data).toNat = (Z m).toNat + 8 - stack := by
    unfold win; rw [hsp2, toNat_below (by rw [zN g (a := 8) (by omega_only [])]; omega_only [hZ, h0]),
      zN g (a := 8) (by omega_only [])]
  obtain ⟨wM, wN⟩ := kPart g hpre.kMap hk2 (b := win st2.data) (n := stack + 8) (by rw [hwin]; omega_only [hZ, hK, h0])
    (by rw [hwin]; omega_only [hZ, hK, h0, k0])
  have hlv2 : ∀ q, live st2.data.dmem q = live st1.data.dmem q := MallocKit.live_eq hf2 fun i hi hx => by
    have := hX2 _ hx
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega_only [this, kG, hZ, hK, h0, hi]
  have hlc2 : live st2.data.dmem c = some (cw.toNat * 16) := by rw [hlv2]; exact hL1
  have hP : FreePre st2.data := by
    refine ⟨⟨by rw [hsp2, zN g (a := 8) (by omega_only [])]; omega_only [hZ, h0], wM, wN,
      by unfold Apart; rw [hwin]; omega_only [kG, hZ, hK, h0], hm2.df.trans ((hm1.df.trans hH.mid.cf.df).trans
      hpre.df)⟩, .inr ⟨cw.toNat * 16, by rw [hrdi]; exact hlc2, by rw [hrdi]; exact fx.cM.of_kept hM2.cf.kept,
      by rw [hrdi]; exact fx.cN, by rw [hrdi]; exact fx.cG, ?_⟩⟩
    rw [hrdi]; unfold Apart; rw [hwin]; omega_only [aK, hZ, hK, h0]
  let X : BitVec 64 → Prop := fun q => InRange c (cw.toNat * 16) q ∨ InRange base size q ∨
    InRange (win st2.data) stack q
  have hXn : ∀ q, X q → (q.toNat < c.toNat ∨ c.toNat + cw.toNat * 16 ≤ q.toNat → False) ∨ InRange base size q ∨
      ((Z m).toNat + 8 - stack ≤ q.toNat ∧ q.toNat < (Z m).toNat + 8) := fun q hq => by
    rcases hq with hq | hq | hq
    · rw [inRange_iff cN] at hq; exact .inl fun h => by omega
    · exact .inr (.inl hq)
    · rw [inRange_iff (by rw [hwin]; omega_only [hZ, h0, e0]), hwin] at hq
      exact .inr (.inr ⟨hq.1, by omega_only [hq, hZ, h0]⟩)
  refine CallFrame.free hM2.cf hpc2 hlibc.free hP (X := X) (Rf := InRange c (cw.toNat * 16)) (fun d' hq => by
      have := hq.2 (cw.toNat * 16) (by rw [hrdi]; exact hlc2) (by rw [hrdi]; exact fx.c0)
      rw [hrdi] at this
      exact ⟨this.2.2.2.1, this.2.2.2.2⟩) (fun p hp j hj hx => by
      have ho := wsL_off hp
      rw [bZ, ← add_ofNat_add] at hx
      have e := zN g (a := p.1 + j) (by omega)
      rcases hXn _ hx with h | h | h
      · exact h (by rw [e]; omega_only [aK, hZ, hK, h0, ho, hj])
      · rw [inRange_iff b0, e] at h; omega_only [h, kG, hZ, hK, h0, ho, hj]
      · rw [e] at h; omega_only [h, ho, hj]) fun st3 hpc3 hsp3 hq3 hcfo hcs3 => .done _ ?_
  have hfree := hq3.2 (cw.toNat * 16) (by rw [hrdi]; exact hlc2) (by rw [hrdi]; exact fx.c0)
  rw [hrdi] at hfree
  obtain ⟨-, hlive3, hother3, hafr3, hsav3⟩ := hfree
  have hcnone : ∀ q, InRange c (cw.toNat * 16) q → m.dmem.get? q = none := fun q hr => by
    obtain ⟨j, hj, rfl⟩ := of_inRange hr
    exact fx.cnone j hj
  have hcd0 : ∀ q, InRange c (cw.toNat * 16) q → (d0.get? q).isSome := fun q hr => by
    obtain ⟨j, hj, rfl⟩ := of_inRange hr
    exact fx.cM j hj
  obtain ⟨wM0, -⟩ := kPart g hpre.kMap fx.k0 (b := win st2.data) (n := stack + 8)
    (by rw [hwin]; omega_only [hZ, hK, h0]) (by rw [hwin]; omega_only [hZ, hK, h0, k0])
  have z72 := zN g (a := 72) (by omega_only [])
  have hnotV : ∀ q, (q.toNat < (Z m).toNat + 72 ∨ (Z m).toNat + 96 ≤ q.toNat) →
      ¬InRange (V Gv (mH m d0)) 24 q := fun q h hv => by
    rw [vZ, inRange_iff (by rw [z72]; omega_only [hZ, h0, e0]), z72] at hv
    omega
  have hXv : ∀ q, X q → (((mH m d0).dmem.get? q).isSome ∧ ¬InRange (V Gv (mH m d0)) 24 q) ∨
      InRange base size q := fun q hq => by
    rcases hq with hq | hq | hq
    · refine .inl ⟨hcd0 q hq, hnotV q ?_⟩
      rw [inRange_iff cN] at hq
      omega_only [hq, aK, hZ, hK, h0]
    · exact .inr hq
    · have hq' := hq
      rw [inRange_iff (by rw [hwin]; omega_only [hZ, h0, e0]), hwin] at hq'
      exact .inl ⟨mapped_at wM0 (by unfold NoWrap; rw [hwin]; omega_only [hZ, h0, e0]) (by rw [hwin]; omega)
        (by rw [hwin]; omega), hnotV q (by omega_only [hq', hZ, h0])⟩
  -- the vector's buffer is not the cells' block
  have hv2 := hM2.vec
  have hlen := hv2.len
  have hle := hv2.hdr.lenle
  rw [bsP_length m dw (by omega)] at hlen
  have hcap : capW st2.data.dmem (V Gv (mH m d0)) ≠ 0 := by omega
  have hpc : ptrW st2.data.dmem (V Gv (mH m d0)) ≠ c := fun he => by
    have h1 := hv2.fresh 0 (by omega)
    rw [BitVec.add_zero, he] at h1
    have h2 := fx.cM 0 (by omega)
    rw [BitVec.add_zero] at h2
    change d0.get? c = none at h1
    rw [h1] at h2
    exact absurd h2 (by decide)
  have hv3 := vecOk_keepOut hv2 hafr3 hsav3.2.1 hXv (fun q hr => ⟨hcd0 q hr, hnotV q (by
    rw [inRange_iff cN] at hr; omega_only [hr, aK, hZ, hK, h0])⟩) (hother3 _ hpc)
  have hpw : ∀ d : DataMem, ptrW d (V Gv (mH m d0)) = word d (Z m + BitVec.ofNat 64 80) := fun d => by
    unfold ptrW; rw [vZ, ← add_ofNat_add]
  have hp32 : ptrW st3.data.dmem (V Gv (mH m d0)) = ptrW st2.data.dmem (V Gv (mH m d0)) := by
    rw [hpw, hpw]
    refine hafr3.word fun j hj hx => ?_
    rw [← add_ofNat_add] at hx
    have e := zN g (a := 80 + j) (by omega)
    rcases hXn _ hx with h | h | h
    · exact h (by rw [e]; omega_only [aK, hZ, hK, h0, hj])
    · rw [inRange_iff b0, e] at h; omega_only [h, kG, hZ, hK, h0, hj]
    · rw [e] at h; omega_only [h, hj]
  have hp21 : ptrW st2.data.dmem (V Gv (mH m d0)) = ptrW st1.data.dmem (V Gv (mH m d0)) := by
    rw [hpw, hpw]
    refine hf2.word fun j hj hx => ?_
    have := hX2 _ hx
    rw [← add_ofNat_add, zN g (a := 80 + j) (by omega)] at this
    omega
  have hk3 : Kept m.dmem st3.data.dmem := fun q hq => by
    refine hcfo.kept q (fun hr => ?_) (fx.k0 q hq)
    rw [hcnone q hr] at hq
    exact absurd hq (by decide)
  refine ⟨hpc3, rsp_back (o := 8) hsp2 hsp3, (hcs3 .rbp rfl).trans ((reg_of hm2 b8).trans (eval_ptr rfl 48)),
    CallFrame.rebase hcfo rfl hk3, hv3, fun q hq => ?_, ?_⟩
  · rw [← vZ m d0, hp32, hp21] at hq
    by_cases hqc : q = c
    · subst hqc; exact .inr hlive3
    · rw [hother3 q hqc, hlv2]
      rcases hR1 q hqc with h | h | h
      · exact .inl h
      · exact .inr h
      · exact absurd h.2 (by rw [← vZ m d0]; exact hq)
  · refine (fx.fr0.trans (hM2.fr.trans hafr3)).mono fun q hq => ?_
    rcases hq with hq | (hq | hq | hq) | hq
    · exact hq
    · have : InRange (Wc Gv (mH m d0)) (stack + 264 + 256) q := hq
      rw [inRange_iff (by rw [wcN g d0]; omega_only [hZ, h0, e0]), wcN g d0] at this
      exact .inl (inK g (by omega_only [this, hZ, h0]) (by omega_only [this, hZ, h0]))
    · exact .inr (.inl hq)
    · exact .inr (.inr (none_of_kept fx.k0 hq))
    · rcases hq with hq | hq | hq
      · exact .inr (.inr (hcnone q hq))
      · exact .inr (.inl hq)
      · rw [inRange_iff (by rw [hwin]; omega_only [hZ, h0, e0]), hwin] at hq
        exact .inl (inK g (by omega_only [hq, hZ, h0]) (by omega_only [hq, hZ, h0]))

end

end

end X86.Pilot.Sd
