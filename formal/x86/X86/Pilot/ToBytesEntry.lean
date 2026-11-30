module

public import X86.Pilot.ToBytesPoint
public import X86.Pilot.ToBytesS38
public import X86.Pilot.MallocKit
public import X86.Pilot.RustAlloc
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `AggregateProof::to_bytes`: the entry

`entry`: `w0` pushes, saves `out` at `160(%rsp)` and calls `malloc(8)` (`MallocKit`, the frame `Stk 272`); `w15`
stores the vector's header (capacity 8, the block, length 8) and the point's count in the block, then enters the
point loop (`A28 0`) or, with no point, goes past it (`A38`). `mid_entry`: the cut's `Mid` from the header's words,
the block fresh and the frame.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel]

/-- `malloc`'s frame view of the window: 272 bytes of pushes and slots below the return address. -/
theorem stkT {m : MachineData} (h : Win G m) : Stk 272 m := by
  obtain ⟨hB, hW, hE, -, -⟩ := gT h
  have hs := h.sp
  have w0 := h.wNw
  have gc : G.c = 264 := rfl
  rw [gc] at hs w0
  unfold NoWrap at w0
  have hw : (MallocKit.W 272 m).toNat = (rspOf m).toNat - (stack + 272) := toNat_below (by omega_only [hs])
  have e : MallocKit.W 272 m = Wc G m + BitVec.ofNat 64 248 := by
    apply BitVec.eq_of_toNat_eq
    rw [hw, toNat_add_ofNat _ _ (by omega_only [hW, hE])]
    omega_only [hW, hs]
  have wM := h.wMap
  have wN := h.wNw
  have wG := h.wG
  rw [gc] at wM wN wG
  refine ⟨by omega_only [hs], ?_, ?_, ?_, h.df⟩
  · rw [e]; exact wM.shift (by omega_only [])
  · rw [e]; exact wN.shift (by omega_only []) (by omega_only [])
  · rw [e]
    unfold Apart at wG ⊢
    rw [toNat_add_ofNat _ _ (by omega_only [hW, hE])]
    omega_only [wG]

omit [AllocModel] in
theorem rT (m : MachineData) : MallocKit.R 272 m = B G m + BitVec.ofNat 64 8 := by
  show rspOf m - BitVec.ofNat 64 272 = rspOf m - BitVec.ofNat 64 280 + BitVec.ofNat 64 8
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := (rspOf m).isLt
  omega

/-- A frame byte below the return address is in the window. -/
theorem xf_frame {m : MachineData} (h : Win G m) {q : BitVec 64} (h1 : (B G m).toNat + 8 ≤ q.toNat)
    (h2 : q.toNat < (B G m).toNat + 280) : Xf G m q := by
  obtain ⟨hB, hW, hE, -, -⟩ := gT h
  have wN := h.wNw
  have gc : G.c = 264 := rfl
  rw [gc] at wN
  unfold NoWrap at wN
  refine .inl ((inRange_iff (by rw [gc]; omega_only [wN])).mpr ⟨by omega_only [hB, hW, h1], ?_⟩)
  rw [gc]
  omega_only [hB, hW, h2]

/-- **The entry's `Mid`**: the header (capacity 8, the block, length 8), the block holding the point's count, fresh. -/
theorem mid_entry {m d : MachineData} (h : Win G m) (hcf : CallFrame m (B G m) (wsB m) d)
    (hfr : SameOutside m.dmem d.dmem (Xf G m)) {P : BitVec 64} (hP0 : P ≠ 0) (hnw : NoWrap P 8)
    (hnone : ∀ i < 8, m.dmem.get? (P + BitVec.ofNat 64 i) = none) (hmap : Mapped d.dmem P 8)
    (hreg : Apart P 8 base size) (hlv : live d.dmem P = some 8) (hc : word d.dmem (V G m) = 8#64)
    (hp : word d.dmem (V G m + BitVec.ofNat 64 8) = P) (hl : word d.dmem (V G m + BitVec.ofNat 64 16) = 8#64)
    (hb : word d.dmem P = sw m 16) (hlvm : Lv m d.dmem) : Mid G (wsB m) m (ptB m 0) d := by
  obtain ⟨hB, hW, hE, -, hV⟩ := gT h
  obtain ⟨fM, fN, fG⟩ := frameT h (Kept.refl m.dmem)
  have hk := hcf.kept
  have wM := h.wMap
  have gc : G.c = 264 := rfl
  have vM : Mapped m.dmem (V G m) 24 := hdr_mapped h
  have hC : capW d.dmem (V G m) = 8 := by unfold capW; rw [hc]; rfl
  have hPtr : ptrW d.dmem (V G m) = P := hp
  have hL : lenW d.dmem (V G m) = 8 := by unfold lenW; rw [hl]; rfl
  unfold Apart at fG
  have aW : Apart P 8 (Wc G m) (stack + 256) :=
    fresh_apart hnone hnw (wM.mono (by rw [gc]; omega)) (by decide) (by omega)
  have aV : Apart P 8 (V G m) 24 := fresh_apart hnone hnw vM (by decide) (by decide)
  refine ⟨⟨hcf, ⟨⟨vM.of_kept hk, by unfold NoWrap; omega_only [hV, hB, hE],
    by unfold Apart; omega_only [hV, fG],
    by unfold Apart; omega_only [hV, hB, hW], by rw [hC, hL]; exact Nat.le_refl _, by rw [hC]; decide,
    fun _ => ?_⟩, ?_, ?_, ?_⟩, hfr⟩, hlvm⟩
  · rw [hC, hPtr]
    exact ⟨hP0, hlv, hmap, hnw, hreg, aW, aV⟩
  · rw [hL, ptB_length]
  · rw [ptB_length, Nat.mul_zero, Nat.add_zero, hPtr, bytes8 hmap, hb]
    simp [ptB, bytesOf]
  · rw [hC, hPtr]
    exact hnone

omit [AllocModel] in
/-- `test x, x` then `je`: taken exactly on zero. -/
theorem tst0 (x : BitVec 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = true ↔ x = 0 := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq]
  rfl

omit [AllocModel] in
theorem keepR [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = E.regs q :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

variable [XHost]

/-- **The entry**: the pushes, `malloc(8)`, the header and the point's count; the point loop or past it. -/
theorem entry {k : Nat} (hp : Placed code k) (hlibc : Alloc.Libc) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => A28 k m 0 st ∨ A38 k m st) ⟨m, Host.addrOf k⟩ := by
  have hwin := hpre.win
  obtain ⟨hB, hW, hE, hal, hV⟩ := gT hwin
  obtain ⟨fM, fN, fG⟩ := frameT hwin (Kept.refl m.dmem)
  have hstk := stkT hwin
  have hS := hpre.self
  obtain ⟨sF, -, -⟩ := hS.frame hwin (by decide)
  have sF' := sF
  unfold Apart at sF'
  have sF24 : (selfOf m).toNat + 24 ≤ (B G m).toNat ∨ (B G m).toNat + 288 ≤ (selfOf m).toNat := by
    omega_only [sF']
  have sM : Mapped m.dmem (selfOf m) 24 := hS.map.mono (by decide)
  let E0 := Env.ofMachine m [(B G m, 288), (selfOf m, 24)] (fun _ => 0) (Host.addrOf (k + 15)).toBitVec
  have hwf : E0.WF := by env_with [⟨fM, fN⟩, ⟨sM, hS.nw.mono (by decide)⟩] [sF24]
  have h280 : B G m + BitVec.ofNat 64 280 = rspOf m := below_add _ _
  have hsp0 : rspOf m = B G m + BitVec.ofNat 64 280 := h280.symm
  have hsi0 : m.regs.get64 .rsi = selfOf m := rfl
  have hm : Match E0 S0 m := by match_with using [S0] [hsp0, hsi0] [hal]
  ok_split w0_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
  have l8 : (Sym.load 1 8 8).eval E0 = pointP m := by
    show E0.load 1 8 8 = _
    rw [load_eq (r := 1) rfl sM (by decide)]
    rfl
  have l16 : (Sym.load 1 16 8).eval E0 = sw m 16 := by
    show E0.load 1 16 8 = _
    rw [load_eq (r := 1) rfl sM (by decide)]
    rfl
  walk_open hp w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have e8 : (B G m + BitVec.ofNat 64 8).toNat = (B G m).toNat + 8 := toNat_add_ofNat _ _ (by omega_only [hB, hE])
  have hsp1 : rspOf st1.data = MallocKit.R 272 m := (reg_of hm1 a5).trans ((eval_ptr rfl 8).trans (rT m).symm)
  have n8 : NoWrap (B G m + BitVec.ofNat 64 8) 272 := by
    show (B G m + BitVec.ofNat 64 8).toNat + 272 ≤ 2 ^ 64
    rw [e8]
    omega_only [hB, hE]
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (MallocKit.R 272 m) 272) :=
    (frR hm1 hwf a16 (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      rw [rT, inRange_iff n8, e8]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega_only [h1, h2]
  have hw1 : ∀ o, o + 8 ≤ 288 →
      word st1.data.dmem (B G m + BitVec.ofNat 64 o) = (loadSym w0.S0.mem 0 o 8).eval E0 :=
    fun o ho => hm1.word hwf (r := 0) (sz := 288) (by rw [a17]; rfl) rfl ho
  have a18 : loadSym w0.S0.mem 0 280 8 = .load 0 280 8 := beq_iff_eq.mp w0_ret
  have hcf1 : CallFrame m (B G m) (wsB m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [wsB, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hw1 176 (by decide), a9]; rfl
    · rw [hw1 232 (by decide), a10]; rfl
    · rw [hw1 240 (by decide), a11]; rfl
    · rw [hw1 248 (by decide), a12]; rfl
    · rw [hw1 256 (by decide), a13]; rfl
    · rw [hw1 264 (by decide), a14]; rfl
    · rw [hw1 272 (by decide), a15]; rfl
    · rw [hw1 280 (by decide), a18]
      show E0.load 0 280 8 = _
      rw [load_eq (r := 0) rfl fM (by decide), h280]
  have hdi : (reg st1.data .rdi).toNat = 8 := by
    rw [show reg st1.data .rdi = _ from reg_of hm1 a3]
    rfl
  refine call_leaf hpc1 hlibc.mallocOk (mallocPre hstk hsp1 hk1 hm1.df) fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨h0, hF, -, hadd, hfrm, hfr12, hsv⟩ := afterMalloc hstk hsp1 hk1 hf1 hq
  rw [hdi] at hF hadd hfrm hfr12
  obtain ⟨hW272, -⟩ := hstk.nat
  have hs0 := hstk.sp
  unfold Apart at fG
  have gc : G.c = 264 := rfl
  have wN := hwin.wNw
  rw [gc] at wN
  unfold NoWrap at wN
  have hcf2 : CallFrame m (B G m) (wsB m) st2.data := hcf1.call hsv hfr12 fun p hp i hi hx => by
    have hp' : 176 ≤ p.1 ∧ p.1 ≤ 280 := by
      simp only [wsB, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [← add_ofNat_add] at hx
    have eN : (B G m + BitVec.ofNat 64 (p.1 + i)).toNat = (B G m).toNat + (p.1 + i) :=
      toNat_add_ofNat _ _ (by omega_only [hB, hE, hp', hi])
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (fM _ (by omega_only [hp', hi])) hx
    · rw [inRange_iff base_nw, eN] at hx
      have b0 := base_nw (self := ‹AllocModel›)
      unfold NoWrap at b0
      omega_only [hx, fG, hp', hi]
    · rw [inRange_iff (hstk.wNw.mono (by omega_only [])), eN, hW272] at hx
      omega_only [hx, hB, hp', hs0]
  obtain ⟨P, hPdef⟩ : ∃ P, reg st2.data .rax = P := ⟨_, rfl⟩
  rw [hPdef] at hF hadd hfrm h0
  have hk2 := hcf2.kept
  obtain ⟨fM2, -, -⟩ := frameT hwin hk2
  have pM : Mapped st2.data.dmem P 8 := hF.2.2.1
  have aPB : Apart P 8 (B G m) 288 := fresh_apart hF.2.1 hF.1 fM (by decide) (by decide)
  have aPB' := aPB
  unfold Apart at aPB'
  let E2 := Env.ofMachine st2.data [(B G m, 288), (P, 8)] (fun _ => 0) 0
  have hwf2 : E2.WF := by env_with [⟨fM2, fN⟩, ⟨pM, hF.1⟩] [aPB']
  have hsp2' : rspOf st2.data = B G m + BitVec.ofNat 64 16 := by
    rw [hsp2, hsp1, rT, BitVec.add_assoc]
    rfl
  have hra : st2.data.regs.get64 .rax = P := hPdef
  have hm2 : Match E2 S15 st2.data := by match_with using [S15] [hsp2', hra] [hal]
  have h13 : st2.data.regs.get64 .r13 = sw m 16 := (hsv.1 .r13 rfl).trans ((reg_of hm1 a6).trans l16)
  have h14 : st2.data.regs.get64 .r14 = 8#64 := (hsv.1 .r14 rfl).trans (reg_of hm1 a7)
  have hbx : st2.data.regs.get64 .rbx = pointP m := (hsv.1 .rbx rfl).trans ((reg_of hm1 a2).trans l8)
  have hbp : st2.data.regs.get64 .rbp = selfOf m := (hsv.1 .rbp rfl).trans (reg_of hm1 a4)
  have hlv2 : live st2.data.dmem P = some 8 := hadd.1
  have hreg := hF.2.2.2
  have hreg' := hreg
  unfold Apart at hreg'
  -- the cut's `Mid` after `w15`'s writes, either leaf
  have key : ∀ (S : SState) (st3 : MachineState), Match E2 S st3.data →
      writesWithin S [(0, 120, 144), (1, 0, 8)] = true → S.regions = [288, 8] →
      loadSym S.mem 0 136 8 = .reg .r14 → loadSym S.mem 1 0 8 = .reg .r13 → loadSym S.mem 0 128 8 = .reg .rax →
      loadSym S.mem 0 120 8 = .reg .r14 → Mid G (wsB m) m (ptB m 0) st3.data := by
    intro S st3 hm3 hww hrg x136 x0 x128 x120
    have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf2
    have hcf3 : CallFrame m (B G m) (wsB m) st3.data := hcf2.walk hm3 hwf2 hww (r := 0) rfl rfl
      fun q hq hne b sz' hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact absurd rfl hne
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          exact aPB
    have hw3 : ∀ o, o + 8 ≤ 288 →
        word st3.data.dmem (B G m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval E2 :=
      fun o ho => hm3.word hwf2 (r := 0) (sz := 288) (by rw [hrg]; rfl) rfl ho
    have hf23 := hm3.sameOutside_within hwf2 hww
    have hX : ∀ q, (∃ p ∈ [((0 : Nat), (120 : Nat), (144 : Nat)), (1, 0, 8)], ∃ b sz,
        E2.regions[p.1]? = some (b, sz) ∧
        b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) →
        ((B G m).toNat + 120 ≤ q.toNat ∧ q.toNat < (B G m).toNat + 144) ∨ InRange P 8 q := by
      intro q ⟨p, hp, b, sz, hb, h1, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [E2, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inl ⟨h1, h2⟩
      · simp only [E2, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        have pN := hF.1
        unfold NoWrap at pN
        exact .inr ((inRange_iff hF.1).mpr ⟨by omega_only [h1], by omega_only [h2]⟩)
    have hl23 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := by
      refine MallocKit.live_eq hf23 fun i hi hx => ?_
      · have b0 := base_nw (self := ‹AllocModel›)
        unfold NoWrap at b0
        have eb : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [b0, hi])
        rcases hX _ hx with hx | hx
        · rw [eb] at hx
          omega_only [hx, fG, hi]
        · rw [inRange_iff hF.1, eb] at hx
          omega_only [hx, hreg', hi]
    have hlv3 : live st3.data.dmem P = some 8 := by rw [hl23]; exact hlv2
    have hlvm : Lv m st3.data.dmem := fun q hq => by
      rw [hl23]
      refine hadd.2 q fun e => ?_
      have h0 := hF.2.1 0 (by decide)
      rw [BitVec.add_zero, ← e] at h0
      rw [h0] at hq
      exact absurd hq (by decide)
    have hfr : SameOutside m.dmem st3.data.dmem (Xf G m) := (hfrm.trans hf23).mono fun q hq => by
      rcases hq with (hq | hq | hq) | hq
      · exact .inr (.inr (none_of_in hF.2.1 hq))
      · exact .inr (.inl hq)
      · refine .inl ((inRange_iff (by rw [gc]; omega_only [wN])).mpr ?_)
        rw [inRange_iff (hstk.wNw.mono (by omega_only [])), hW272] at hq
        rw [gc]
        omega_only [hq, hW, hs0]
      · rcases hX q hq with hq | hq
        · exact xf_frame hwin (by omega_only [hq]) (by omega_only [hq])
        · exact .inr (.inr (none_of_in hF.2.1 hq))
    have hb : word st3.data.dmem P = sw m 16 := by
      have := hm3.word hwf2 (r := 1) (sz := 8) (by rw [hrg]; rfl) rfl (o := 0) (by decide)
      rw [BitVec.add_zero, x0] at this
      exact this.trans h13
    refine mid_entry hwin hcf3 hfr h0 hF.1 hF.2.1 (pM.of_kept hk3) hreg hlv3 ?_ ?_ ?_ hb hlvm
    · rw [vB, hw3 120 (by decide), x120]
      exact h14
    · rw [vB, ← add_ofNat_add, hw3 128 (by decide), x128]
      exact hra
    · rw [vB, ← add_ofNat_add, hw3 136 (by decide), x136]
      exact h14
  ok_split w15_ok with b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 c6 c7 c8 c9 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12
  walk_open hp w15 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st2.data.regs.get64 .rax) (st2.data.regs.get64 .rax))
      (BitVec.ofNat 64 0) = true := hc3.1
    rw [hra] at h
    exact h0 ((tst0 _).mp h)
  · have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st2.data.regs.get64 .r13) (st2.data.regs.get64 .r13))
      (BitVec.ofNat 64 0) = true := hc3.1
    rw [h13] at h
    have hz : sw m 16 = 0 := (tst0 _).mp h
    have hN : pointN m = 0 := by unfold pointN; rw [hz]; rfl
    have hM := key _ st3 hm3 c8 c9 c4 c5 c6 c7
    rw [show ptB m 0 = ptB m (pointN m) by rw [hN]] at hM
    exact .done _ (.inr ⟨hpc3, (reg_of hm3 c3).trans (eval_ptr rfl 16),
      (hm3.calleeSaved c1 .rbp rfl).trans hbp, hM⟩)
  · have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st2.data.regs.get64 .r13) (st2.data.regs.get64 .r13))
      (BitVec.ofNat 64 0) = false := hc3.1
    rw [h13] at h
    have hz : sw m 16 ≠ 0 := fun e => by
      rw [(tst0 _).mpr e] at h
      exact absurd h (by decide)
    have hN : 0 < pointN m := by
      unfold pointN
      exact Nat.pos_of_ne_zero fun e => hz (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
    have hM := key _ st3 hm3 d11 d12 d7 d8 d9 d10
    refine .done _ (.inl ⟨hpc3, hN, (reg_of hm3 d2).trans (eval_ptr rfl 16), ?_, ?_,
      (reg_of hm3 d3).trans (eval_ptr rfl 32), (reg_of hm3 d5).trans (eval_ptr rfl 48),
      (reg_of hm3 d6).trans (eval_ptr rfl 120), (keepR hm3 d1 (by simp)).trans hbp, hM⟩)
    · rw [keepR hm3 d1 (by simp)]
      show st2.data.regs.get64 .rbx = _
      rw [hbx]
      simp
    · rw [reg_of hm3 d4]
      show BinOp.apply .add .W64 (st2.data.regs.get64 .rbx) (BinOp.apply .shl .W64 (st2.data.regs.get64 .r13)
        (BitVec.ofNat 64 4)) = _
      rw [hbx, h13]
      simp only [BinOp.apply, low_W64, ext_W64, sc4]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, pointN]
      show (sw m 16).toNat * 2 ^ 4 % 2 ^ 64 = 16 * (sw m 16).toNat % 2 ^ 64
      omega

end

end

end X86.Pilot.ToBytes
