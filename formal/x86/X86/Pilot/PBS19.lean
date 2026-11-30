module

public import X86.Pilot.PBKit
public import X86.Pilot.AllocZeroed
public import X86.Pilot.RustAllocKit

/-!
# `coverage::Region::plan`: from `sorted_firsts(raw)` to `all`'s allocation

`s19`: `raw_order`'s length `n0` read (walk `w19`), the layout check (`chk_ok`, never failing for `n0 < 2 ^ 50`), then
`n0 = 0` to `A67` with the dangling pointer, else `__rust_alloc(64 n0, 1)` to `A37`.
-/

namespace X86.Pilot.PB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.PBModel X86.Pilot.MallocKit X86.Cfg
open X86.Pilot.PBWalks X86.Code.F.Plan

@[expose] public section

/-- The layout check of `64 n` bytes passes for `64 n < 2 ^ 63`. -/
theorem chk_ok [Labels] {E : Env} (L C : Sym) (hx : 64 * (L.eval E).toNat < 2 ^ 63) :
    (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 C (.ite (.msb .W64 (.bin .and .W64 (.bin .shl .W64 L (.lit 6))
      (.bin .shl .W64 L (.lit 6)))) (.lit 1) (.lit 0))) (.bin .merge .W8 (.bin .shr .W64 L (.lit 58))
      (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 L (.lit 58)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0)).eval E =
      true := by
  have hs : (BinOp.apply .shl .W64 (L.eval E) (BitVec.ofNat 64 6)).toNat = 64 * (L.eval E).toNat := by
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hu : (low .W64 (BinOp.apply .and .W64 (BinOp.apply .shl .W64 (L.eval E) (BitVec.ofNat 64 6))
      (BinOp.apply .shl .W64 (L.eval E) (BitVec.ofNat 64 6)))).msb = false := by
    rw [low_W64, andZ, BitVec.msb_eq_decide, hs]
    simp only [decide_eq_false_iff_not, Nat.not_le]
    omega
  have hv : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (L.eval E) (BitVec.ofNat 64 58))
      (BitVec.ofNat 64 0) = true := by
    simp only [CmpOp.apply, low_W64, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 58) = 58 from rfl]
    rw [show (L.eval E).ushiftRight 58 = L.eval E >>> 58 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  simp only [SBool.eval, Sym.eval]
  refine (AllocZeroed.orflags _ _ _ _).trans ?_
  rw [hu, hv]
  rfl

/-- `x & x = 0` as the value's zero test. -/
theorem zt [Labels] {E : Env} (L : Sym) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 L L) (.lit 0)).eval E = b) : b = true ↔ (L.eval E).toNat = 0 := by
  simp only [SBool.eval, Sym.eval, eqN, andZ] at h
  rw [← h]
  simp

/-- `64 n`'s zero test, for `64 n < 2 ^ 63`: `n = 0`. -/
theorem zt6 [Labels] {E : Env} (L : Sym) (hx : 64 * (L.eval E).toNat < 2 ^ 63) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 L (.lit 6)) (.bin .shl .W64 L (.lit 6))) (.lit 0)).eval E =
      b) : b = true ↔ (L.eval E).toNat = 0 := by
  refine (zt _ h).trans ?_
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

variable [AllocModel]

omit [AllocModel] in
theorem words_length (d : DataMem) (p : BitVec 64) (n : Nat) : (words d p n).length = n := by simp [words]

/-- `raw_order`'s length word. -/
theorem len0 {m d : MachineData} (h : WVec m d (B m + BitVec.ofNat 64 240) (F0 m)) :
    word d.dmem (B m + BitVec.ofNat 64 256) = BitVec.ofNat 64 (F0 m).length := by
  have e := congrArg List.length h.2
  rw [words_length] at e
  rw [← e]
  unfold lenAt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem n0_lt (m : MachineData) (hpre : Pre m) : (F0 m).length < 2 ^ 50 := by
  have h1 := firsts_length (rawL m)
  rw [rawL, claims_length] at h1
  have := hpre.tot
  have := nR_le m
  unfold F0 rawL
  omega

/-- A fresh block's byte was not data memory. -/
theorem fresh_none {d d' : DataMem} {p a : BitVec 64} {n : Nat} (hF : Fresh d d' p n) (h : InRange p n a) :
    d.get? a = none := by
  obtain ⟨i, hi, rfl⟩ := PushSiteKit.of_inRange h
  exact hF.2.1 i hi

/-- `__rust_alloc`'s stack from a call at the frame's base. -/
theorem rstk {m : MachineData} (hpre : Pre m) : RustAllocKit.RStk 304 m := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have hW' : (MallocKit.W 600 m).toNat = (rspOf m).toNat - (stack + 600) := hW
  have hm := hpre.stk.wMap
  have hn := hpre.stk.wNw
  have hg := hpre.stk.wG
  unfold NoWrap at hn
  unfold Apart at hg
  rw [hW'] at hn hg
  have e : (RustAllocKit.WR 304 m).toNat = (rspOf m).toNat - (stack + 336) := by
    unfold RustAllocKit.WR; rw [toNat_below (by omega_only [h0])]
  refine ⟨by omega_only [h0], mapped_sub hm hpre.stk.wNw (by rw [e, hW']; omega_only [h0])
    (by rw [e, hW']; omega_only [h0, h1]), by unfold NoWrap; rw [e]; omega_only [h0, h1], by
      unfold Apart; rw [e]; omega_only [hg, h0, h1], hpre.stk.df⟩

omit [AllocModel] in
theorem B8 (m : MachineData) : B m + BitVec.ofNat 64 8 = MallocKit.R 304 m := by
  unfold B MallocKit.R
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf m).isLt
  omega

omit [AllocModel] in
theorem sub336 {r s : Nat} (h0 : s + 600 ≤ r) : r - (s + 336) + (s + 32) = r - 304 := by omega

omit [AllocModel] in
theorem sub600 {r s : Nat} (h0 : s + 600 ≤ r) : r - (s + 600) + (s + 296) = r - 304 := by omega

omit [AllocModel] in
theorem arith1 {x r s : Nat} (hb : x < r - (s + 336) + (s + 32)) (h0 : s + 600 ≤ r) :
    x < r - (s + 600) + (s + 296) := by
  rw [sub600 h0]; rw [sub336 h0] at hb; exact hb

/-- `__rust_alloc`'s window lies in the callees' window. -/
theorem raW {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m + BitVec.ofNat 64 8) {q : BitVec 64}
    (h : InRange (RustAlloc.W d) (stack + 32) q) : InRange (W m) (stack + 296) q := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  have hW' : (MallocKit.W 600 m).toNat = (rspOf m).toNat - (stack + 600) := hW
  rw [(rstk hpre).atCall (hsp.trans (B8 m))] at h
  have e : (RustAllocKit.WR 304 m).toNat = (rspOf m).toNat - (stack + 336) := by
    unfold RustAllocKit.WR; rw [toNat_below (by omega_only [h0])]
  show InRange (MallocKit.W 600 m) (stack + 296) q
  rw [inRange_iff (by rw [e]; omega_only [h0, h1]), e] at h
  obtain ⟨ha, hb⟩ := h
  refine (inRange_iff (by rw [hW']; omega_only [h0, h1])).mpr ⟨?_, ?_⟩
  · rw [hW']
    exact Nat.le_trans (Nat.sub_le_sub_left (Nat.add_le_add_left (by decide) stack) _) ha
  · rw [hW']
    exact arith1 hb h0

variable [XHost]

/-- `A19`'s frame facts. -/
theorem A19.fix {k : Nat} {m : MachineData} {st : MachineState} (h : A19 k m st) : Fix m st.data :=
  ⟨h.cf, h.out, h.mem, h.ro, h.row⟩

/-- **From `sorted_firsts(raw)`**: `n0 = 0` to `A67`, else `__rust_alloc` to `A37`. -/
theorem s19 {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label "_RNvCseLJZi906U4A_7___rustc12___rust_alloc") RustAlloc.Pre (NonNull RustAlloc.Post))
    {m : MachineData} (hpre : Pre m) {st : MachineState} (h : A19 k m st) :
    Eventually stepX (fun s => A37 k m s ∨ A67 k m s) st := by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := hpre.al
  have hk := h.cf.kept
  have hfx := h.fix
  let E := Env.ofMachine st.data [(B m, 320)] (fun _ => 0) (Host.addrOf (k + 37)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hr15 : st.data.regs.get64 .r15 = B m + BitVec.ofNat 64 240 := h.r15
  have hrsp : rspOf st.data = B m + BitVec.ofNat 64 16 := h.rsp
  have hm : Match E S19 st.data := by
    match_with using [S19] [hr15, hrsp] [hB, h0, h1, hal]
  have hL : (Sym.load 0 256 8).eval E = BitVec.ofNat 64 (F0 m).length := by
    show E.load 0 256 8 = _
    rw [load_eq (r := 0) rfl (hBm.of_kept hk) (by decide)]
    exact len0 hfx.ro
  have hn50 := n0_lt m hpre
  have hx : 64 * ((Sym.load 0 256 8).eval E).toNat < 2 ^ 63 := by
    rw [hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  ok_split w19_ok with a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 c0 c1 c2 c3 c4
    c5 c6 c7 c8 c9 d0 d1 d2 d3 d4 d5 d6
  have h12 : st.data.regs.get64 .r12 = m.regs.get64 .rsi := h.r12
  have h14 : st.data.regs.get64 .r14 = m.regs.get64 .r9 := h.r14
  walk_open hp w19 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `n0 = 0`
    have hn0 : (F0 m).length = 0 := by
      have := (zt _ hc1.1).mp rfl
      rw [hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 112) (136 - 112)) :=
      hm1.sameOutside_range hwf a10 (r := 0) (sz := 320) (lo := 112) (hi := 136) rfl (hBn.mono (by decide))
        (by decide)
    have hfx1 := hfx.walk hpre (by decide) (by decide) (by decide) hf1 hm1.df (hm1.kept hwf)
    have hw : ∀ o, o + 8 ≤ 320 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym w19.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 320) (by rw [a11]; rfl) rfl ho
    refine .done _ (.inr ⟨⟨hpc1, by reg_fast [] [], hfx1.cf, hfx1.out, hfx1.mem, hfx1.ro⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · unfold fw
      rw [hf1.word fun j hj => by
        rw [show B m + BitVec.ofNat 64 24 + BitVec.ofNat 64 j = B m + BitVec.ofNat 64 24 + BitVec.ofNat 64 j from rfl]
        exact nin_frame hpre (by decide) (by decide) (.inr (by omega_only [hj])) (by omega_only [hj])]
      exact h.chp
    · show st1.data.regs.get64 .r12 = m.regs.get64 .rsi
      reg_fast [h12] []
    · show st1.data.regs.get64 .r14 = m.regs.get64 .r9
      reg_fast [h14] []
    · rw [hn0]
      show st1.data.regs.get64 .r15 = _
      reg_fast [] []
    · rw [hn0]
      unfold fw
      rw [hw 112 (by decide), a9]
      rfl
    · have hF : F0 m = [] := List.eq_nil_of_length_eq_zero hn0
      rw [hn0, show pre0 m = [] by rw [pre0, hF]; rfl]
      exact ⟨Nat.le_refl _, by decide, fun h => absurd rfl h, fun i hi => absurd hi (by omega), rfl⟩
  · -- `n0 ≠ 0` and `64 n0 = 0`: none
    exfalso
    have h0' := (zt6 _ hx hc1.2.1).mp rfl
    exact absurd ((zt _ hc1.1).mpr h0') (by decide)
  · -- `__rust_alloc(64 n0, 1)`
    have hn0 : (F0 m).length ≠ 0 := fun h0' => by
      have := (zt6 _ hx hc1.1).mpr (by rw [hL, BitVec.toNat_ofNat, h0'])
      exact absurd this (by decide)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) (16 - 8)) :=
      hm1.sameOutside_range hwf c8 (r := 0) (sz := 320) (lo := 8) (hi := 16) rfl (hBn.mono (by decide)) (by decide)
    have hfx1 := hfx.walk hpre (by decide) (by decide) (by decide) hf1 hm1.df (hm1.kept hwf)
    have hk1 : Kept m.dmem st1.data.dmem := hfx1.cf.kept
    have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := by reg_fast [] []
    have hsi0 : st1.data.regs.get64 .rsi = BitVec.ofNat 64 1 := by reg_fast [] []
    have hdi0 : st1.data.regs.get64 .rdi = BitVec.ofNat 64 (64 * (F0 m).length) := by
      rw [hm1.regs .rdi _ c4]
      apply BitVec.eq_of_toNat_eq
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl,
        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [show E.load 0 256 8 = (Sym.load 0 256 8).eval E from rfl, hL, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega_only [hn50])]
      omega_only [hn50]
    have hP : RustAlloc.Pre st1.data :=
      RustAllocKit.rustAllocPre (rstk hpre) (hsp1.trans (B8 m)) hk1 (hm1.df.trans h.cf.df)
        (by unfold RustAlloc.alignOf; rw [show reg st1.data .rsi = _ from hsi0]; rfl)
    refine call_leaf hpc1 hra hP fun st2 hpc2 hsp2 hq => ?_
    obtain ⟨⟨-, hpost, hsv⟩, hnz⟩ := hq
    obtain ⟨hF, -, hA, hfr⟩ := hpost hnz
    have hX : ∀ q, (InRange (reg st2.data .rax) (RustAlloc.sizeOf st1.data) q ∨ InRange base size q ∨
        InRange (RustAlloc.W st1.data) (stack + 32) q) →
        InRange base size q ∨ InRange (W m) (stack + 296) q ∨ st1.data.dmem.get? q = none := fun q hq => by
      rcases hq with hq | hq | hq
      · exact .inr (.inr (fresh_none hF hq))
      · exact .inl hq
      · exact .inr (.inl (raW hpre hsp1 hq))
    have hcf2 : CallFrame m (B m) (ws m) st2.data := hfx1.cf.call hsv hfr fun p hp j hj => by
      obtain ⟨hl1, hl2⟩ : 264 ≤ p.1 ∧ p.1 ≤ 312 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frame_miss0 hpre hk1 (by omega_only [hl1]) (by omega_only [hl2, hj]) hX
    have hmiss : ∀ o, 16 ≤ o → o + 8 ≤ 320 → word st2.data.dmem (B m + BitVec.ofNat 64 o) =
        word st1.data.dmem (B m + BitVec.ofNat 64 o) := fun o h1o h2o => hfr.word fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frame_miss0 hpre hk1 (by omega_only [h1o]) (by omega_only [h2o, hj]) hX
    have hsz : RustAlloc.sizeOf st1.data = 64 * (F0 m).length := by
      unfold RustAlloc.sizeOf; rw [show reg st1.data .rdi = _ from hdi0, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega_only [hn50])]
    have hmapped : ∀ q, (st1.data.dmem.get? q).isSome → q ≠ reg st2.data .rax := fun q hq he => by
      have := hF.2.1 0 (by rw [hsz]; omega_only [hn0])
      rw [BitVec.add_zero, ← he] at this
      rw [this] at hq
      exact absurd hq (by decide)
    have hl : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q :=
      fun q hq => hA.2 q (hmapped q hq)
    have hro := hfx1.ro.keep hfr (callX hpre hX) (fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frame_miss0 hpre hk1 (by omega_only []) (by omega_only [hj]) hX) hl hsv.2.1
    have hc2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r := hsv.1
    have hbx : st1.data.regs.get64 .rbx = word st.data.dmem (B m + BitVec.ofNat 64 248) := by
      rw [hm1.regs .rbx _ c2]
      show E.load 0 248 8 = _
      exact load_eq (r := 0) rfl (hBm.of_kept hk) (by decide)
    have hptr : PushKit.ptrAt st2.data.dmem (B m + BitVec.ofNat 64 240) =
        word st.data.dmem (B m + BitVec.ofNat 64 248) := by
      unfold PushKit.ptrAt
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hmiss 248 (by decide) (by decide)]
      unfold fw at *
      rw [hf1.word fun j hj => nin_frame hpre (by decide) (by decide) (.inl (by omega_only [])) (by omega_only [hj])]
    refine .done _ (.inl ⟨⟨hpc2, rsp_back hsp1 hsp2, hcf2, ?_, hfx1.mem.call hk1 hfr (fun q hq => ?_)
      (fun q hq => hA.2 q (hmapped q hq)), hro⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hn0, ?_, ?_⟩)
    · unfold fw
      rw [hmiss 232 (by decide) (by decide)]
      exact hfx1.out
    · rcases hX q hq with h' | h' | h'
      · exact .inl h'
      · refine .inr (.inl ?_)
        unfold InRange at h' ⊢
        omega
      · exact .inr (.inr h')
    · unfold fw
      rw [hmiss 24 (by decide) (by decide), hf1.word fun j hj => nin_frame hpre (by decide) (by decide)
        (.inl (by omega_only [])) (by omega_only [hj])]
      exact h.chp
    · show st2.data.regs.get64 .rbx = _
      rw [hc2 .rbx rfl, hbx, hptr]
    · show st2.data.regs.get64 .rbp = m.regs.get64 .rdx
      rw [hc2 .rbp rfl, reg_all hm1 c0 (q := .rbp) (by simp)]
      exact h.rbp
    · show st2.data.regs.get64 .r12 = m.regs.get64 .rsi
      rw [hc2 .r12 rfl]; reg_fast [h12] []
    · show st2.data.regs.get64 .r13 = m.regs.get64 .rcx
      rw [hc2 .r13 rfl, reg_all hm1 c0 (q := .r13) (by simp)]
      exact h.r13
    · show st2.data.regs.get64 .r14 = m.regs.get64 .r9
      rw [hc2 .r14 rfl]; reg_fast [h14] []
    · show st2.data.regs.get64 .r15 = _
      rw [hc2 .r15 rfl, hm1.regs .r15 _ c6, hL]
    · rw [hsz] at hF hA
      rw [Nat.mul_comm 64] at hF hA
      exact ⟨Nat.zero_le _, by omega_only [hn50], fun _ => ⟨hnz, hA.1, hF.2.2.1, hF.1, hF.2.2.2⟩,
        fun i hi => born_of hk1 (hF.2.1 i hi), rfl⟩
    · intro hc
      have hcap : capAt st2.data.dmem (B m + BitVec.ofNat 64 240) =
          capAt st1.data.dmem (B m + BitVec.ofNat 64 240) := by
        unfold capAt; rw [hmiss 240 (by decide) (by decide)]
      have hpt : PushKit.ptrAt st2.data.dmem (B m + BitVec.ofNat 64 240) =
          PushKit.ptrAt st1.data.dmem (B m + BitVec.ofNat 64 240) := by
        unfold PushKit.ptrAt
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, hmiss (240 + 8) (by decide) (by decide)]
      rw [hcap] at hc ⊢
      rw [hpt]
      obtain ⟨-, -, o3, -, -, -⟩ := hfx1.ro.1.1.own hc
      rw [hsz, Nat.mul_comm 64] at hF
      exact PushKit.apart_of_out hF.1 (Nat.mul_pos (Nat.pos_of_ne_zero hn0) (by decide))
        (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)) fun i hi => RustAlloc.not_fresh hF (o3 i hi)
  · -- the layout check fails: never
    exfalso
    have := chk_ok (E := E) (.load 0 256 8) (.reg .rcx) hx
    rw [hc1.1] at this
    exact absurd this (by decide)

end

end X86.Pilot.PB
