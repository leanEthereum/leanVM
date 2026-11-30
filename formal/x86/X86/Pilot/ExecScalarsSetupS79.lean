module

public import X86.Pilot.ExecScalarsSetupS58
public import X86.Pilot.ExecScalarsLinkBGoi
public import X86.Pilot.ExecScalarsLinkBGoiM
public import X86.Pilot.ExecScalarsLinkBGrowPre
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the inline `GPow::new` and `get_or_insert` (`S79Ok`)

`w58` from `malloc`'s return: the powers' buffer's word 1, the header at frame offset 64 (`hdrW`), then
`get_or_insert(Fr + 120, 1, 0)` on the empty coarse map; after it (`GPowX.MapOk.post`, `mapOf_step`) the map is
the model's step on the empty one, its table fresh, and the header `GNewHdr`.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Code.F.Execute_execute_scalars
open X86.Pilot.RustAllocKit

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
/-- The empty map decodes to `mapE`. -/
theorem mapOf_empty {d : DataMem} {h : BitVec 64} (hn : GPowX.mN d h = 0) (hl : GPowX.mL d h = 0) :
    mapOf d h = mapE := by
  unfold mapOf mapE
  rw [hn, hl]
  simp

/-- An empty map's header (cap 0, pointer 8, size 0, length 0) is `MapOk`. -/
theorem mapOk_empty {d : DataMem} {h : BitVec 64} (hM : Mapped d h 32) (hN : NoWrap h 32) (hG : Apart h 32 base size)
    (h0 : word d h = 0#64) (h16 : word d (h + BitVec.ofNat 64 16) = 0#64)
    (h24 : word d (h + BitVec.ofNat 64 24) = 0#64) : GPowX.MapOk d h := by
  have hn : GPowX.mN d h = 0 := by unfold GPowX.mN; rw [h16]; rfl
  have hl : GPowX.mL d h = 0 := by unfold GPowX.mL; rw [h24]; rfl
  refine ⟨hM, hN, hG, h0.trans h16.symm, fun h => absurd hn h, by rw [hn]; decide, by rw [hl]; decide, ?_,
    fun h => absurd hn h⟩
  rw [hn, hl]
  exact Nat.le_refl _

omit [AllocModel] in
theorem andz0 {x : BitVec 64} (h : x ≠ 0) : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) 0#64 = false := by
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.and_self]
  simpa using h

omit [AllocModel] in
/-- A fresh range is apart from a mapped one. -/
theorem apF {d : DataMem} {p b : BitVec 64} {n k : Nat} (hnw : NoWrap p n) (hn : 0 < n) (hk : 0 < k)
    (hfr : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none) (hb : Mapped d b k) : Apart p n b k :=
  ExecGrow.apart_fresh hnw hn hk hfr hb

omit [AllocModel] in
/-- A byte of a fresh range is not data memory. -/
theorem inF {d : DataMem} {p q : BitVec 64} {n : Nat} (hfr : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (h : InRange p n q) : d.get? q = none := by
  obtain ⟨hi, hq⟩ := inRange_eq h
  rw [← hq]
  exact hfr _ hi

omit [AllocModel] in
theorem nk {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  cases hq : d.get? q with
  | none => rfl
  | some b =>
    have := hk q (by rw [hq]; rfl)
    rw [h] at this
    exact absurd this (by decide)

omit [AllocModel] in
theorem mapped_in {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (h : InRange a n q) :
    (d.get? q).isSome := by
  obtain ⟨hi, hq⟩ := inRange_eq h
  rw [← hq]
  exact hm _ hi

omit [AllocModel] in
theorem add2 (a : BitVec 64) (o i : Nat) : a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]


section
variable {m : MachineData} (hs : Stk (1736 + cStk) m)
include hs

/-- `F8 + o` as a number. -/
theorem f8o {o : Nat} (h : o < 1752) : (F8 m + BitVec.ofNat 64 o).toNat = (F8 m).toNat + o := by
  have hF := (f8_ok hs).2
  unfold NoWrap at hF
  exact X86.Sym.toNat_add_ofNat _ _ (by omega)

/-- A window byte is data memory at the entry. -/
theorem win_some {q : BitVec 64} (h : InRange (Wn m) nWn q) : (m.dmem.get? q).isSome := by
  obtain ⟨hi, hq⟩ := inRange_eq h
  rw [← hq]
  exact hs.wMap _ (by unfold nWn at hi; omega)

/-- `Fr + o` from `F8`. -/
theorem fr_f8 (o : Nat) : at' (Fr m) o = F8 m + BitVec.ofNat 64 (8 + o) := (f8_at hs o).symm

/-- A `get_or_insert`'s stack byte (called from `F8`) is below `F8`. -/
theorem wr_below {d1 : MachineData} (hr : rspOf d1 = F8 m) {q : BitVec 64} (h : InRange (WR 160 d1) (stack + 192) q) :
    InRange (Wn m) nWn q ∧ q.toNat < (F8 m).toNat := by
  have e1 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have ew : (WR 160 d1).toNat = (F8 m).toNat - (stack + 192) := by
    unfold WR; rw [hr, toNat_below (by omega)]
  rw [X86.Sym.inRange_iff (by omega)] at h
  exact ⟨win_of hs (by omega) (by omega), by omega⟩

end

variable [XHost]

/-- **The inline `GPow::new` and `get_or_insert`** (`S79Ok`). -/
theorem s79Ok {k : Nat} (hp : Placed code k)
    (hgoi : Spec (Labels.label ExecScalarsLink.goiL) GetOrInsert.Pre GetOrInsert.PostNz) : S79Ok k := by
  intro m st hbp c
  have he := hbp.ep
  have hs := he.stk
  have sc := c.sc
  obtain ⟨hmF, hnF⟩ := f8_ok hs
  have e1 := f8_nat hs
  have e3 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hnF' := hnF
  unfold NoWrap at hnF'
  obtain ⟨hWn, hWg⟩ := win_facts hs
  unfold NoWrap nWn at hWn
  unfold Apart nWn at hWg
  have hkm : Kept m.dmem st.data.dmem := sc.cf.kept
  have pfr : ∀ i < 8, m.dmem.get? (reg st.data .rax + BitVec.ofNat 64 i) = none :=
    sc.own.fresh _ (List.mem_singleton_self _)
  have pM : Mapped st.data.dmem (reg st.data .rax) 8 :=
    (sc.own.own _ (List.mem_singleton_self _) (Nat.succ_ne_zero 7)).1
  have pN : NoWrap (reg st.data .rax) 8 := (sc.own.own _ (List.mem_singleton_self _) (Nat.succ_ne_zero 7)).2
  have pG : Apart (reg st.data .rax) 8 base size := sc.own.gh _ (List.mem_singleton_self _) (Nat.succ_ne_zero 7)
  have aFp : Apart (F8 m) 1752 (reg st.data .rax) 8 := Or.symm (apF pN (by decide) (by decide) pfr hmF)
  let E := Env.ofMachine st.data [(F8 m, 1752), (reg st.data .rax, 8)] (fun _ => 0) (Host.addrOf (k + 79)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF.of_kept hkm, hnF⟩, ⟨pM, pN⟩, trivial⟩ (List.pairwise_pair.mpr aFp)
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := sc.rsp.trans (f8_add hs).symm
  have hm : Match E S58 st.data := by
    match_with using [S58] [hrsp8] []
  walk_open hp w58 hwf c.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval] at h1
    rw [show E.regs .rax = reg st.data .rax from rfl, andz0 c.nz] at h1
    exact absurd h1 (by decide)
  have f := w58_f
  simp only [Bool.and_eq_true, beq_iff_eq] at f
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩ := f
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm1 : Kept m.dmem st1.data.dmem := hkm.trans hk1
  have hr1 : rspOf st1.data = F8 m := (reg_of hm1 g0).trans (ptr0 rfl)
  have hmF1 : Mapped st1.data.dmem (F8 m) 1752 := hmF.of_kept hkm1
  have hv : ∀ p ∈ hdrW, loadSym w58.S1.mem 0 p.1 8 = p.2 := fun p hp => beq_iff_eq.mp (List.all_eq_true.mp g9 p hp)
  have hw0 : ∀ o, o + 8 ≤ 1752 →
      word st1.data.dmem (F8 m + BitVec.ofNat 64 o) = (loadSym w58.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 1752) (by rw [g1]; rfl) rfl ho
  have hp1 : word st1.data.dmem (reg st.data .rax) = 1#64 := by
    have h := hm1.word hwf (r := 1) (sz := 8) (by rw [g1]; rfl) rfl (o := 0) (by decide)
    rw [BitVec.add_zero, g8] at h
    exact h
  have hsel : GetOrInsert.selfOf st1.data = F8 m + BitVec.ofNat 64 128 := by
    unfold GetOrInsert.selfOf
    rw [reg, reg_of hm1 g3]
    exact eval_ptr rfl 128
  have hz : ∀ o, o + 8 ≤ 1752 → (o, Sym.lit 0) ∈ hdrW →
      word st1.data.dmem (F8 m + BitVec.ofNat 64 o) = 0#64 :=
    fun o hb ho => by
    rw [hw0 o hb, hv _ ho]
    rfl
  have h128 : F8 m + BitVec.ofNat 64 128 + BitVec.ofNat 64 16 = F8 m + BitVec.ofNat 64 144 := add2 _ _ _
  have h152 : F8 m + BitVec.ofNat 64 128 + BitVec.ofNat 64 24 = F8 m + BitVec.ofNat 64 152 := add2 _ _ _
  have hM128 : Mapped st1.data.dmem (F8 m + BitVec.ofNat 64 128) 32 := hmF1.shift (by decide)
  have hN128 : NoWrap (F8 m + BitVec.ofNat 64 128) 32 := by unfold NoWrap; rw [f8o hs (by decide)]; omega
  have hG128 : Apart (F8 m + BitVec.ofNat 64 128) 32 base size := by
    unfold Apart; rw [f8o hs (by decide)]; omega
  have hk : GPowX.MapOk st1.data.dmem (GetOrInsert.selfOf st1.data) := by
    rw [hsel]
    exact mapOk_empty hM128 hN128 hG128 (hz 128 (by decide) (by simp [hdrW]))
      (by rw [h128]; exact hz 144 (by decide) (by simp [hdrW]))
      (by rw [h152]; exact hz 152 (by decide) (by simp [hdrW]))
  have hn0 : GPowX.mN st1.data.dmem (GetOrInsert.selfOf st1.data) = 0 := by
    unfold GPowX.mN; rw [hsel, h128, hz 144 (by decide) (by simp [hdrW])]; rfl
  have hl0 : GPowX.mL st1.data.dmem (GetOrInsert.selfOf st1.data) = 0 := by
    unfold GPowX.mL; rw [hsel, h152, hz 152 (by decide) (by simp [hdrW])]; rfl
  have hstk := callStk hs hkm1 (hm1.df.trans sc.cf.df) hr1
  have hwc := w_call hs hr1
  have ewr : (WR 160 st1.data).toNat = (F8 m).toNat - (stack + 192) := by
    unfold WR; rw [hr1, toNat_below (by omega)]
  obtain ⟨wM, wN, wG⟩ := ExecScalarsLink.win_part hstk (b := WR 160 st1.data) (n := stack + 40 + 160)
    (by rw [hwc, ewr]; omega) (by rw [hwc, ewr]; omega)
  have hpre : GetOrInsert.Pre st1.data := by
    refine GPowX.MapOk.pre hk ?_ (fun h => absurd hn0 h) ⟨by rw [hr1]; omega, wM, wN, wG, hstk.df⟩
      (call_al hs hbp.al hr1)
    rw [hsel]
    unfold Apart
    rw [f8o hs (by decide), ewr]
    omega
  refine call_leaf hpc1 hgoi hpre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hlk, hIs⟩ := GPowX.MapOk.post hpre hq hk (by rw [hl0]; decide)
  obtain ⟨-, npow, -, -⟩ := GetOrInsert.nnOf_ok hpre
  obtain ⟨⟨-, w16, -, -, -, -, -, -, hblk, hsame, hsv⟩, -⟩ := hq
  have hnO : GetOrInsert.nOf st1.data = 0 := hn0
  have hlO : GetOrInsert.lenOf st1.data = 0 := hl0
  have hgr : GetOrInsert.grOf st1.data := by
    show GetOrInsert.grows _ _
    rw [hnO, hlO]
    decide
  have hnn : GetOrInsert.nnOf st1.data = 16 := by
    show GetOrInsert.n1 _ _ = 16
    rw [hnO, hlO]
    rfl
  obtain ⟨hFQ, -, -, hlv⟩ := hblk.1 hgr
  rw [hnn] at hFQ
  have hk2 : Kept st1.data.dmem st2.data.dmem := fun q hq =>
    hsv.2.1 q (fun h => by unfold InRange at h; rw [hnO] at h; omega) hq
  have hkm2 : Kept m.dmem st2.data.dmem := hkm1.trans hk2
  have bn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at bn
  have hWo : ∀ q, (st1.data.dmem.get? q).isSome → ¬InRange base size q →
      ¬InRange (F8 m + BitVec.ofNat 64 128) 32 q → ¬InRange (WR 160 st1.data) (stack + 192) q →
      st2.data.dmem.get? q = st1.data.dmem.get? q := fun q h1 h2 h3 h4 => hsame q fun hx => by
    rcases hx with hx | hx | hx | hx | hx
    · rw [hsel] at hx
      exact h3 hx
    · unfold InRange at hx
      rw [hnO] at hx
      omega
    · rw [hnn] at hx
      rw [inF hFQ.2.1 hx] at h1
      exact absurd h1 (by decide)
    · exact h2 hx
    · exact h4 hx
  have hFw : ∀ o, 8 ≤ o → o + 8 ≤ 1752 → (o + 8 ≤ 128 ∨ 160 ≤ o) →
      word st2.data.dmem (F8 m + BitVec.ofNat 64 o) = word st1.data.dmem (F8 m + BitVec.ofNat 64 o) :=
    fun o h1 h2 h3 => word_congr fun i hi => by
      rw [add2]
      have e := f8o hs (o := o + i) (by omega)
      refine hWo _ (hmF1 _ (by omega)) (fun hb => ?_) (fun hb => ?_) (fun hb => ?_)
      · rw [X86.Sym.inRange_iff bn, e] at hb
        omega
      · rw [X86.Sym.inRange_iff (by rw [f8o hs (by decide)]; omega), e, f8o hs (by decide)] at hb
        omega
      · have := (wr_below hs hr1 hb).2
        omega
  have hPw : word st2.data.dmem (reg st.data .rax) = word st1.data.dmem (reg st.data .rax) :=
    word_congr fun i hi => by
      have hn : m.dmem.get? (reg st.data .rax + BitVec.ofNat 64 i) = none := pfr i hi
      refine hWo _ (pM.of_kept hk1 i hi) (not_inRange_of_apart pG pN bn hi) (fun hb => ?_) (fun hb => ?_)
      · have := mapped_in (hmF.shift (o := 128) (n' := 32) (by decide)) hb
        rw [hn] at this
        exact absurd this (by decide)
      · have := win_some hs (wr_below hs hr1 hb).1
        rw [hn] at this
        exact absurd this (by decide)
  -- the header's words
  have hg : ∀ o, at' (gF m) o = F8 m + BitVec.ofNat 64 (72 + o) := fun o => by
    unfold gF
    rw [at_add, fr_f8 hs, ← Nat.add_assoc]
  have hg0 : gF m = F8 m + BitVec.ofNat 64 72 := by
    have h := hg 0
    rwa [at0] at h
  have hW2 : ∀ o v, (o, v) ∈ hdrW → o + 8 ≤ 128 ∨ 160 ≤ o → 8 ≤ o → o + 8 ≤ 1752 →
      word st2.data.dmem (F8 m + BitVec.ofNat 64 o) = v.eval E := fun o v hov h1 h2 h3 => by
    rw [hFw o h2 h3 h1, hw0 o h3, hv _ hov]
  have hpE : (Sym.reg .rax).eval E = reg st.data .rax := rfl
  have hp8 : word st2.data.dmem (at' (gF m) 8) = reg st.data .rax := by
    rw [hg, hW2 80 (.reg .rax) (by simp [hdrW]) (.inl (by decide)) (by decide) (by decide)]
    rfl
  have hQ : GPowX.mP st2.data.dmem (at' (gF m) 56) = GetOrInsert.qOut st1.data st2.data := by
    rw [hg, ← hsel]
    rfl
  have hN : GPowX.mN st2.data.dmem (at' (gF m) 56) = 16 := by
    rw [hg, ← hsel]
    unfold GPowX.mN
    rw [w16, hnn]
    rfl
  have hpQ : Apart (reg st.data .rax) 8 (GetOrInsert.qOut st1.data st2.data) (24 * 16) :=
    Or.symm (apF hFQ.1 (by decide) (by decide) hFQ.2.1 (pM.of_kept hk1))
  have hgM : Mapped m.dmem (gF m) 96 := by rw [hg0]; exact hmF.shift (by decide)
  have hfw : SameOutside st.data.dmem st1.data.dmem fun q => InRange (F8 m) 8 q ∨
      InRange (F8 m + BitVec.ofNat 64 72) 96 q ∨ InRange (reg st.data .rax) 8 q :=
    (hm1.sameOutside_within hwf g2).mono fun q ⟨pp, hpp, b', sz', hbq, h1, h2⟩ => by
      simp only [E, Env.ofMachine_regions] at hbq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpp
      rcases hpp with rfl | rfl | rfl <;>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hbq <;>
        obtain ⟨rfl, rfl⟩ := hbq <;> dsimp only at h1 h2
      · refine .inl ?_
        rw [X86.Sym.inRange_iff (by omega)]
        omega
      · refine .inr (.inl ?_)
        rw [X86.Sym.inRange_iff (by rw [f8o hs (by decide)]; omega), f8o hs (by decide)]
        omega
      · refine .inr (.inr ?_)
        unfold NoWrap at pN
        rw [X86.Sym.inRange_iff pN]
        omega
  have hlive1 : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    MallocKit.live_eq hfw fun i hi hx => by
      have hq : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := X86.Sym.toNat_add_ofNat _ _ (by omega)
      rcases hx with hx | hx | hx
      · rw [X86.Sym.inRange_iff (by omega), hq] at hx
        omega
      · rw [X86.Sym.inRange_iff (by rw [f8o hs (by decide)]; omega), hq, f8o hs (by decide)] at hx
        omega
      · exact not_inRange_of_apart (Or.symm pG) bn pN hi hx
  have hpne : reg st.data .rax ≠ GetOrInsert.qOut st1.data st2.data := fun h => by
    have h1 := hFQ.2.1 0 (by decide)
    rw [BitVec.add_zero, ← h] at h1
    have h2 := pM.of_kept hk1 0 (by decide)
    rw [BitVec.add_zero, h1] at h2
    exact absurd h2 (by decide)
  have hlv2 : live st2.data.dmem (reg st.data .rax) = some 8 := by
    rw [hlv _ hpne (.inl hnO), hlive1]
    exact c.lv
  have hkey : GetOrInsert.keyOf st1.data = 1#64 := by
    unfold GetOrInsert.keyOf
    rw [reg, reg_of hm1 g4]
    rfl
  have hval : GetOrInsert.valOf st1.data = 0#64 := by
    unfold GetOrInsert.valOf
    rw [reg, reg_of hm1 g5]
    rfl
  have hcrs := ExecScalarsLink.mapOf_step hk (by exact npow) (by show 0 < GetOrInsert.nnOf st1.data; rw [hnn]; decide)
    (by show GetOrInsert.nnOf st1.data < 2 ^ 64; rw [hnn]; decide) hIs
  have h56 : at' (gF m) 56 = GetOrInsert.selfOf st1.data := by
    rw [hg, hsel]
  have hwg : ∀ o v, (o, v) ∈ hdrW → o + 8 ≤ 128 ∨ 160 ≤ o → 8 ≤ o → o + 8 ≤ 1752 →
      word st2.data.dmem (at' (gF m) (o - 72)) = v.eval E := fun o v hov h1 h2 h3 => by
    have h72 : 72 ≤ o := by
      simp only [hdrW, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hov
      omega
    rw [hg, show 72 + (o - 72) = o by omega]
    exact hW2 o v hov h1 h2 h3
  have hdr : GNewHdr st2.data.dmem (gF m) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hg0]
      exact (hmF.of_kept hkm2).shift (by decide)
    · rw [hg0]
      unfold NoWrap
      rw [f8o hs (by decide)]
      omega
    · rw [hg0]
      unfold Apart
      rw [f8o hs (by decide)]
      omega
    · have h := hwg 72 (.lit 1) (by simp [hdrW]) (.inl (by decide)) (by decide) (by decide)
      rw [at0] at h
      exact h
    · exact hwg 88 (.lit 1) (by simp [hdrW]) (.inl (by decide)) (by decide) (by decide)
    · rw [hp8, hPw, hp1]
    · exact hwg 96 (.lit 0) (by simp [hdrW]) (.inl (by decide)) (by decide) (by decide)
    · exact (hwg 104 (.reg .rbp) (by simp [hdrW]) (.inl (by decide)) (by decide) (by decide)).trans c.rbp
    · exact hwg 112 (.lit 0) (by simp [hdrW]) (.inl (by decide)) (by decide) (by decide)
    · exact hwg 120 (.lit 0) (by simp [hdrW]) (.inl (by decide)) (by decide) (by decide)
    · rw [h56, hcrs, mapOf_empty hn0 hl0, hkey, hval]
    · rw [h56]
      exact hlk
    · exact hwg 160 (.lit 0) (by simp [hdrW]) (.inr (by decide)) (by decide) (by decide)
    · rw [hp8]; exact c.nz
    · rw [hp8]; exact hlv2
    · rw [hp8]; exact pM.of_kept (hk1.trans hk2)
    · rw [hp8]; exact pN
    · rw [hp8]; exact pG
    · rw [hp8]; exact apF pN (by decide) (by decide) pfr hgM
    · rw [hQ, hN]; exact apF hFQ.1 (by decide) (by decide) hFQ.2.1 (hgM.of_kept hkm1)
    · rw [hp8, hQ, hN]; exact hpQ
  have hcs : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := hsv.1
  have kp : ∀ q ∈ [Reg64.r15, .rbx, .r14, .r12], reg st2.data q = reg st.data q := fun q hq => by
    rw [hcs q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> rfl)]
    exact hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp g7 q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; rcases hq with rfl | rfl | rfl | rfl <;> simp)))
  have hX : ∀ q, ((InRange (F8 m) 8 q ∨ InRange (F8 m + BitVec.ofNat 64 72) 96 q ∨
      InRange (reg st.data .rax) 8 q) ∨
      GetOrInsert.Wr st1.data (GetOrInsert.qOut st1.data st2.data) q) →
      InRange (Wn m) nWn q ∨ InRange base size q ∨ m.dmem.get? q = none := by
    intro q hx
    rcases hx with (hx | hx | hx) | (hx | hx | hx | hx | hx)
    · refine .inl (f8_win hs ?_)
      rw [X86.Sym.inRange_iff (by omega_only [hnF'])] at hx
      rw [X86.Sym.inRange_iff hnF']
      omega_only [hx]
    · refine .inl (f8_win hs ?_)
      rw [X86.Sym.inRange_iff (by rw [f8o hs (by decide)]; omega_only [hnF']), f8o hs (by decide)] at hx
      rw [X86.Sym.inRange_iff hnF']
      omega_only [hx]
    · exact .inr (.inr (inF pfr hx))
    · rw [hsel] at hx
      refine .inl (f8_win hs ?_)
      rw [X86.Sym.inRange_iff (by rw [f8o hs (by decide)]; omega_only [hnF']), f8o hs (by decide)] at hx
      rw [X86.Sym.inRange_iff hnF']
      omega_only [hx]
    · unfold InRange at hx
      rw [hnO] at hx
      omega
    · rw [hnn] at hx
      exact .inr (.inr (nk hkm1 (inF hFQ.2.1 hx)))
    · exact .inr (.inl hx)
    · exact .inl (wr_below hs hr1 hx).1
  have hw : ∀ o, (24 ≤ o ∧ o < 48 ∨ 1688 ≤ o ∧ o < 1744) → ¬((InRange (F8 m) 8 (at' (Fr m) o) ∨
      InRange (F8 m + BitVec.ofNat 64 72) 96 (at' (Fr m) o) ∨ InRange (reg st.data .rax) 8 (at' (Fr m) o)) ∨
      GetOrInsert.Wr st1.data (GetOrInsert.qOut st1.data st2.data) (at' (Fr m) o)) := by
    intro o ho hx
    rw [fr_f8 hs] at hx
    have e := f8o hs (o := 8 + o) (by omega)
    have hmo : (m.dmem.get? (F8 m + BitVec.ofNat 64 (8 + o))).isSome := hmF _ (by omega)
    rcases hx with (hx | hx | hx) | (hx | hx | hx | hx | hx)
    · rw [X86.Sym.inRange_iff (by omega), e] at hx
      omega
    · rw [X86.Sym.inRange_iff (by rw [f8o hs (by decide)]; omega), e, f8o hs (by decide)] at hx
      omega
    · rw [inF pfr hx] at hmo
      exact absurd hmo (by decide)
    · rw [hsel, X86.Sym.inRange_iff (by rw [f8o hs (by decide)]; omega), e, f8o hs (by decide)] at hx
      omega
    · unfold InRange at hx
      rw [hnO] at hx
      omega
    · rw [hnn] at hx
      have h1 := hmF1 (8 + o) (by omega)
      rw [inF hFQ.2.1 hx] at h1
      exact absurd h1 (by decide)
    · have := (fb_ok hs (o := o) (i := 0) (by omega)).2
      rw [BitVec.add_zero, fr_f8 hs] at this
      exact this hx
    · have := (wr_below hs hr1 hx).2
      omega
  have hown : Own m st2.data.dmem (newBlk st2.data.dmem (gF m)) := by
    unfold newBlk
    rw [hp8, hQ, hN]
    refine ⟨List.pairwise_pair.mpr fun _ _ => hpQ, fun b hb => ?_, fun b hb _ => ?_, fun b hb _ => ?_⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb <;> rcases hb with rfl | rfl
    · exact pfr
    · exact fun i hi => nk hkm1 (hFQ.2.1 i hi)
    · exact ⟨pM.of_kept (hk1.trans hk2), pN⟩
    · exact ⟨hFQ.2.2.1, hFQ.1⟩
    · exact pG
    · exact hFQ.2.2.2
  refine ⟨hpc2, SC.chg sc (fun q hq => (hsame q fun h => hq (.inr h)).trans (hfw q fun h => hq (.inl h))) hX hw
    hkm2 (hsv.2.2.trans hm1.df) (hsp2.trans (by rw [hr1]; exact f8_add hs)) hown,
    ⟨(kp .r15 (by simp)).trans c.rs.r15, (kp .rbx (by simp)).trans c.rs.rbx, (kp .r14 (by simp)).trans c.rs.r14⟩,
    hdr, (kp .r12 (by simp)).trans c.r12, ?_⟩
  rw [hcs .r13 rfl, reg, reg_of hm1 g6]
  exact (eval_ptr (env := E) rfl 128).trans (fr_f8 hs 120).symm

end

end X86.Pilot.ExecScalarsSetup
