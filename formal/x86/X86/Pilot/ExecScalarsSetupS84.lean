module

public import X86.Pilot.ExecScalarsSetupS79
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: `GPow::extend` (`S84Ok`)

`w79` from `get_or_insert`'s return: `max(B + 2, main_frame) ≥ 3` is not below the powers' length 1, so
`GPow::extend(Fr + 64, max(B + 2, main_frame))`. `GNewLaw` makes the inline header a `GPow` (`GInv`) whose `grow` is
the model's `gnew`; `GrowSpec` gives the effect (`GEff`), and `SC` holds with the `GPow`'s blocks.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Code.F.Execute_execute_scalars
open X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsMemSpec

@[expose] public section

variable [AllocModel]

/-- **`GInv` through a change** that keeps the header's 96 bytes, the blocks' bytes and the registry. -/
theorem GInv.keep {S : Sem} {GR : GRep S} {d d' : DataMem} {g : BitVec 64} (h : GInv GR d g)
    (h96 : ∀ i < 96, d'.get? (g + BitVec.ofNat 64 i) = d.get? (g + BitVec.ofNat 64 i))
    (hb : ∀ b ∈ GR.blk d g, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i))
    (hl : ∀ q, live d' q = live d q) : GInv GR d' g ∧ GR.dec d' g = GR.dec d g ∧ GR.blk d' g = GR.blk d g := by
  obtain ⟨e1, e2, e3⟩ := GR.congr d d' g h96 hb
  refine ⟨⟨e2.mpr h.ok, e3 ▸ h.apart, fun b hb h0 => h.gh b (e3 ▸ hb) h0, fun b hb h0 => h.hdr b (e3 ▸ hb) h0,
    fun b hb h0 => (hl b.1).trans (h.live b (e3 ▸ hb) h0)⟩, e1, e3⟩

variable [XHost]

/-- **`GPow::extend`** (`S84Ok`). -/
theorem s84Ok {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hgrow : GrowSpec GR) (hlaw : GNewLaw GR) :
    S84Ok GR k := by
  intro m st hbp hB c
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
  have bn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at bn
  have hkm : Kept m.dmem st.data.dmem := sc.cf.kept
  have hg0 : gF m = F8 m + BitVec.ofNat 64 72 := by
    have h := fr_f8 hs 64
    simp only [Nat.reduceAdd] at h
    exact h
  have hsm : nB m + 2 < 2 ^ 30 := hbp.prog.small
  have hmf : mfOf m < maxCells := he.mf
  have hu3 : 3 ≤ upG m := by unfold upG; omega
  have hu30 : upG m < 2 ^ 30 := by unfold upG; unfold maxCells at hmf; omega
  obtain ⟨gi, gcov, glaw⟩ := hlaw _ _ c.hdr
  have bfr : ∀ b ∈ GR.blk st.data.dmem (gF m), ∀ i < b.2, m.dmem.get? (b.1 + BitVec.ofNat 64 i) = none :=
    fun b hb i hi => by
    rcases gcov b hb i hi with h | h
    · exact inF (sc.own.fresh (word st.data.dmem (at' (gF m) 8), 8) (by simp [newBlk])) h
    · exact inF (sc.own.fresh (GPowX.mP st.data.dmem (at' (gF m) 56), 24 * GPowX.mN st.data.dmem (at' (gF m) 56))
        (by simp [newBlk])) h
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 84)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmF.of_kept hkm, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := sc.rsp.trans (f8_add hs).symm
  have hr13 : st.data.regs.get64 .r13 = F8 m + BitVec.ofNat 64 128 := c.r13.trans (fr_f8 hs 120)
  have hm : Match E S79 st.data := by match_with using [S79] [hrsp8, hr13] []
  walk_open hp w79 hwf c.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h1 : (SBool.cmp .ult .W64 (.reg .r12) (.load 0 88 8)).eval E = true := hc1.1
    have hl : E.load 0 88 8 = 1#64 := by
      rw [load_eq (r := 0) rfl (hmF.of_kept hkm) (by decide)]
      have h := c.hdr.len
      have e : at' (gF m) 16 = F8 m + BitVec.ofNat 64 88 := by
        unfold gF
        rw [at_add]
        have h' := fr_f8 hs (64 + 16)
        simp only [Nat.reduceAdd] at h'
        exact h'
      rwa [e] at h
    have hr : E.regs .r12 = BitVec.ofNat 64 (upG m) := c.r12
    have t1 : (BitVec.ofNat 64 (upG m)).toNat = upG m := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hl, hr, BitVec.ult, t1] at h1
    have h2 : upG m < 1 := by simpa using h1
    omega
  have f := w79_f
  simp only [Bool.and_eq_true, beq_iff_eq] at f
  obtain ⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩ := f
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm1 : Kept m.dmem st1.data.dmem := hkm.trans hk1
  have hr1 : rspOf st1.data = F8 m := (reg_of hm1 g0).trans (ptr0 rfl)
  have hf1 : SameOutside st.data.dmem st1.data.dmem fun q => InRange (F8 m) 8 q := by
    refine (frR hm1 hwf g2 (r := 0) rfl (by decide)).mono fun q hq => ?_
    obtain ⟨p, hp, h1, h2⟩ := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    simp only at h1 h2
    rw [X86.Sym.inRange_iff (by omega)]
    omega
  have hmF1 : Mapped st1.data.dmem (F8 m) 1752 := hmF.of_kept hkm1
  -- the `GPow` at the call
  have hga : ∀ i < 96, st1.data.dmem.get? (gF m + BitVec.ofNat 64 i) = st.data.dmem.get? (gF m + BitVec.ofNat 64 i) :=
    fun i hi => hf1 _ fun hx => by
      rw [hg0, add2, X86.Sym.inRange_iff (by omega), f8o hs (by omega)] at hx
      omega
  have hgb : ∀ b ∈ GR.blk st.data.dmem (gF m), ∀ i < b.2,
      st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi => hf1 _ fun hx => by
      have hx : InRange (F8 m) 8 (b.1 + BitVec.ofNat 64 i) := hx
      rw [X86.Sym.inRange_iff (by omega_only [hnF'])] at hx
      have hx' : InRange (F8 m) 1752 (b.1 + BitVec.ofNat 64 i) := by
        rw [X86.Sym.inRange_iff hnF']
        omega_only [hx]
      have h1 := mapped_in hmF hx'
      rw [bfr b hb i hi] at h1
      exact absurd h1 (by decide)
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf1 fun i hi hx => by
    have hx : InRange (F8 m) 8 (base + BitVec.ofNat 64 i) := hx
    have hq : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := X86.Sym.toNat_add_ofNat _ _ (by omega)
    rw [X86.Sym.inRange_iff (by omega), hq] at hx
    omega
  obtain ⟨gi1, gd1, gb1⟩ := GInv.keep gi hga hgb hlv1
  have hstk := callStk hs hkm1 (hm1.df.trans sc.cf.df) hr1
  have hwc := w_call hs hr1
  have hrdi : reg st1.data .rdi = gF m := by
    rw [reg, reg_of hm1 g3]
    exact (eval_ptr (env := E) rfl 72).trans hg0.symm
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 (upG m) := by
    rw [reg, reg_of hm1 g4]
    exact c.r12
  have t1 : (BitVec.ofNat 64 (upG m)).toNat = upG m := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hpre : GrowPre GR st1.data := by
    refine ⟨?_, by rw [hrsi, t1]; exact hu30⟩
    rw [hrdi]
    refine ⟨hstk, gi1, ?_, ?_, ?_, ?_, ?_, call_al hs hbp.al hr1⟩
    · rw [hg0]
      exact hmF1.shift (by decide)
    · rw [hg0]
      unfold NoWrap
      rw [f8o hs (by decide)]
      omega
    · rw [hwc, hg0]
      unfold Apart
      rw [f8o hs (by decide)]
      omega
    · rw [hg0]
      unfold Apart
      rw [f8o hs (by decide)]
      omega
    · intro b hb h0
      rw [gb1] at hb
      rw [hwc]
      exact apF (GR.own _ _ gi.ok b hb).2 (Nat.pos_of_ne_zero h0) (by omega) (bfr b hb)
        (hs.wMap.mono (by omega))
  refine call_leaf hpc1 hgrow hpre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hE, hR⟩ := hq
  rw [hrdi, hrsi, t1, gd1] at hE
  have hinG : ∀ q, InG GR st1.data.dmem (gF m) q → m.dmem.get? q = none := fun q ⟨b, hb, h⟩ => by
    rw [gb1] at hb
    exact inF (bfr b hb) h
  have hkm2 : Kept m.dmem st2.data.dmem := fun q hq =>
    hE.kept q (fun hx => by rw [hinG q hx] at hq; exact absurd hq (by decide)) (hkm1 q hq)
  have hX : ∀ q, (InRange (F8 m) 8 q ∨ (InRange (gF m) 96 q ∨ InG GR st1.data.dmem (gF m) q ∨ Win st1.data q ∨
      st1.data.dmem.get? q = none ∨ InRange base size q)) →
      InRange (Wn m) nWn q ∨ InRange base size q ∨ m.dmem.get? q = none := by
    intro q hx
    rcases hx with hx | hx | hx | hx | hx | hx
    · refine .inl (f8_win hs ?_)
      rw [X86.Sym.inRange_iff (by omega_only [hnF'])] at hx
      rw [X86.Sym.inRange_iff hnF']
      omega_only [hx]
    · refine .inl (f8_win hs ?_)
      rw [hg0, X86.Sym.inRange_iff (by rw [f8o hs (by decide)]; omega_only [hnF']), f8o hs (by decide)] at hx
      rw [X86.Sym.inRange_iff hnF']
      omega_only [hx]
    · exact .inr (.inr (hinG q hx))
    · rw [win_eq hs hr1] at hx
      refine .inl ?_
      unfold WinM at hx
      rw [X86.Sym.inRange_iff (by omega)] at hx
      exact win_of hs (by omega) (by omega)
    · exact .inr (.inr (nk hkm1 hx))
    · exact .inr (.inl hx)
  have hw : ∀ o, (24 ≤ o ∧ o < 48 ∨ 1688 ≤ o ∧ o < 1744) → ¬(InRange (F8 m) 8 (at' (Fr m) o) ∨
      (InRange (gF m) 96 (at' (Fr m) o) ∨ InG GR st1.data.dmem (gF m) (at' (Fr m) o) ∨ Win st1.data (at' (Fr m) o) ∨
      st1.data.dmem.get? (at' (Fr m) o) = none ∨ InRange base size (at' (Fr m) o))) := by
    intro o ho hx
    have hb := fb_ok hs (o := o) (i := 0) (by omega)
    rw [BitVec.add_zero] at hb
    have hm1o : (st1.data.dmem.get? (at' (Fr m) o)).isSome := hkm1 _ hb.1
    rw [fr_f8 hs] at hx hb hm1o
    have e := f8o hs (o := 8 + o) (by omega)
    rcases hx with hx | hx | hx | hx | hx | hx
    · rw [X86.Sym.inRange_iff (by omega), e] at hx
      omega
    · rw [hg0, X86.Sym.inRange_iff (by rw [f8o hs (by decide)]; omega), e, f8o hs (by decide)] at hx
      omega
    · have := hb.1
      rw [hinG _ hx] at this
      exact absurd this (by decide)
    · rw [win_eq hs hr1] at hx
      unfold WinM at hx
      rw [X86.Sym.inRange_iff (by omega), e] at hx
      omega
    · rw [hx] at hm1o
      exact absurd hm1o (by decide)
    · exact hb.2 hx
  have hown : Own m st2.data.dmem (GR.blk st2.data.dmem (gF m)) :=
    ⟨hE.inv.apart, fun b hb i hi => (hE.new b hb i hi).elim (hinG _) (nk hkm1),
      fun b hb _ => GR.own _ _ hE.inv.ok b hb, hE.inv.gh⟩
  have kp : ∀ q ∈ [Reg64.r15, .rbx, .r14], reg st2.data q = reg st.data q := fun q hq => by
    rw [reg, hR.1 q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> rfl)]
    exact hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp g5 q hq))
  refine ⟨hpc2, SC.chg sc (fun q hq => (hE.same q fun h => hq (.inr h)).trans (hf1 q fun h => hq (.inl h))) hX hw
    hkm2 (hR.2.trans hm1.df) (hsp2.trans (by rw [hr1]; exact f8_add hs)) hown,
    ⟨(kp .r15 (by simp)).trans c.rs.r15, (kp .rbx (by simp)).trans c.rs.rbx, (kp .r14 (by simp)).trans c.rs.r14⟩,
    hE.inv, hE.dec.trans (glaw _ hu3 hu30)⟩

end

end X86.Pilot.ExecScalarsSetup
