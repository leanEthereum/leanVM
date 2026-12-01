module

public import X86.Pilot.AHxDgCall
public import X86.Pilot.AHxBdMem
public import X86.Pilot.AHxWeLoopDefs

/-!
# `apply_hint`, arm 11: the `Mem` through the `dlog_at` calls

`afterX`: `dlog_at` called with RSP `R 240` from memory `x` changes, from `x`, only the arm's window, the `GPow`'s box
word (`GW`), the registry and bytes that were not data memory. `RefOk m x`: the reference memory `x` of the rest of
the arm: the `Mem`'s facts there (`MemAt N`), its model and blocks the entry's, data memory kept, `g_pow`'s tables'
bytes the entry's. `RefOk.dlog`: through a `dlog_at` call.
-/

namespace X86.Pilot.AHxDg

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv X86.Pilot.AHxBd
open X86.Pilot.PBits (MemAt WinN putsF)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBe (DCall GW)
open X86.Pilot.AHxWe (TabQ TabOk TabAt)

@[expose] public section

variable [AllocModel] [XHostV]

/-- **`dlog_at` from memory `x`**: see the module doc. -/
theorem afterX {m : MachineData} (hM : MemAt N m (MOf m)) {x : DataMem} {d e : MachineData}
    (hrsp : rspOf d = R 240 m) (hdi : reg d .rdi = R 240 m + BitVec.ofNat 64 104)
    (hcx : reg d .rcx = reg m .rcx) (hso : SameOutside x d.dmem (InRange (R 240 m) 248)) (hkp : Kept x d.dmem)
    (hq : ExecDlogAt.Post d e) :
    SameOutside x e.dmem (fun q => WinN N m q ∨ GW m q ∨ InRange base size q ∨ x.get? q = none) ∧
      (∀ q, (x.get? q).isSome → live e.dmem q = live x q) ∧ Kept x e.dmem := by
  have hra : rspOf m = rspOf m := rfl
  obtain ⟨g1, g2, g3, g4, hc⟩ := g240 hM hra
  have hR : ∀ q, InRange (R 240 m) 248 q → WinN N m q := fun q h => by
    rw [← inR_eq (p := R 240 m) (q := q)]
    exact win240 hM hra h
  have l400 : (W 400 d).toNat = (rspOf m).toNat - 240 - (stack + 400) := by
    unfold W; rw [hrsp, toNat_below (by rw [g1]; omega_only [g3, hc]), g1]
  have hl0 : ∀ q, live d.dmem q = live x q :=
    live_eq hso fun i hi h => base_notWinN hM hra i hi (hR _ h)
  refine ⟨(hso.trans hq.2.2.1).mono fun q h => ?_, fun q hq' => ?_, hkp.trans hq.2.2.2.2.2.1⟩
  · rcases h with h | (h | h | h | h) | h
    · exact .inl (hR q h)
    · refine .inl ?_
      unfold WinN
      rw [X86.Sym.inRange_iff (by rw [l400]; omega_only [g3, g4, g2, hc]), l400] at h
      rw [X86.Sym.inRange_iff g4, g2]
      omega_only [h, g3, hc]
    · unfold ExecDlogAt.outOf at h
      rw [hdi] at h
      refine .inl ?_
      rw [← inR_eq (p := R 240 m + BitVec.ofNat 64 104) (q := q), BitVec.add_assoc, ← BitVec.ofNat_add]
      exact win240 hM hra (by have := h; unfold InRange at this; omega)
    · exact .inr (.inr (.inl h))
    · refine .inr (.inr (.inr ?_))
      rcases ha : x.get? q with _ | y
      · rfl
      · have := hkp q (by rw [ha]; rfl)
        rw [h] at this
        exact absurd this (by decide)
    · unfold ExecDlogAt.gOf at h
      rw [hcx] at h
      exact .inr (.inl h)
  · rw [hq.2.2.2.1 q (hkp q hq'), hl0]

omit [AllocModel] [XHostV] in
/-- The box word lies in the `GPow`'s 96 bytes. -/
theorem gw96 {m : MachineData} (hn : NoWrap (reg m .rcx) 96) {q : BitVec 64} (h : GW m q) :
    InRange (reg m .rcx) 96 q := by
  unfold GW at h
  unfold NoWrap at hn
  rw [X86.Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  rw [X86.Sym.inRange_iff hn]
  omega

/-- The reference memory `x`: see the module doc. -/
structure RefOk (m : MachineData) (x : DataMem) : Prop where
  mem : MemAt N (withMem m x) (MOf m)
  mo : memOf x (MOf m) = memOf m.dmem (MOf m)
  mb : memBlocks x (MOf m) = memBlocks m.dmem (MOf m)
  kp : Kept m.dmem x
  tab : ∀ q, TabQ q → x.get? q = m.dmem.get? q

theorem RefOk.init {m : MachineData} (h : MemAt N m (MOf m)) : RefOk m m.dmem :=
  ⟨h, rfl, rfl, Kept.refl _, fun _ _ => rfl⟩

/-- **The reference memory through a `dlog_at` call.** -/
theorem RefOk.dlog {m : MachineData} (hb : BP m) {x : DataMem} (hR : RefOk m x) {d e : MachineData}
    (hrsp : rspOf d = R 240 m) (hdi : reg d .rdi = R 240 m + BitVec.ofNat 64 104) (hcx : reg d .rcx = reg m .rcx)
    (hso : SameOutside x d.dmem (InRange (R 240 m) 248)) (hkp : Kept x d.dmem) (hpre : ExecDlogAt.Pre d)
    (hq : ExecDlogAt.Post d e) : RefOk m e.dmem := by
  obtain ⟨hf, hl, hk⟩ := afterX hb.mem hrsp hdi hcx hso hkp hq
  have hgn : NoWrap (reg m .rcx) 96 := by have h := hpre.gNw; unfold ExecDlogAt.gOf at h; rwa [hcx] at h
  have hG : ∀ q, GW m q → ¬InRange (MOf m) 144 q ∧ ¬InMem (withMem m x).dmem (MOf m) q := fun q h => by
    refine ⟨(hb.gw q h).1, fun ⟨b, hb', hin⟩ => (hb.gw q h).2 ⟨b, by rw [← hR.mb]; exact hb', hin⟩⟩
  obtain ⟨hA, hO, -, hB⟩ := AHxBd.MemAt.chgB hR.mem hG hf hl hk
  refine ⟨hA, hO.trans hR.mo, hB.trans hR.mb, hR.kp.trans hk, fun q hq' => ?_⟩
  have hs := hb.tab.sep q hq'
  have hm : (m.dmem.get? q).isSome := by
    rcases hq' with h | h | h
    · obtain ⟨i1, i2⟩ := inRange_eq h
      rw [← i2]; exact (F64Inv.mapped_of_bytes hb.tab.pLo) _ (by rw [AHxWe.tlo_len]; exact i1)
    · obtain ⟨i1, i2⟩ := inRange_eq h
      rw [← i2]; exact (F64Inv.mapped_of_bytes hb.tab.pHi) _ (by rw [AHxWe.thi_len]; exact i1)
    · obtain ⟨i1, i2⟩ := inRange_eq h
      rw [← i2]; exact (F64Inv.mapped_of_bytes hb.tab.pM) _ i1
  refine (hf q fun h => ?_).trans (hR.tab q hq')
  rcases h with h | h | h | h
  · obtain ⟨i1, i2⟩ := inRange_eq h
    rcases hq' with h' | h' | h'
    · obtain ⟨j1, j2⟩ := inRange_eq h'
      rw [← j2] at h
      exact not_inRange_of_apart hb.tab.lW hb.tab.lNw hb.mem.stk.wNw j1 h
    · obtain ⟨j1, j2⟩ := inRange_eq h'
      rw [← j2] at h
      exact not_inRange_of_apart hb.tab.hW hb.tab.hNw hb.mem.stk.wNw j1 h
    · obtain ⟨j1, j2⟩ := inRange_eq h'
      rw [← j2] at h
      exact not_inRange_of_apart hb.tab.mW hb.tab.mNw hb.mem.stk.wNw j1 h
  · exact hs.2.2.2.1 (gw96 hgn h)
  · exact hs.2.2.1 h
  · have := hR.kp q hm
    rw [h] at this
    exact absurd this (by decide)

/-- `g_pow`'s tables at the reference memory. -/
theorem RefOk.tabAt {m : MachineData} (hb : BP m) {x : DataMem} (hR : RefOk m x) : TabAt m x := by
  have kb : ∀ {a : BitVec 64} {bs : List UInt8}, BytesAt m.dmem a bs →
      (∀ i < bs.length, TabQ (a + BitVec.ofNat 64 i)) → BytesAt x a bs := fun hB hq i hi =>
    (hR.tab _ (hq i hi)).trans (hB i hi)
  refine ⟨kb hb.tab.pLo fun i hi => .inl (AHxBh.inRn _ (by rw [AHxWe.tlo_len] at hi; exact hi)),
    kb hb.tab.pHi fun i hi => .inr (.inl (AHxBh.inRn _ (by rw [AHxWe.thi_len] at hi; exact hi))),
    kb hb.tab.pM fun i hi => .inr (.inr (AHxBh.inRn _ hi)), fun q hq => ?_⟩
  unfold InMem
  rw [hR.mb]
  exact (hb.tab.sep q hq).2.1

end

end X86.Pilot.AHxDg
