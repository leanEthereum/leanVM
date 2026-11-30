module

public import X86.Pilot.ExecScalarsSetupS118
public import X86.Pilot.ExecScalarsSetupMemK
public import X86.Pilot.ExecScalarsSetupWalks3
public import X86.Pilot.ExecScalarsMemSpec
public import X86.Pilot.ExecScalarsPutLink

/-!
# `cpu::execute::execute_scalars`: the entry's `put`s, generic part

`CM` (from 118 to 131: the `GPow` at 640, the `Mem` at 272, `SC` with their blocks) and `put_step`: from a `put` call
leaf whose walk wrote the return slot only, `Mem::put(c, v)` by `PutSpec` when the model's `putS` succeeds, `CM`
after it with the model's `Mem`, RAX zero.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsMemCall
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsPutLink

@[expose] public section

variable [AllocModel]

/-- The `GPow` at 640 and the `Mem` at 272 built, with `SC` over their blocks (118 to 131). -/
structure CM {S : Sem} (GR : GRep S) (m : MachineData) (g : S.G) (mw : MemW) (st : MachineState) : Prop where
  sc : SC m st (mgBlk GR st.data.dmem m)
  rs : Rs m st
  inv : GInv GR st.data.dmem (gG m)
  dec : GR.dec st.data.dmem (gG m) = g
  mi : MemInv st.data.dmem (mM m)
  mem : memOf st.data.dmem (mM m) = mw

omit [AllocModel] in
/-- No byte of `a`'s range in `b`'s: apart. -/
theorem apart_of_bytes {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h : ∀ i < n, ¬InRange b k (a + BitVec.ofNat 64 i)) : Apart a n b k := by
  unfold NoWrap at ha hb
  unfold Apart
  refine Classical.byContradiction fun hc => ?_
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · refine h (b.toNat - a.toNat) (by omega) ?_
    rw [X86.Sym.inRange_iff hb, X86.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  · refine h 0 hn ?_
    rw [X86.Sym.inRange_iff hb, X86.Sym.toNat_add_ofNat _ _ (by omega)]
    omega

omit [AllocModel] in
theorem inRange_pos {a q : BitVec 64} {n : Nat} (h : InRange a n q) : 0 < n := by
  unfold InRange at h
  omega

variable [XHost]

/-- **A `put` from the entry**: `Mem::put(c, v)` from a call leaf whose walk wrote the return slot only, the model's
`putS` succeeding; `CM` after it with the model's `Mem`, RAX zero. -/
theorem put_step {S : Sem} {GR : GRep S} (hput : PutSpec) {k : Nat} {m : MachineData} {g : S.G} {mw mq : MemW}
    {st st1 : MachineState} {E : Env} {c i0 : Nat} {v : W2} (hs : Stk (1736 + cStk) m)
    (hal : (rspOf m).toNat % 16 = 8) (cm : CM GR m g mw st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F8 m) 8)) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df) (hr1 : rspOf st1.data = F8 m)
    (hpc1 : Stop.Ok E k st1 (.call putL i0)) (hrdi : reg st1.data .rdi = mM m)
    (hsi : (reg st1.data .rsi).toNat = c) (hc : c < 2 ^ 32) (hv : (reg st1.data .rdx, reg st1.data .rcx) = v)
    (hpt : mw.putS c v = .ok mq) (hkp : ∀ q ∈ [Reg64.r15, .rbx, .r14], reg st1.data q = reg st.data q)
    {Q : MachineState → Prop}
    (hcont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i0) → CM GR m g mq st2 → reg st2.data .rax = 0 →
      Eventually stepX Q st2) : Eventually stepX Q st1 := by
  have sc := cm.sc
  have own := sc.own
  obtain ⟨hmF, hnF⟩ := f8_ok hs
  have e1 := f8_nat hs
  have e3 := wn_nat hs
  have hsp := hs.sp
  have hc0 : cStk = 4096 := rfl
  have hnF' := hnF
  unfold NoWrap at hnF'
  obtain ⟨hWn, hWg⟩ := win_facts hs
  unfold NoWrap nWn at hWn
  unfold Apart nWn at hWg
  have bn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at bn
  have hkm : Kept m.dmem st.data.dmem := sc.cf.kept
  have hkm1 : Kept m.dmem st1.data.dmem := hkm.trans hk1
  have hfo : ∀ o, o < 1752 → (F8 m + BitVec.ofNat 64 o).toNat = (F8 m).toNat + o := fun o ho => f8o hs ho
  have hM0 : mM m = F8 m + BitVec.ofNat 64 280 := by
    have h := fr_f8 hs 272
    simp only [Nat.reduceAdd] at h
    exact h
  have hG0 : gG m = F8 m + BitVec.ofNat 64 648 := by
    have h := fr_f8 hs 640
    simp only [Nat.reduceAdd] at h
    exact h
  have eM : (mM m).toNat = (F8 m).toNat + 280 := by rw [hM0, hfo 280 (by decide)]
  have eG : (gG m).toNat = (F8 m).toNat + 648 := by rw [hG0, hfo 648 (by decide)]
  have hMn : NoWrap (mM m) 144 := by unfold NoWrap; rw [eM]; omega_only [hnF']
  have hGn : NoWrap (gG m) 96 := by unfold NoWrap; rw [eG]; omega_only [hnF']
  have hF8in : ∀ q, InRange (F8 m) 8 q → InRange (F8 m) 1752 q := fun q h => by
    rw [X86.Sym.inRange_iff hnF']
    rw [X86.Sym.inRange_iff (by omega_only [hnF'])] at h
    omega_only [h]
  have hF8s : ∀ q, InRange (F8 m) 1752 q → (m.dmem.get? q).isSome := fun q h => mapped_in hmF h
  have hF8g : ∀ q, InRange (F8 m) 1752 q → ¬InRange base size q := fun q h => win_notBase hs (f8_win hs h)
  have hMF : ∀ q, InRange (mM m) 144 q → InRange (F8 m) 1752 q := fun q h => by
    rw [X86.Sym.inRange_iff hMn, eM] at h
    rw [X86.Sym.inRange_iff hnF']
    omega_only [h]
  have hGF : ∀ q, InRange (gG m) 96 q → InRange (F8 m) 1752 q := fun q h => by
    rw [X86.Sym.inRange_iff hGn, eG] at h
    rw [X86.Sym.inRange_iff hnF']
    omega_only [h]
  have mfr : ∀ b ∈ memBlocks st.data.dmem (mM m), ∀ i < b.2, m.dmem.get? (b.1 + BitVec.ofNat 64 i) = none :=
    fun b hb => own.fresh b (List.mem_append_left _ hb)
  have gfr : ∀ b ∈ GR.blk st.data.dmem (gG m), ∀ i < b.2, m.dmem.get? (b.1 + BitVec.ofNat 64 i) = none :=
    fun b hb => own.fresh b (List.mem_append_right _ hb)
  have inMem0 : ∀ q, InMem st.data.dmem (mM m) q → m.dmem.get? q = none := fun q ⟨b, hb, h⟩ => inF (mfr b hb) h
  have noneF : ∀ q, m.dmem.get? q = none → ¬InRange (F8 m) 1752 q := fun q h1 h2 => by
    have := hF8s q h2
    rw [h1] at this
    exact absurd this (by decide)
  -- through the walk
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    MallocKit.live_eq hf1 fun i hi hx => hF8g _ (hF8in _ hx) (X86.inRange_add bn hi)
  obtain ⟨mi1, md1, mb1⟩ := MemInv.keepL cm.mi hMn hf1 (fun q hx => ⟨fun hq => by
      rw [X86.Sym.inRange_iff hMn, eM] at hq
      rw [X86.Sym.inRange_iff (by omega_only [hnF'])] at hx
      omega_only [hq, hx], fun hq => noneF q (inMem0 q hq) (hF8in q hx)⟩) (fun b _ _ => hlv1 b.1)
  obtain ⟨gi1, gd1, gb1⟩ := GInv.keep cm.inv
    (fun i hi => hf1 _ fun hx => by
      have h1 := hF8in _ hx
      rw [X86.Sym.inRange_iff hnF', hG0, add2, hfo _ (by omega)] at h1
      rw [X86.Sym.inRange_iff (by omega_only [hnF']), hG0, add2, hfo _ (by omega)] at hx
      omega_only [hx])
    (fun b hb i hi => hf1 _ fun hx => noneF _ (gfr b hb i hi) (hF8in _ hx)) hlv1
  have inMem1 : ∀ q, InMem st1.data.dmem (mM m) q → m.dmem.get? q = none := fun q ⟨b, hb, h⟩ =>
    inMem0 q ⟨b, by rw [mb1] at hb; exact hb, h⟩
  have hap := own.apart
  unfold mgBlk apartL at hap
  obtain ⟨-, hgA, hXA⟩ := List.pairwise_append.mp hap
  have hmM : Mapped m.dmem (mM m) 144 := by rw [hM0]; exact hmF.shift (by decide)
  have hwM : Mapped m.dmem (Wn m) (stack + cStk) := hs.wMap.mono (by omega_only [hc0])
  -- `Mem::put`
  have hMC : MemCallAt st1.data (mM m) := by
    refine ⟨callStk hs hkm1 (hdf1.trans sc.cf.df) hr1, mi1, hmM.of_kept hkm1, hMn, ?_, ?_, fun b hb h0 => ?_,
      fun b hb h0 => ?_, call_al hs hal hr1⟩
    · rw [w_call hs hr1]; unfold Apart; rw [eM]; omega_only [e1, e3, hsp, hc0]
    · unfold Apart; rw [eM]; omega_only [hWg, e1, e3, hsp, hc0, hnF']
    · rw [mb1] at hb
      rw [w_call hs hr1]
      exact apF (cm.mi.own b hb h0).2 (Nat.pos_of_ne_zero h0) (by omega_only [hc0]) (mfr b hb) hwM
    · rw [mb1] at hb
      exact apF (cm.mi.own b hb h0).2 (Nat.pos_of_ne_zero h0) (by decide) (mfr b hb) hmM
  have hpo := putS_ok hpt
  have hPre : PutPre st1.data := by
    refine ⟨by rw [hrdi]; exact hMC, by rw [hsi]; exact hc, ?_⟩
    rw [hrdi, hsi, hv, md1, cm.mem, hpo.1]
    simp
  refine call_leaf hpc1 hput hPre fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hrax, he⟩ := hq.1 mq (by rw [hrdi, hsi, hv, md1, cm.mem]; exact hpo.2)
  rw [hrdi, win_eq hs hr1] at he
  obtain ⟨hcs, hdf2⟩ := hq.2
  have hwn : NoWrap (Wn m) (stack + cStk) := by unfold NoWrap; omega_only [hWn]
  have winW : ∀ q, WinM m q → InRange (Wn m) nWn q := fun q h => by
    unfold WinM at h
    rw [X86.Sym.inRange_iff hwn] at h
    rw [X86.Sym.inRange_iff (by unfold nWn; omega_only [hWn])]
    unfold nWn
    omega_only [h]
  have frNY : ∀ q, (F8 m).toNat + 8 ≤ q.toNat → q.toNat < (F8 m).toNat + 1752 → ¬InRange (mM m) 144 q →
      ¬(InRange (mM m) 144 q ∨ InMem st1.data.dmem (mM m) q ∨ WinM m q ∨ st1.data.dmem.get? q = none ∨
        InRange base size q) := fun q h1 h2 h3 hy => by
    have hin : InRange (F8 m) 1752 q := by rw [X86.Sym.inRange_iff hnF']; omega
    rcases hy with hy | hy | hy | hy | hy
    · exact h3 hy
    · exact noneF q (inMem1 q hy) hin
    · unfold WinM at hy
      rw [X86.Sym.inRange_iff hwn] at hy
      omega_only [hy, h1, e1, e3, hsp, hc0]
    · have := hkm1 q (hF8s q hin)
      rw [hy] at this
      exact absurd this (by decide)
    · exact hF8g q hin hy
  have frY : ∀ q, m.dmem.get? q = none → (st1.data.dmem.get? q).isSome → ¬InRange base size q →
      ¬InMem st1.data.dmem (mM m) q → ¬(InRange (mM m) 144 q ∨ InMem st1.data.dmem (mM m) q ∨ WinM m q ∨
        st1.data.dmem.get? q = none ∨ InRange base size q) := fun q h1 h2 h3 h4 hy => by
    rcases hy with hy | hy | hy | hy | hy
    · exact noneF q h1 (hMF q hy)
    · exact h4 hy
    · have := win_some hs (winW q hy)
      rw [h1] at this
      exact absurd this (by decide)
    · rw [hy] at h2
      exact absurd h2 (by decide)
    · exact h3 hy
  have gNM : ∀ b ∈ GR.blk st.data.dmem (gG m), ∀ i < b.2, ¬InMem st1.data.dmem (mM m) (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi ⟨b', hb', hq⟩ => by
    rw [mb1] at hb'
    have p0 := inRange_pos hq
    have hp := hXA b' hb' b hb (by omega) (by omega)
    exact not_inRange_of_apart (apart_symm hp) (own.own b (List.mem_append_right _ hb) (by omega)).2
      (own.own b' (List.mem_append_left _ hb') (by omega)).2 hi hq
  obtain ⟨gi2, gd2, gb2⟩ := GInv.keepL gi1
    (fun i hi => he.same _ (frNY _ (by rw [hG0, add2, hfo _ (by omega)]; omega)
      (by rw [hG0, add2, hfo _ (by omega)]; omega)
      (by rw [X86.Sym.inRange_iff hMn, eM, hG0, add2, hfo _ (by omega)]; omega)))
    (fun b hb i hi => by
      rw [gb1] at hb
      exact he.same _ (frY _ (gfr b hb i hi) ((GR.own _ _ gi1.ok b (by rw [gb1]; exact hb)).1 i hi)
        (not_inRange_of_apart (own.gh b (List.mem_append_right _ hb) (by omega))
          (own.own b (List.mem_append_right _ hb) (by omega)).2 bn hi) (gNM b hb i hi)))
    (fun b hb h0 hlv => he.live b.1 b.2 (Nat.pos_of_ne_zero h0) hlv ((GR.own _ _ gi1.ok b hb).1)
      (fun i hi => gNM b (by rw [gb1] at hb; exact hb) i hi))
  have hown : Own m st2.data.dmem (mgBlk GR st2.data.dmem m) := by
    unfold mgBlk
    rw [gb2, gb1]
    refine ⟨List.pairwise_append.mpr ⟨he.inv.apart, hgA, fun a ha b hb h0a h0b => ?_⟩, fun b hb => ?_,
      fun b hb h0 => ?_, fun b hb h0 => ?_⟩
    · refine apart_of_bytes (Nat.pos_of_ne_zero h0a) (Nat.pos_of_ne_zero h0b) (he.inv.own a ha h0a).2
        (own.own b (List.mem_append_right _ hb) h0b).2 fun i hi hq => ?_
      obtain ⟨hj, hqe⟩ := inRange_eq hq
      rcases he.new a ha i hi with hm | hn
      · rw [← hqe] at hm
        exact gNM b hb _ hj hm
      · have := (GR.own _ _ gi1.ok b (by rw [gb1]; exact hb)).1 _ hj
        rw [hqe, hn] at this
        exact absurd this (by decide)
    · rcases List.mem_append.mp hb with hb | hb
      · exact fun i hi => (he.new b hb i hi).elim (inMem1 _) (nk hkm1)
      · exact gfr b hb
    · rcases List.mem_append.mp hb with hb | hb
      · exact he.inv.own b hb h0
      · exact GR.own _ _ gi2.ok b (by rw [gb2, gb1]; exact hb)
    · rcases List.mem_append.mp hb with hb | hb
      · exact he.inv.gh b hb h0
      · exact own.gh b (List.mem_append_right _ hb) h0
  have hcs' : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := hcs
  have hfX : SameOutside st.data.dmem st2.data.dmem fun q => InRange (F8 m) 8 q ∨ (InRange (mM m) 144 q ∨
      InMem st1.data.dmem (mM m) q ∨ WinM m q ∨ st1.data.dmem.get? q = none ∨ InRange base size q) :=
    fun q hq => (he.same q fun h => hq (.inr h)).trans (hf1 q fun h => hq (.inl h))
  refine hcont st2 hpc2 ⟨SC.chg sc hfX
    (fun q hq => ?_) (fun o ho hx => ?_) (fun q hq => he.kept q (fun hm => by
      rw [inMem1 q hm] at hq; exact absurd hq (by decide)) (hkm1 q hq)) (hdf2.trans hdf1)
    (hsp2.trans (by rw [hr1]; exact f8_add hs)) hown,
    ⟨(hcs' .r15 rfl).trans ((hkp .r15 (by simp)).trans cm.rs.r15),
      (hcs' .rbx rfl).trans ((hkp .rbx (by simp)).trans cm.rs.rbx),
      (hcs' .r14 rfl).trans ((hkp .r14 (by simp)).trans cm.rs.r14)⟩,
    gi2, gd2.trans (gd1.trans cm.dec), he.inv, he.dec⟩ hrax
  · rcases hq with hq | hq | hq | hq | hq | hq
    · exact .inl (f8_win hs (hF8in q hq))
    · exact .inl (f8_win hs (hMF q hq))
    · exact .inr (.inr (inMem1 q hq))
    · exact .inl (winW q hq)
    · exact .inr (.inr (nk hkm1 hq))
    · exact .inr (.inl hq)
  · have e := hfo (8 + o) (by omega)
    rw [← fr_f8 hs] at e
    rcases hx with hx | hx
    · rw [X86.Sym.inRange_iff (by omega_only [hnF']), e] at hx
      omega_only [hx, ho]
    · exact frNY _ (by rw [e]; omega) (by rw [e]; omega) (by rw [X86.Sym.inRange_iff hMn, eM, e]; omega) hx

end

end X86.Pilot.ExecScalarsSetup
