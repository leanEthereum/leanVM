module

public import X86.Pilot.NC7Round1
public import X86.Pilot.NC10RgSnap

/-!
# `New_call_7`'s cuts at `RegSnap.snap`

The steps without an allocator call are proved for every `AllocModel` instance; run at `snap` of a state's memory
they keep the registry's bytes. Each cut such a step starts at converts to `snap` (`*_snap`), and each it ends at
converts back with the registry's bytes as at the start (`*_back`), from a block it holds live.
-/

namespace X86.Pilot.NC7Rg

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.RegSnap X86.Pilot.NC7Model X86.Pilot.NC7Inv1
  X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps6 X86.Pilot.NC7Steps8
  X86.Pilot.NC7Steps16 X86.Pilot.NC7Steps19 X86.Pilot.NC7Round1

@[expose] public section

variable [AllocModel] {S : DataMem}

/-! ## Blocks, slots, the task's facts -/

theorem blk_snap {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat} (h : Blk m d p n) (hr : RegEq S d) :
    @Blk (snap S) m d p n :=
  @Blk.mk (snap S) m d p n h.ne h.nw h.map h.rg h.fresh ((congrFun (snap_live hr) p).trans h.lv)

theorem blk_back {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat} (h : @Blk (snap S) m d p n) :
    Blk m d p n ∧ RegEq S d := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  have hr : RegEq S d := regEq_of_snap a6
  exact ⟨⟨a1, a2, a3, a4, a5, (congrFun (snap_live hr) p).symm.trans a6⟩, hr⟩

theorem done_snap {m : MachineData} {g : Nat} {d : DataMem} (h : Done m g d) (hr : RegEq S d) :
    @Done (snap S) m g d :=
  @Done.mk (snap S) m g d h.cap h.len (blk_snap h.blk hr) h.val

theorem done_snapB {m : MachineData} {g : Nat} {d : DataMem} (h : @Done (snap S) m g d) :
    Done m g d ∧ RegEq S d := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  obtain ⟨b, hr⟩ := blk_back a3
  exact ⟨⟨a1, a2, b, a4⟩, hr⟩

theorem dones_snap {m : MachineData} {g : Nat} {d : DataMem} (h : ∀ g', sOf m ≤ g' → g' < g → Done m g' d)
    (hr : RegEq S d) : ∀ g', sOf m ≤ g' → g' < g → @Done (snap S) m g' d :=
  fun g' h1 h2 => done_snap (h g' h1 h2) hr

theorem dones_back {m : MachineData} {g : Nat} {d : DataMem}
    (h : ∀ g', sOf m ≤ g' → g' < g → @Done (snap S) m g' d) : ∀ g', sOf m ≤ g' → g' < g → Done m g' d :=
  fun g' h1 h2 => (done_snapB (h g' h1 h2)).1

theorem tf_snap {m : MachineData} {g : Nat} {sP uP : BitVec 64} {ws : List (Nat × BitVec 64)} {d : MachineData}
    (h : TF m g sP uP ws d) : @TF (snap d.dmem) m g sP uP ws d :=
  @TF.mk (snap d.dmem) m g sP uP ws d h.lo h.hi h.cf h.rsp (dones_snap h.done (RegEq.refl _)) h.frame
    (blk_snap h.sB (RegEq.refl _)) (blk_snap h.uB (RegEq.refl _)) h.su h.sD h.uD h.keep

theorem tf_back {m : MachineData} {g : Nat} {sP uP : BitVec 64} {ws : List (Nat × BitVec 64)} {d : MachineData}
    (h : @TF (snap S) m g sP uP ws d) : TF m g sP uP ws d ∧ RegEq S d.dmem := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  obtain ⟨b7, hr⟩ := blk_back a7
  exact ⟨⟨a1, a2, a3, a4, dones_back a5, a6, b7, (blk_back a8).1, a9, a10, a11, a12⟩, hr⟩

theorem rf_snap {m : MachineData} {g : Nat} {sP uP oP : BitVec 64} {d : MachineData} (h : RF m g sP uP oP d) :
    @RF (snap d.dmem) m g sP uP oP d :=
  @RF.mk (snap d.dmem) m g sP uP oP d (tf_snap h.tf) (blk_snap h.oB (RegEq.refl _)) h.os h.ou h.oD

theorem rf_back {m : MachineData} {g : Nat} {sP uP oP : BitVec 64} {d : MachineData}
    (h : @RF (snap S) m g sP uP oP d) : RF m g sP uP oP d ∧ RegEq S d.dmem := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  obtain ⟨t, hr⟩ := tf_back a1
  exact ⟨⟨t, (blk_back a2).1, a3, a4, a5⟩, hr⟩

theorem pf_snap {m : MachineData} {g : Nat} {oP : BitVec 64} {d : DataMem} (h : PF m g oP d) :
    @PF (snap d) m g oP d :=
  @PF.mk (snap d) m g oP d h.lo h.hi (dones_snap h.done (RegEq.refl _)) h.frame (blk_snap h.oB (RegEq.refl _)) h.out
    h.oD

/-! ## The precondition -/

variable [XHostV]

theorem pre_snap {m : MachineData} (h : Pre m) (S : DataMem) : @Pre _ (snap S) m :=
  @Pre.mk _ (snap S) m h.sp h.fMap h.fNw h.df h.cMap h.cNw h.dMap h.dNw h.kMap h.kNw h.iMap h.iNw h.xMap h.xNw h.tAt
    h.tNw h.oMap h.oNw h.d1 h.d24 h.cnt h.big h.fC h.fD h.fK h.fI h.fX h.fT h.fO h.fR h.oD h.oK h.oI h.oX h.oT h.oR
    h.rC h.rD h.rK h.rI h.rX h.rT

theorem preA_snap {m : MachineData} (h : PreA m) (S : DataMem) : @PreA _ (snap S) m :=
  @PreA.mk _ (snap S) m (pre_snap h.toPre S) h.dI h.dK h.iK

theorem preR_snap {m : MachineData} (h : PreR m) (S : DataMem) : @PreR _ (snap S) m :=
  @PreR.mk _ (snap S) m (preA_snap h.toPreA S)
    (@Tables.mk _ (snap S) m h.piAt h.piNw h.rhoAt h.rhoNw h.rcAt h.rcNw h.rhoPi h.piF h.rhoF h.rcF h.piO h.rhoO h.rcO
      h.piR h.rhoR h.rcR) h.al

/-! ## The cuts -/

variable {k : Nat} {m : MachineData} {g : Nat} {sP uP oP : BitVec 64} {r : Nat} {st : MachineState}

theorem a80_snap (h : A80 k m g sP uP st) : @A80 _ (snap st.data.dmem) k m g sP uP st :=
  @A80.mk _ (snap st.data.dmem) k m g sP uP st h.pc h.lo h.hi h.cf h.rsp h.rax h.rbx h.r12 h.r13 h.r14 h.r15
    (dones_snap h.done (RegEq.refl _)) h.frame h.keep (blk_snap h.sB (RegEq.refl _)) h.sZ h.sD
    (blk_snap h.uB (RegEq.refl _)) h.su h.uD

theorem a238_back (h : @A238 _ (snap S) k m g sP uP st) : A238 k m g sP uP st ∧ RegEq S st.data.dmem := by
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨t, hr⟩ := tf_back a2
  exact ⟨⟨a1, t, a3⟩, hr⟩

theorem a285_snap (h : A285 k m g sP uP oP st) : @A285 _ (snap st.data.dmem) k m g sP uP oP st :=
  @A285.mk _ (snap st.data.dmem) k m g sP uP oP st h.pc (tf_snap h.tf) (blk_snap h.oB (RegEq.refl _)) h.oZ h.os h.ou
    h.oD h.rax h.rbx h.r12 h.r15 h.rbp h.st0

theorem h314_snap (h : H314 k m g sP uP oP r st) : @H314 _ (snap st.data.dmem) k m g sP uP oP r st :=
  @H314.mk _ (snap st.data.dmem) k m g sP uP oP r st h.pc (rf_snap h.rf) h.rl h.r10 h.r14 h.r12 h.rbx h.r15 h.rbp
    h.sat h.out

theorem h314_back (h : @H314 _ (snap S) k m g sP uP oP r st) : H314 k m g sP uP oP r st ∧ RegEq S st.data.dmem := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h
  obtain ⟨f, hr⟩ := rf_back a2
  exact ⟨⟨a1, f, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩, hr⟩

theorem n306_back (h : @N306 _ (snap S) k m g sP uP oP r st) : N306 k m g sP uP oP r st ∧ RegEq S st.data.dmem := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  obtain ⟨f, hr⟩ := rf_back a2
  exact ⟨⟨a1, f, a3, a4, a5, a6, a7, a8, a9⟩, hr⟩

theorem f44_snap (h : F44 k m g sP uP oP st) : @F44 _ (snap st.data.dmem) k m g sP uP oP st :=
  @F44.mk _ (snap st.data.dmem) k m g sP uP oP st h.pc h.cf h.rsp h.rbx (pf_snap h.pf)

/-- The next head, its slot `g` done, back from `snap`. -/
theorem th_backS (h : @TH _ (snap S) k m (g + 1) st) (hg : sOf m ≤ g) :
    TH k m (g + 1) st ∧ RegEq S st.data.dmem := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  exact ⟨⟨a1, a2, a3, a4, a5, a6, dones_back a7, a8⟩, (done_snapB (a7 g hg (Nat.lt_succ_self g))).2⟩

/-- The exit, a slot done, back from `snap`. -/
theorem x593_backS (h : @X593 _ (snap S) k m st) (hg : sOf m < eOf m) : X593 k m st ∧ RegEq S st.data.dmem := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  exact ⟨⟨a1, a2, a3, fun g' h1 h2 => (done_snapB (a4 g' h1 h2)).1, a5⟩,
    (done_snapB (a4 (sOf m) (Nat.le_refl _) hg)).2⟩

end

end X86.Pilot.NC7Rg
