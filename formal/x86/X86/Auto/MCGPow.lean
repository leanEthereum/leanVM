module

public import X86.Auto.MCGPowCuts
public import X86.Auto.PoolWrap
public import X86.Pilot.LayoutBuildGpFam
public meta import X86.Auto.MCGPowCuts
public meta import X86.Auto.PoolWrap

/-!
# `map_collect` for `g_powers` by the generic wrapper (`PoolWrap.lean`)

`map_collect(n, |i| F64(g_pow(i as u32)))`: the `Vec` of `n` words, word `i` `g_pow(i as u32)`, from the task's
program theorem (`New_call_390ccfe5`, `GPowersTask`), `malloc`'s contract and `dispatch`'s. The wrapper's code is
`W` (its skeleton `MCGPowCuts`), decided by `ok`; the task family `LayoutBuild.gpF` (stack 152, the closure's word
and `g_pow`'s tables read, slots `s..e` written) is the slots family `Q`, its obligations `qOk` from `GpD`.
-/

namespace X86.Auto.MCGPow

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Stable_parallel_map_collect_b9b798d7 X86.Pilot
  X86.Pilot.DispatchKit
open X86.Pilot.LayoutBuild (gpF GpD gpTasks gpJoin)

@[expose] public section

/-- The wrapper's code. -/
def W : MCW where
  code := code
  jumps := jumps
  stops := sk.stops
  fsz := 32
  ret0 := cE.ret
  alloc := "malloc"
  rust := false
  al := 8
  cA := cA
  cD := cD
  cZ := cZ

theorem ok : W.ok 8 0 X86.Code.F.New_call_390ccfe5.sym = true := by decide +kernel

section
variable [XHost] [AllocModel] {D : Nat} {m : MachineData}

/-- `g_pow`'s tables. -/
def tabs : List (BitVec 64 × Nat) := [(GPow.loT, 524288), (GPow.hiT, 524288), (GPow.mT, 8)]

/-- Slot `i` holds `g_pow(i as u32)`. -/
def R (m : MachineData) (i : Nat) (d : DataMem) (a : BitVec 64) : Prop :=
  word d a = GPowersTask.gpowE m (i % 2 ^ 32)

/-- The tasks' family. -/
def Q : SlotsFam where
  F := fun _ => gpF
  S := 152
  es := 8
  cb := 0
  task := X86.Code.F.New_call_390ccfe5.sym
  ro := fun _ => tabs
  R := R

omit [AllocModel] in
theorem laws : Q.Laws :=
  ⟨fun _ => rfl, fun _ d s e p => by
    show _ ↔ e ≤ nOf d ∧ InRange (word d.dmem (dataOf d + BitVec.ofNat 64 0) + _) _ p
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl,
   fun _ _ _ _ _ h hr => (word_congr fun j hj => h j hj).trans hr⟩

/-- **The entry**: the generic wrapper's, `n ≤ 2^32` (`i as u32`), `g_pow`'s table of masks, its tables apart. -/
structure Pre (D : Nat) (m : MachineData) : Prop where
  toMC : MCPre W Q D m
  n32 : nIn m ≤ 2 ^ 32
  mAt : BytesAt m.dmem GPow.mT GPow.mBytes
  lh : Apart GPow.loT 524288 GPow.hiT 524288

/-- **The return**: the `Vec` of `n` words, word `i` `g_pow(i as u32)`. -/
abbrev Post (D : Nat) : MachineData → MachineData → Prop := MCPost 8 8 32 (D + 152) R

omit [AllocModel] in
theorem tab_mem : (GPow.loT, 524288) ∈ tabs ∧ (GPow.hiT, 524288) ∈ tabs ∧ (GPow.mT, 8) ∈ tabs := by
  simp [tabs]

/-- **What `dispatch`'s entry knows** (`GpD`), from `SD`. -/
theorem gpd_of (hpre : Pre D m) {d : MachineData} {G : BitVec 64} (hD : SD Q 32 (D + 152) m d G) :
    GpD d G (nIn m) := by
  obtain ⟨t1, t2, t3⟩ := tab_mem
  have hro := hpre.toMC.ro
  have hw : MCWin 32 (D + 152) m := hpre.toMC.w
  obtain ⟨fm, fn, -⟩ := frame_at hw hD.ent (o := 8) (n := 8) (by omega) (by omega)
  have hG : word d.dmem (dataOf d) = G := by
    have := hD.buf
    rwa [show BitVec.ofNat 64 Q.cb = 0#64 from rfl, BitVec.add_zero] at this
  refine ⟨hG, hD.n, hpre.n32, by rw [hD.data]; exact fm, by rw [hD.data]; exact fn,
    (hro.map _ t1).of_kept hD.ent.kept, hro.nw _ t1, (hro.map _ t2).of_kept hD.ent.kept, hro.nw _ t2, fun i hi => ?_,
    hro.nw _ t3, hpre.lh, hD.bf.map, hD.bf.nw, fun p hp hr => ?_, ?_⟩
  · rw [ROk.same hpre.toMC.w hro hD.ent t3 (DispatchKit.inRange_self (hro.nw _ t3) (by simpa [GPow.mBytes] using hi))]
    exact hpre.mAt i hi
  · have hn' := (hD.bf.none hp).1
    rcases hr with h | h
    · rw [hD.data] at h
      have := hw.mapped (.inl ((frame_at hw hD.ent (o := 8) (n := 8) (by omega) (by omega)).2.2 p h))
      rw [hn'] at this
      cases this
    · have : (m.dmem.get? p).isSome := by
        rcases h with h | h | h
        · exact mapped_at (hro.map _ t1) (hro.nw _ t1) h
        · exact mapped_at (hro.map _ t2) (hro.nw _ t2) h
        · exact mapped_at (hro.map _ t3) (hro.nw _ t3) h
      rw [hn'] at this
      cases this
  · show Int64.ofBitVec (reg d .rsi) = _
    rw [hD.call]
    rfl

/-- `g_pow` at `dispatch`'s entry as at the wrapper's: the tables are kept. -/
theorem gpow_same (hpre : Pre D m) {d : MachineData} (hE : DispEntry 32 (D + 152) m d) {e : Nat} (he : e < 2 ^ 32) :
    GPowersTask.gpowE d e = GPowersTask.gpowE m e := by
  obtain ⟨t1, t2, -⟩ := tab_mem
  have hro := hpre.toMC.ro
  refine GPowersTask.gpowE_congr (fun i hi => word_congr fun j hj => ?_) (fun i hi => word_congr fun j hj => ?_) he
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ROk.same hpre.toMC.w hro hE t1 (DispatchKit.inRange_self (hro.nw _ t1) (by omega))
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ROk.same hpre.toMC.w hro hE t2 (DispatchKit.inRange_self (hro.nw _ t2) (by omega))

/-- **The family's obligations**: from `GpD` and the task's program theorem. -/
theorem qOk (hpre : Pre D m)
    (ht : Spec (Labels.label X86.Code.F.New_call_390ccfe5.sym) GPowersTask.Pre GPowersTask.Post) :
    Q.Ok 32 (D + 152) m where
  ro _ _ _ p h := by
    rcases h with h | h
    · exact .inl h
    · obtain ⟨t1, t2, t3⟩ := tab_mem
      rcases h with h | h | h
      · exact .inr ⟨_, t1, h⟩
      · exact .inr ⟨_, t2, h⟩
      · exact .inr ⟨_, t3, h⟩
  tasks d G hD := gpTasks ht (gpd_of hpre hD)
  join d d' G hD hj i hi := by
    show word d'.dmem (G + BitVec.ofNat 64 (8 * i)) = _
    rw [gpJoin (gpd_of hpre hD) hj i hi, gpow_same hpre hD.ent (Nat.mod_lt _ (by decide))]

/-- **`map_collect` for `g_powers`**, over `dispatch`'s contract `DispSpecX D X`. -/
theorem spec {k : Nat} (hp : Placed code k) (hx : ExtFs) {X : Family → MachineData → Prop} (hd : DispSpecX D X)
    {Pw : MachineData → Prop} (hP : ∀ m, Pw m → Pre D m)
    (hX : ∀ m, Pw m → ∀ d G, SD Q 32 (D + 152) m d G → X gpF d)
    (ht : Spec (Labels.label X86.Code.F.New_call_390ccfe5.sym) GPowersTask.Pre GPowersTask.Post)
    (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) : Spec (Host.addrOf k) Pw (Post D) :=
  MCW.spec (W := W) (Q := Q) hp hx ok laws hd (fun m h => (hP m h).toMC) (fun m h => qOk (hP m h) ht) hX
    (fun _ => hmal) (fun h => nomatch h)

/-- **The multithreaded side**: `DispatchSpec D`, no entry condition. -/
theorem specMT {k : Nat} (hp : Placed code k) (hx : ExtFs) (hd : DispatchSpec D)
    (ht : Spec (Labels.label X86.Code.F.New_call_390ccfe5.sym) GPowersTask.Pre GPowersTask.Post)
    (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) : Spec (Host.addrOf k) (Pre D) (Post D) :=
  spec hp hx (DispSpecX.ofMT hd) (fun _ h => h) (fun _ _ _ _ _ => trivial) ht hmal

/-- **On one thread**: `MCPreI` and the family's extra facts. -/
structure PreI (D : Nat) (m : MachineData) : Prop where
  toPre : Pre D m
  toI : MCPreI W Q D m

/-- **The single-thread statement**: `DispatchSpecI D` (proved of the code for `144 ≤ D`, `dispatchSpecI_of`). -/
theorem specI {k : Nat} (hp : Placed code k) (hx : ExtFs) (hd : DispatchKit.DispatchSpecI D)
    (ht : Spec (Labels.label X86.Code.F.New_call_390ccfe5.sym) GPowersTask.Pre GPowersTask.Post)
    (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) : Spec (Host.addrOf k) (PreI D) (Post D) :=
  MCW.specI (W := W) (Q := Q) hp hx ok laws hd (fun _ h => h.toI) (fun _ h => qOk h.toPre ht) (fun _ => hmal)
    (fun h => nomatch h)

end

end

end X86.Auto.MCGPow
