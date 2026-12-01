module

public import X86.Pilot.RVKcPt
public import X86.Pilot.RScLvSpec
public import X86.Pilot.Reg0Inv

/-!
# `keccak::replay_keccak` with the registry kept: the invariant

`Lv m d`: every registry entry as at the entry. The walks write the frame, the callees but `replay_sumcheck` the
transcript and the stack (`XS`, apart from the registry: `lv_XS`), and `replay_sumcheck` runs with no challenges, so
keeps every entry (`ReplayScLv.PostLv`). `PostS` is `Post` with `Lv`; `PostLv` its form for callers: every entry at an
address of data memory kept, and `RegInv` kept.
-/

namespace X86.Pilot.RVKcLv

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.RVKc
open X86.Pilot.ReplaySc (nin0 nin_sub)
open X86.Pilot.RVKcWalks

@[expose] public section

variable [AllocModel]

/-- Every registry entry as at the entry. -/
def Lv (m : MachineData) (d : DataMem) : Prop := ∀ q, live d q = live m.dmem q

theorem Lv.start (m : MachineData) : Lv m m.dmem := fun _ => rfl

theorem Lv.same {m : MachineData} {d d' : DataMem} (h : Lv m d) (hl : ∀ q, live d' q = live d q) : Lv m d' :=
  fun q => (hl q).trans (h q)

theorem Lv.eq {m : MachineData} {d d' : DataMem} (h : Lv m d) (hd : d' = d) : Lv m d' := hd ▸ h

/-- What the walks and the callees but `replay_sumcheck` write: the transcript and the stack. -/
def XS (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (selfOf m) 360 q ∨ InRange (selfOf m + BitVec.ofNat 64 336) 8 q ∨ InRange (W m) (stack + 1216) q

variable [XHostV]

/-- `Post` with every registry entry kept. -/
def PostS (m m' : MachineData) : Prop := Post m m' ∧ Lv m m'.dmem

/-- **The postcondition with the registry kept**: `Post`, every registry entry at an address of data memory at the
entry as it was, and the registry's invariant kept. -/
def PostLv (m m' : MachineData) : Prop :=
  Post m m' ∧ (∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q) ∧ (RegInv m.dmem → RegInv m'.dmem)

def RetLv (m : MachineData) (st : MachineState) : Prop := Ret m st ∧ Lv m st.data.dmem

omit [XHostV] in
theorem postLv_of {m m' : MachineData} (h : PostS m m') : PostLv m m' :=
  ⟨h.1, fun q _ => h.2 q, fun hr => Reg0Alloc.regInv_same hr (fun q => h.2 q) h.1.2.2.2.2.1⟩

/-- **A change in `XS` keeps the registry.** -/
theorem lv_XS {m : MachineData} (hpre : Pre m) {d1 d2 : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d1 d2 X)
    (hX : ∀ q, X q → XS m q) : ∀ q, live d2 q = live d1 q :=
  MallocKit.live_eq hf fun i hi hq => by
    rcases hX _ hq with h | h | h
    · exact nin0 base_nw hpre.sN hpre.sG.symm (Nat.le_refl _) hi h
    · exact nin_sub base_nw hpre.sN hpre.sG.symm (by decide) (by decide) hi h
    · exact nin0 base_nw (wNw hpre.stk) (wG hpre.stk).symm (Nat.le_refl _) hi h

omit [XHostV] in
theorem xs_W {m : MachineData} {N : Nat} (hN : N ≤ stack + 1216) {q : BitVec 64} (h : InRange (W m) N q) : XS m q :=
  .inr (.inr (by unfold InRange at *; omega))

omit [XHostV] in
theorem xs_s328 {m : MachineData} {q : BitVec 64} (h : InRange (selfOf m) 328 q) : XS m q :=
  .inl (by unfold InRange at *; omega)

theorem xs_slot {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m) 8 q) : XS m q :=
  xs_W (by omega) (slot_W hpre h)

theorem xs_win {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = B m) {k n : Nat} (hk : k ≤ 1128)
    (hn : n ≤ k + 32) {q : BitVec 64} (h : InRange (rspOf d1 - BitVec.ofNat 64 k) n q) : XS m q :=
  xs_W (by omega) (win_in hpre hsp hk hn h)

theorem xs_out {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m + BitVec.ofNat 64 8) 24 q) :
    XS m q := by
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  have e := out_nat hpre
  refine xs_W (N := stack + 1216) (Nat.le_refl _) ?_
  unfold InRange at h ⊢
  rw [BitVec.toNat_sub] at h ⊢
  rw [e] at h
  have := q.isLt
  omega_only [h, e, hW, h0, w0, this]

/-- A walk writing the call slot keeps the registry. -/
theorem lvSlot {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hf : SameOutside d d' (InRange (B m) 8)) :
    ∀ q, live d' q = live d q :=
  lv_XS hpre hf fun _ h => xs_slot hpre h

/-- Through a walk writing the call slot and a callee keeping the registry. -/
theorem Lv.call {m : MachineData} (hpre : Pre m) {d d1 d2 : DataMem} (hlv : Lv m d)
    (hf1 : SameOutside d d1 (InRange (B m) 8)) (h2 : ∀ q, live d2 q = live d1 q) : Lv m d2 :=
  (hlv.same (lvSlot hpre hf1)).same h2

/-- A return through the pops writes no memory. -/
theorem lv_ret {m : MachineData} (hpre : Pre m) {st st' : MachineState} {ret : BitVec 64} {S : SState}
    (hb : PtB m st) (hm' : Match (E1 m st.data ret) S st'.data) (hok : retOk S = true) (hlv : Lv m st.data.dmem) :
    Lv m st'.data.dmem := by
  simp only [retOk, Bool.and_eq_true, beq_iff_eq] at hok
  exact hlv.eq (Match.dmem_eq hm' (E1_wf hpre hb ret) hok.2)

/-! ## The callees keep the registry -/

theorem lvGrind {m d1 d2 : MachineData} (hpre : Pre m) (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m)
    (hq : RVGrind.Post2 d1 d2) : ∀ q, live d2.dmem q = live d1.dmem q := by
  have hs : Duplex.selfOf d1 = selfOf m := hdi
  obtain ⟨⟨-, -, hfr, -⟩, -, -⟩ := hq
  have hF : GrindCheck.F d1 = rspOf d1 - BitVec.ofNat 64 1000 := rfl
  rw [hs, hF] at hfr
  exact lv_XS hpre hfr fun q h => h.elim .inl fun h => xs_win hpre hsp (by decide) (by decide) h

theorem lvSks {m d1 d2 : MachineData} (hpre : Pre m) (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m)
    (hq : RVSkipS.Post2 d1 d2) : ∀ q, live d2.dmem q = live d1.dmem q := by
  have hs : Duplex.selfOf d1 = selfOf m := hdi
  obtain ⟨⟨-, hfr, -⟩, -⟩ := hq
  have hF : SkipSamples.F d1 = rspOf d1 - BitVec.ofNat 64 968 := rfl
  rw [hs, hF] at hfr
  exact lv_XS hpre hfr fun q h => h.elim xs_s328 fun h => xs_win hpre hsp (by decide) (by decide) h

theorem lvNs {m d1 d2 : MachineData} (hpre : Pre m) (hsi : reg d1 .rsi = selfOf m)
    (hdi : reg d1 .rdi = B m + BitVec.ofNat 64 8) (hsp : rspOf d1 = B m) (hq : NextScalar.Post d1 d2) :
    ∀ q, live d2.dmem q = live d1.dmem q := by
  have hs : NextScalar.tsOf d1 = selfOf m := hsi
  have ho : NextScalar.outOf d1 = B m + BitVec.ofNat 64 8 := hdi
  have hF : NextScalar.F d1 = rspOf d1 - BitVec.ofNat 64 1000 := rfl
  obtain ⟨-, -, -, hfr, -⟩ := hq
  rw [hs, ho, hF] at hfr
  refine lv_XS hpre hfr fun q h => ?_
  rcases h with h | h | h | h
  · exact xs_out hpre h
  · exact xs_s328 h
  · exact .inr (.inl h)
  · exact xs_win hpre hsp (by decide) (by decide) h

theorem lvSsc {m d1 d2 : MachineData} (hpre : Pre m) (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m)
    (hq : SkipScalars.Post d1 d2) : ∀ q, live d2.dmem q = live d1.dmem q := by
  have hs : SkipScalars.selfOf d1 = selfOf m := hdi
  obtain ⟨-, -, -, hfr, -⟩ := hq
  refine lv_XS hpre hfr fun q h => ?_
  unfold SkipScalars.Fr at h
  rw [hs] at h
  rcases h with h | h | h
  · exact xs_s328 h
  · exact .inr (.inl h)
  · exact xs_win hpre hsp (k := 1064) (n := 1064) (by decide) (by decide) h

theorem lvSmp {m d1 d2 : MachineData} (hpre : Pre m) (hdi : reg d1 .rdi = selfOf m) (hsp : rspOf d1 = B m)
    (hq : SpongeSample.Post d1 d2) : ∀ q, live d2.dmem q = live d1.dmem q := by
  have hs : Duplex.selfOf d1 = selfOf m := hdi
  have hF : SpongeSample.F d1 = rspOf d1 - BitVec.ofNat 64 936 := rfl
  have hfr := SkipSamples.smp_frame hq
  rw [hs, hF] at hfr
  exact lv_XS hpre hfr fun q h => h.elim xs_s328 fun h => xs_win hpre hsp (by decide) (by decide) h

theorem lvRs {d1 d2 : MachineData} (hcx : reg d1 .rcx = 0) (hq : ReplayScLv.PostLv d1 d2) :
    ∀ q, live d2.dmem q = live d1.dmem q :=
  hq.2 hcx

end

end X86.Pilot.RVKcLv
