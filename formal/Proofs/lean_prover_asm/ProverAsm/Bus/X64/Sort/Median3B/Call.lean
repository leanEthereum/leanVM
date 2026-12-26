module

public import ProverAsm.Bus.X64.Sort.Median3B.Facts
public import ProverAsm.Bus.X64.Sort.Median3B.Walks
public import Elf.X64.Sym.Cfg.Rt

/-!
# `median3_rec<&LeafBlock>`: its entry and its calls

`entry_at`: the entry cut. A recursive call is entered 64 bytes below the entry's RSP; with the runtime as at the entry
and the function's own bytes kept, the callee's precondition holds (`callee_pre`), and what it does is a `CallEff` the
cut after it inherits (`call_eff`).
-/

namespace ProverAsm.Bus.X64.Sort.Median3B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Commit.X64 (wfro_of)
open ProverAsm.Runtime.LibcWitness (GotSlots.frame)

set_option Elab.async false

@[expose] public section

/-- The facts at the entry: the direction flag clear, the runtime's invariant. -/
def PE (rt : Runtime) (σ : RtState) : (Nat → BitVec 64) → MachineData → Prop :=
  fun _ d => d.df = false ∧ rt.Inv σ d.dmem

section
variable [Host] {rt : Runtime} {S S' : Nat} {σ : RtState} {v : BitVec 64} {ps : List Nat} {key : Nat → Nat}
  {m0 : MachineData} {k : Nat}

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 64 r

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 64 := by
  rw [g0, entryG_low (by decide)]; rfl

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions = [(rspOf m0 - BitVec.ofNat 64 64, 72)] := by
  show [(g0 m0 17, 72)] = _
  rw [g0_17]

/-- A byte of the frame, from 64 below the entry's RSP, is not outer memory. -/
theorem frame_not_out (hpre : Median3BPre rt S σ v ps key m0) (hS : 64 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 64 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : ¬Out σ S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rintro (h | h)
  · exact (frame_ok hpre hS h1 h2).2.2 h
  · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
    omega

/-- **At the entry.** -/
theorem entry_at (hpre : Median3BPre rt S σ v ps key m0) (hS : 64 ≤ S) :
    At2 k m0 64 (Out σ S m0) NoH entry (PE rt σ) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have ht : ∀ i < 72, (rspOf m0 - BitVec.ofNat 64 64 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 64 + i :=
    fun i hi => by rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
  refine At2.entry2 (fsz := 64) (rest := []) (labs := []) (lw := []) (ret := 20) (ro := [])
    (wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_) (fun w hw => by cases hw)
    (fun r b n hr i hi => ?_) ⟨hpre.2.2.2.2.2.2, hpre.1.2.1⟩
  · have hx' : x ∈ [(rspOf m0 - BitVec.ofNat 64 64, 72)] := by rw [← entry_regions (k := k) (d := m0)]; exact hx
    rw [List.mem_singleton] at hx'
    subst hx'
    unfold NoWrap; rw [rsp_sub (by omega)]; omega
  · have hx' : x ∈ [(rspOf m0 - BitVec.ofNat 64 64, 72)] := by rw [← entry_regions (k := k) (d := m0)]; exact hx
    rw [List.mem_singleton] at hx'
    subst hx'
    intro i hi
    exact (frame_ok hpre hS (by rw [ht i hi]; omega) (by rw [ht i hi]; omega)).2.1
  · show List.Pairwise _ (entry.envAt k (g0 m0) m0).regions
    rw [entry_regions]; exact List.pairwise_singleton _ _
  · have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
    rw [entry_regions] at hr'
    match r, hr' with
    | 0, hr' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr').symm
      exact frame_not_out hpre hS (by rw [ht i hi]; omega) (by rw [ht i hi]; omega)
    | r + 1, hr' => cases hr'

/-! ## A call -/

/-- A callee's stack, entered 64 bytes below the entry's RSP with `S'` bytes, is the function's. -/
theorem callee_stack (hpre : Median3BPre rt S σ v ps key m0) (hS' : S' + 64 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64) {a : BitVec 64}
    (ha : scratchRet d S' a) : scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h64 := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 S').toNat = (rspOf m0).toNat - 64 - S' :=
    by rw [rsp_sub (by omega), h64]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A callee's scratch stack: below the frame, the function's outer memory. -/
theorem callee_scratch (hpre : Median3BPre rt S σ v ps key m0) (hS' : S' + 64 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64) {a : BitVec 64}
    (ha : scratch d S' a) :
    Out σ S m0 a ∧ a.toNat < (rspOf m0).toNat - 64 ∧ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h64 := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 S').toNat = (rspOf m0).toNat - 64 - S' :=
    by rw [rsp_sub (by omega), h64]
  rw [inRange_iff (by omega), h3] at ha
  refine ⟨.inr ?_, by omega, ?_⟩
  · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  · unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega

omit [Host] in
/-- A byte `i` past `a` lies in the range from `a`. -/
theorem inRange_at {a : BitVec 64} {n i : Nat} (h : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-- **A callee's runtime precondition**, entered 64 bytes below the entry's RSP. -/
theorem callee_rtPre (hpre : Median3BPre rt S σ v ps key m0) (hS' : S' + 64 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64)
    (hk : KeptRel (rtRel σ.own) m0.dmem d.dmem)
    (hkeep : Keeps σ S m0 d.dmem) (hinv : rt.Inv σ d.dmem) : RtPre rt S' σ d := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h64 := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  refine ⟨⟨by rw [hd, h64]; omega, by rw [hd, h64]; omega, fun i hi => ?_⟩, hinv,
    hpre.1.2.2.1.kept_rt hk, fun a ha => hpre.1.2.2.2.1 a (callee_stack hpre hS' hd ha),
    GotSlots.frame hpre.1.2.2.2.2.1 fun l hl i hi => hkeep _ ⟨(hpre.1.2.2.2.2.1.1 l hl).1.1 i hi,
      (hpre.1.2.2.2.2.1.1 l hl).2.2 i hi, hpre.1.2.2.2.2.2 l hl i hi⟩,
    fun l hl i hi hs => hpre.1.2.2.2.2.2 l hl i hi (callee_stack hpre hS' hd hs)⟩
  · have hsr : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 64 - S' + i)) :=
      inRange_at (by omega)
    have := hk.getRt (hpre.1.2.2.2.1 _ hsr) (hpre.1.1.2.2 (S - 64 - S' + i) (by omega))
    have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 64 - S' + i) =
        rspOf d - BitVec.ofNat 64 S' + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [hd, toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
        toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), h64]; omega), rsp_sub (by omega), h64]
      omega
    rwa [he] at this

/-- **A callee's regions**: the function's, off the callee's stack. -/
theorem callee_regions (hpre : Median3BPre rt S σ v ps key m0) (hS' : S' + 64 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64) {rs : List (BitVec 64 × Nat)}
    (h : Regions σ m0 S rs) : Regions σ d S' rs := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h64 := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  obtain ⟨hreg, hpw⟩ := h
  refine ⟨fun x hx => ⟨⟨(hreg x hx).1.1, ?_⟩, (hreg x hx).2⟩, hpw⟩
  have hap := (hreg x hx).1.2
  have hnw := (hreg x hx).1.1
  unfold Apart at hap ⊢
  unfold NoWrap at hnw
  rw [rsp_sub hS0] at hap
  rw [hd, rsp_sub (by rw [h64]; omega), h64]
  omega

/-- **A callee's precondition**: the run's three starts in RDI, RSI, RDX, its length in RCX, the runtime and the
function's own bytes as at the entry. -/
theorem callee_pre (hpre : Median3BPre rt S σ v ps key m0) (hS' : S' + 64 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64)
    (hk0 : KeptRel (rtRel σ.own) m0.dmem d.dmem)
    (hkeep : Keeps σ S m0 d.dmem) (hinv : rt.Inv σ d.dmem) (hdf : d.df = false)
    (hq : 1 ≤ (reg d .rcx).toNat)
    (hruns : ∀ p ∈ [reg d .rdi, reg d .rsi, reg d .rdx], RunAt v ps.length (reg d .rcx).toNat p) :
    Median3BPre rt S' σ v ps key d :=
  ⟨callee_rtPre hpre hS' hd hk0 hkeep hinv, src_of hpre hkeep,
    fun p hp => ⟨key_of hpre hkeep hp, callee_regions hpre hS' hd (hpre.2.2.1 p hp).2⟩, hq, hruns,
    callee_regions hpre hS' hd hpre.2.2.2.2.2.1, hdf⟩

/-- **What a call does**: a `CallEff` over a cut whose one region is the frame. -/
theorem call_eff (hpre : Median3BPre rt S σ v ps key m0) (hS : 64 ≤ S) (hS' : S' + 64 ≤ S)
    {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {st : MachineState} {d1 d2 : MachineData} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 64 (Out σ S m0) NoH A P g st (rtRel σ.own)) (hrs : A.rs = rs0)
    (hk1 : Kept st.data.dmem d1.dmem) (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 64)
    (hpost : RtPost rt S' σ σ (fun _ => False) d1 d2) :
    CallEff (A.envAt k g st.data) (Out σ S m0) m0 B g' p clim
      (fun a => σ.own a ∨ scratch d1 S' a ∨ False ∨ (d1.dmem.get? a).isNone) d1 d2 (rtRel σ.own) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine CallEff.of_rt hpost (hA.kept.trans hk1) (fun a h => .inl h) (fun a h => .inl (.inl h))
    (fun a h => .inl (callee_scratch hpre hS' hd h).1) (fun a h => h.elim)
    (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_)
  have hr' : (A.regions g)[r]? = some (b, n) := hr
  rw [Cut.regions_get, hrs] at hr'
  match r, hr' with
  | 0, hr' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr').symm
    have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 64 := by rw [← hA.fixed.base]; simp
    have ht : (g 17 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 64 + i := by
      rw [e17, toNat_add_ofNat _ _ (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
    rcases h with h | h | h
    · exact (frame_ok hpre hS (by rw [ht]; omega) (by rw [ht]; omega)).2.2 h
    · have := (callee_scratch hpre hS' hd h).2.1
      rw [ht] at this; omega
    · exact h
  | r + 1, hr' => cases hr'

end

end

end ProverAsm.Bus.X64.Sort.Median3B
