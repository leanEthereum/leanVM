module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3.Facts
public import Elf.X64.Sym.Cfg.Rt

/-!
# `median3_rec`: its entry and its calls

`entry_at`: the entry cut. A recursive call is entered 64 bytes below the entry's RSP; with the
runtime as at the entry and the function's own bytes kept, the callee's precondition holds
(`callee_pre`), and what it does is a `CallEff` the cut after it inherits (`call_eff`).

`Median3LtS Stp rt S N` is `Median3Spec` for runs shorter than `N`: the induction on the run's length
that `median3_spec` makes.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- **`median3_rec`'s contract for runs shorter than `N`.** -/
def Median3LtS [Host] (Stp : MachineState → Prop) (rt : Runtime) (S N : Nat) : Prop :=
  ∀ σ sizes xs v c sp, Sort.SpecS Stp (Kraken.label! median3Label)
    (fun m => Median3Pre rt S σ sizes xs v c sp m ∧ (reg m .rcx).toNat < N) (Median3Post rt S σ xs v)

/-- The facts at the entry: the direction flag clear, the runtime's invariant. -/
def PE [Kraken.Labels] (rt : Runtime) (σ : RtState) : (Nat → BitVec 64) → MachineData → Prop :=
  fun _ d => d.df = false ∧ rt.Inv σ d.dmem

section
variable [Host] {rt : Runtime} {S S' N : Nat} {σ : RtState} {sizes xs : List Nat}
  {v c sp : BitVec 64} {m0 : MachineData} {k : Nat}

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 64 r

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 64 := by
  rw [g0, entryG_low (by decide)]; rfl

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions = [(rspOf m0 - BitVec.ofNat 64 64, 72), (reg m0 .r8, 8)] := by
  show [(g0 m0 17, 72), (g0 m0 8, 8)] = _
  rw [g0_17, show (8 : Nat) = Reg64.r8.idx from rfl, g0_reg]

omit [Host] in
/-- A byte of the frame, from 64 below the entry's RSP, is not outer memory. -/
theorem frame_not_out [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) (hS : 64 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 64 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    ¬Out σ S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rintro (h | h)
  · exact (frame_ok hpre hS h1 h2).2.2 h
  · rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at h
    omega

omit [Host] in
/-- The closure's 8 bytes at R8. -/
theorem clos_mine [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) {i : Nat} (hi : i < 8) :
    Mine σ S m0 (reg m0 .r8 + BitVec.ofNat 64 i) :=
  mine_pre hpre (x := (reg m0 .r8, 8)) (by simp [rsPre]) hi

omit [Host] in
theorem clos_offStack [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) :
    OffStack m0 S (reg m0 .r8) 8 :=
  ((pre_parts hpre).2.2.2.2.2.2.2.1.1 (reg m0 .r8, 8) (by simp [rsPre])).1

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : Median3Pre rt S σ sizes xs v c sp m0) (hS : 64 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hoffE := clos_offStack hpre
  refine ProverAsm.Commit.X64.wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_ <;> rw [entry_regions] at *
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · unfold NoWrap; rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega
    · exact hoffE.1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · intro i hi
      have ht : (rspOf m0 - BitVec.ofNat 64 64 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 64 + i := by
        rw [toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
      exact (frame_ok hpre hS (by rw [ht]; omega) (by rw [ht]; omega)).2.1
    · exact fun i hi => (clos_mine hpre hi).1
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    exact apart_frame hpre hS hoffE

/-- **At the entry.** -/
theorem entry_at (hpre : Median3Pre rt S σ sizes xs v c sp m0) (hS : 64 ≤ S) :
    At2 k m0 64 (Out σ S m0) NoH entry (PE rt σ) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine At2.entry2 (fsz := 64) (rest := [(8, 8)]) (labs := []) (lw := []) (ret := 22) (ro := [1])
    (entry_wf hpre hS) (fun w hw => by cases hw) (fun r b n hr i hi => ?_)
    ⟨(pre_parts hpre).2.2.2.2.2.2.2.2, hpre.1.2.1⟩
  have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
  rw [entry_regions] at hr'
  match r, hr' with
  | 0, hr' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr').symm
    have ht : (rspOf m0 - BitVec.ofNat 64 64 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 64 + i := by
      rw [toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
    exact frame_not_out hpre hS (by rw [ht]; omega) (by rw [ht]; omega)
  | 1, hr' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr').symm
    exact (clos_mine hpre hi).not_out hpre
  | r + 2, hr' => cases hr'

/-! ## A call -/

omit [Host] in
/-- A callee's stack, entered 64 bytes below the entry's RSP with `S'` bytes, is the function's. -/
theorem callee_stack [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) (hS' : S' + 64 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64) {a : BitVec 64}
    (ha : scratchRet d S' a) : scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - 56 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h64 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 64) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 S').toNat = (rspOf m0).toNat - 64 - S' :=
    by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h64]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
  omega

omit [Host] in
/-- A callee's scratch stack: below the frame, the function's outer memory. -/
theorem callee_scratch [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) (hS' : S' + 64 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64) {a : BitVec 64}
    (ha : scratch d S' a) :
    Out σ S m0 a ∧ a.toNat < (rspOf m0).toNat - 64 ∧ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h64 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 64) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 S').toNat = (rspOf m0).toNat - 64 - S' :=
    by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h64]
  rw [inRange_iff (by omega), h3] at ha
  refine ⟨.inr ?_, by omega, ?_⟩
  · rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
    omega
  · unfold scratchRet
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
    omega

omit [Host] in
/-- **A callee's runtime precondition**, entered 64 bytes below the entry's RSP. -/
theorem callee_rtPre [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) (hS' : S' + 64 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64) (hk : KeptRel (rtRel σ.own) m0.dmem d.dmem)
    (hkeep : Keeps σ S m0 d.dmem) (hinv : rt.Inv σ d.dmem) : RtPre rt S' σ d := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h64 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 64) (by omega)
  refine ⟨⟨by rw [hd, h64]; omega, by rw [hd, h64]; omega, fun i hi => ?_⟩, hinv,
    ProverAsm.Runtime.LiveApart.kept_rt hpre.1.2.2.1 hk,
    fun a ha => hpre.1.2.2.2.1 a (callee_stack hpre hS' hd ha).1,
    LibcWitness.GotSlots.frame hpre.1.2.2.2.2.1 fun l hl i hi => hkeep _ (got_mine hpre hl hi),
    fun l hl i hi h => hpre.1.2.2.2.2.2 l hl i hi (callee_stack hpre hS' hd h).1⟩
  have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 64 - S' + i) =
      rspOf d - BitVec.ofNat 64 S' + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [hd, toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0,
      toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h64]; omega),
      ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h64]
    omega
  have hsd : scratchRet d S' (rspOf d - BitVec.ofNat 64 S' + BitVec.ofNat 64 i) := by
    have e : rspOf d - BitVec.ofNat 64 S' + BitVec.ofNat 64 i - (rspOf d - BitVec.ofNat 64 S') =
        BitVec.ofNat 64 i := by bv_omega
    unfold scratchRet InRange
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi
  have hn : ¬σ.own (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 64 - S' + i)) := by
    rw [he]; exact hpre.1.2.2.2.1 _ (callee_stack hpre hS' hd hsd).1
  have := hk.getRt hn (hpre.1.1.2.2 (S - 64 - S' + i) (by omega))
  rwa [he] at this

omit [Host] in
/-- **A callee's regions**: the function's, off the callee's stack. -/
theorem callee_regions [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) (hS' : S' + 64 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64) :
    Regions σ d S' (rsPre xs sizes v sp (reg m0 .r8) c) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h64 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 64) (by omega)
  obtain ⟨hreg, hpw⟩ := (pre_parts hpre).2.2.2.2.2.2.2.1
  refine ⟨fun x hx => ⟨⟨(hreg x hx).1.1, ?_⟩, (hreg x hx).2⟩, hpw⟩
  have hap := (hreg x hx).1.2
  have hnw := (hreg x hx).1.1
  unfold Apart at hap ⊢
  unfold NoWrap at hnw
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hap
  rw [hd, ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [h64]; omega), h64]
  omega

omit [Host] in
/-- **A callee's precondition**: the run's three starts in RDI, RSI, RDX, its length in RCX, the
closure in R8, the runtime and the function's own bytes as at the entry. -/
theorem callee_pre [Kraken.Labels] (hpre : Median3Pre rt S σ sizes xs v c sp m0) (hS' : S' + 64 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64) (hk0 : KeptRel (rtRel σ.own) m0.dmem d.dmem)
    (hkeep : Keeps σ S m0 d.dmem) (hinv : rt.Inv σ d.dmem) (hdf : d.df = false)
    (hq : 1 ≤ (reg d .rcx).toNat)
    (hruns : ∀ p ∈ [reg d .rdi, reg d .rsi, reg d .rdx], RunAt v xs.length (reg d .rcx).toNat p)
    (hr8 : reg d .r8 = reg m0 .r8) : Median3Pre rt S' σ sizes xs v c sp d := by
  refine ⟨callee_rtPre hpre hS' hd hk0 hkeep hinv, src_of hpre hkeep, (pre_parts hpre).2.2.1, hq, hruns,
    ?_, sizes_of hpre hkeep, ?_, hdf⟩
  · rw [hr8]; exact clos_of hpre hkeep
  · rw [hr8]; exact callee_regions hpre hS' hd

/-- **What a call does**: a `CallEff` over a cut whose regions are the frame and the closure. -/
theorem call_eff (hpre : Median3Pre rt S σ sizes xs v c sp m0) (hS : 64 ≤ S) (hS' : S' + 64 ≤ S)
    {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    {st : MachineState} {d1 d2 : MachineData} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 64 (Out σ S m0) NoH A P g st (rtRel σ.own)) (hrs : A.rs = rs0)
    (hk1 : Kept st.data.dmem d1.dmem) (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 64)
    (hpost : RtPost rt S' σ σ (fun _ => False) d1 d2) :
    CallEff (A.envAt k g st.data) (Out σ S m0) m0 B g' p clim
      (fun a => σ.own a ∨ scratch d1 S' a ∨ False ∨ (d1.dmem.get? a).isNone) d1 d2 (rtRel σ.own) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine CallEff.of_rt (Rel := σ.own) hpost (hA.kept.trans hk1) (fun a h => .inl h)
    (fun a h => .inl (.inl h)) (fun a h => .inl (callee_scratch hpre hS' hd h).1) (fun a h => h.elim)
    (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_)
  have hr' : (A.regions g)[r]? = some (b, n) := hr
  rw [Cut.regions_get, hrs] at hr'
  match r, hr' with
  | 0, hr' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr').symm
    have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 64 := by rw [← hA.fixed.base]; simp
    have ht : (g 17 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 64 + i := by
      rw [e17, toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega),
        ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
    rcases h with h | h | h
    · exact (frame_ok hpre hS (by rw [ht]; omega) (by rw [ht]; omega)).2.2 h
    · have := (callee_scratch hpre hS' hd h).2.1
      rw [ht] at this; omega
    · exact h
  | 1, hr' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr').symm
    have e8 : g 8 = reg m0 .r8 := hA.fixed.regs .r8
    rw [e8] at h
    have hm := clos_mine hpre hi
    rcases h with h | h | h
    · exact hm.2.1 h
    · exact hm.2.2 (callee_scratch hpre hS' hd h).2.2
    · exact h
  | r + 2, hr' => cases hr'

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Median3
