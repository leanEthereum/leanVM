module

public import ProverAsm.Bus.X64.Sort.Median3K.Code
public import ProverAsm.Bus.X64.Sort.Move
public import ProverAsm.Contract.Sort.Unstable
public import Elf.X64.Sym.Cfg.Rt

/-!
# `median3_rec`: the memory it reads, its entry and its calls

`median3_rec` (`Median3Spec`) writes only its frame (the 64 bytes below the return address, the callee's return slot
included), and its calls only the stack below it and the runtime's memory (`Out`): every byte of the slice (`Mine`) is
at every cut as at the entry (`keeps_at`). `entry_at`: the entry cut. A recursive call is entered 64 bytes below the
entry's RSP; with the runtime as at the entry and the slice kept, the callee's precondition holds (`callee_pre`), and
what it does is a `CallEff` the cut after it inherits (`call_eff`).

The elements: `At` reads an element's `sz` bytes only (`Local`), which are data memory (`ElemMapped`).
-/

namespace ProverAsm.Bus.X64.Sort.Median3K

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Commit.X64 (wfro_of)
open ProverAsm.Runtime.LibcWitness (GotSlots.frame)

set_option Elab.async false

@[expose] public section

/-- A run's start: `n` elements of the `len` at `v` from it. -/
def RunAt (sz : Nat) (v : BitVec 64) (len n : Nat) (p : BitVec 64) : Prop := ∃ i, i + n ≤ len ∧ p = off v (sz * i)

/-- An element of the `len` at `v`. -/
abbrev Elem (sz : Nat) (v : BitVec 64) (len : Nat) (p : BitVec 64) : Prop := RunAt sz v len 1 p

/-- `median3_rec`'s contract for runs shorter than `N`, a run ending at its return or at `Stp`: the induction
`median3_spec` makes, with `Stp` a stop entry (`AtStop`, `SpecLt`) or nothing (`median3_spec_nostop`). -/
def SpecLtS [Host] (Stp : MachineState → Prop) {α : Type} (l : Label) (rt : Runtime) (S : Nat)
    (At : DataMem → BitVec 64 → α → Prop) (sz N : Nat) : Prop :=
  ∀ σ xs v m, Median3Pre rt S σ At sz xs v m ∧ (reg m .rcx).toNat < N → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Median3Post rt S σ sz xs.length v m st.data) ∨
      Stp st) ⟨m, Kraken.label! l⟩

/-- `median3_rec`'s contract for runs shorter than `N`, a run ending at its return or a stop entry. -/
def SpecLt [Host] {α : Type} (l : Label) (rt : Runtime) (S : Nat) (At : DataMem → BitVec 64 → α → Prop) (sz N : Nat) :
    Prop :=
  ∀ σ xs v, SpecOrStop (Kraken.label! l) (fun m => Median3Pre rt S σ At sz xs v m ∧ (reg m .rcx).toNat < N)
    (Median3Post rt S σ sz xs.length v)

theorem specLt_iff [Host] {α : Type} {l : Label} {rt : Runtime} {S : Nat} {At : DataMem → BitVec 64 → α → Prop}
    {sz N : Nat} : SpecLt l rt S At sz N ↔ SpecLtS AtStop l rt S At sz N := Iff.rfl

/-- The function's outer memory: the runtime's and the stack below the frame. -/
def Out (σ : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 64) a

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- A byte the function only reads: data memory at the entry, not the runtime's, not the stack's. -/
def Mine (σ : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ.own a ∧ ¬scratchRet m0 S a

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 64 []

/-- A cut whose frame is its first region, 72 bytes, and whose dirty ranges are the frame's 64 bytes below the return
address. -/
def FrameCut (c : Cut2) : Prop := c.rs[0]? = some (17, 72) ∧ ∀ q ∈ c.dirty, q = (0, 0, 64)

/-- Memory that holds the function's own bytes as at the entry. -/
def Keeps (σ : RtState) (S : Nat) (m0 : MachineData) (d : DataMem) : Prop :=
  ∀ a, Mine σ S m0 a → d.get? a = m0.dmem.get? a

/-- The facts at the entry: the direction flag clear, the runtime's invariant. -/
def PE (rt : Runtime) (σ : RtState) : (Nat → BitVec 64) → MachineData → Prop :=
  fun _ d => d.df = false ∧ rt.Inv σ d.dmem

theorem frameCut_entry (s : Shape) : FrameCut (entry s) := ⟨rfl, fun q hq => by cases hq⟩
theorem frameCut_k1 (s : Shape) : FrameCut (k1 s) := ⟨rfl, fun q hq => by simpa [k1] using hq⟩
theorem frameCut_k2 (s : Shape) : FrameCut (k2 s) := ⟨rfl, fun q hq => by simpa [k2] using hq⟩
theorem frameCut_k3 (s : Shape) : FrameCut (k3 s) := ⟨rfl, fun q hq => by simpa [k3] using hq⟩
theorem frameCut_md (s : Shape) : FrameCut (md s) := ⟨rfl, fun q hq => by simpa [md] using hq⟩

section
variable [Host] {α : Type} {rt : Runtime} {S S' : Nat} {σ : RtState} {At : DataMem → BitVec 64 → α → Prop}
  {sz : Nat} {xs : List α} {v : BitVec 64} {m0 : MachineData} {k : Nat}

/-- The stack's bounds at the entry. -/
theorem stack_facts (hpre : Median3Pre rt S σ At sz xs v m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hpre.1.1.1, hpre.1.1.2.1⟩

/-- A byte from 64 below the entry's RSP to its return address: on the stack, data memory, not the runtime's. -/
theorem frame_ok (hpre : Median3Pre rt S σ At sz xs v m0) (hS : 64 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 64 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a ∧ (m0.dmem.get? a).isSome ∧ ¬σ.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hsr : scratchRet m0 S a := by
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  refine ⟨hsr, ?_, hpre.1.2.2.2.1 a hsr⟩
  unfold scratchRet at hsr
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hsr
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by rw [rsp_sub hS0]; omega) (by rw [rsp_sub hS0]; omega)
  exact hpre.1.1.2.2 i hi

/-- **The slice's bytes** are the function's own. -/
theorem mine_slice (hmap : ElemMapped At sz) (hpre : Median3Pre rt S σ At sz xs v m0) {i : Nat}
    (hi : i < sz * xs.length) : Mine σ S m0 (v + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨⟨hnw, hap⟩, hown, -⟩ := hpre.2.2.2.2.2.1.1 _ List.mem_cons_self
  dsimp only at hnw hap hown
  refine ⟨ElemsAt.mapped hmap hpre.2.1 i hi, hown i hi, fun hs => ?_⟩
  unfold scratchRet at hs
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
    toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega)] at hs
  unfold Apart at hap
  rw [rsp_sub hS0] at hap
  unfold NoWrap at hnw
  omega

omit [Host] in
theorem Mine.not_unm {a : BitVec 64} (h : Mine σ S m0 a) : ¬Unm m0 a := fun hu => by
  have := h.1; unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at this; cases this

theorem Mine.not_out (hpre : Median3Pre rt S σ At sz xs v m0) {a : BitVec 64} (h : Mine σ S m0 a) :
    ¬Out σ S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rintro (h' | h')
  · exact h.2.1 h'
  · refine h.2.2 ?_
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega)] at h' ⊢
    omega

/-- The frame's region at a cut: its first, from 64 below the entry's RSP. -/
theorem frame_region {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 64 (Out σ S m0) NoH c P g st (rtRel σ.own))
    (hc : c.rs[0]? = some (17, 72)) {b : BitVec 64} {n : Nat} {d : MachineData}
    (hb : (c.envAt k g d).regions[0]? = some (b, n)) {lo hi : Nat} (hhi : hi ≤ 72) {a : BitVec 64}
    (h1 : b.toNat + lo ≤ a.toNat) (h2 : a.toNat < b.toNat + hi) :
    (rspOf m0).toNat - 64 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  have hb' : (c.regions g)[0]? = some (g 17, 72) := by rw [Cut.regions_get, hc]; rfl
  have : (b, n) = (g 17, 72) := Option.some.inj (hb.symm.trans hb')
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 64 := by rw [← hA.fixed.base]; simp
  have hlo : 64 ≤ (rspOf m0).toNat := by
    by_contra hlt
    have := (hA.wf.noWrap 0 _ _ hb')
    rw [e17, BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    omega
  rw [e17, rsp_sub hlo] at h1 h2
  omega

/-- **The function's own bytes are as at the entry** at a cut that dirties the frame only. -/
theorem keeps_at (hpre : Median3Pre rt S σ At sz xs v m0) (hS : 64 ≤ S) {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 64 (Out σ S m0) NoH B P g st (rtRel σ.own)) (hc : FrameCut B) : Keeps σ S m0 st.data.dmem :=
  fun a ha => hA.frame a fun h => by
    rcases h with ⟨q, hq, b, n, hb, h1, h2⟩ | h | h | h
    · obtain rfl := hc.2 q hq
      obtain ⟨h3, h4⟩ := frame_region hA hc.1 hb (by decide) h1 h2
      exact ha.2.2 (frame_ok hpre hS h3 h4).1
    · exact h
    · exact ha.not_out hpre h
    · exact ha.not_unm h

/-- **The function's own bytes are as at the entry** after a leaf from such a cut that writes the frame only. -/
theorem keeps_leaf (hpre : Median3Pre rt S σ At sz xs v m0) (hS : 64 ≤ S) {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 64 (Out σ S m0) NoH B P g st (rtRel σ.own)) (hc : FrameCut B)
    (hm : Match (B.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy frW = true) :
    Keeps σ S m0 st'.data.dmem := fun a ha =>
  (hm.sameOutside_within hA.wf hw a fun ⟨q, hq, b, n, hb, h1, h2⟩ => by
    simp only [frW, List.mem_singleton] at hq; subst hq
    obtain ⟨h3, h4⟩ := frame_region hA hc.1 hb (by decide) h1 h2
    exact ha.2.2 (frame_ok hpre hS h3 h4).1).trans (keeps_at hpre hS hA hc a ha)

/-- **The slice**, where the function's own bytes are kept. -/
theorem src_of (hloc : Local At sz) (hmap : ElemMapped At sz)
    (hpre : Median3Pre rt S σ At sz xs v m0) {d : DataMem} (hk : Keeps σ S m0 d) : ElemsAt At sz d v xs :=
  ElemsAt.of_eq hloc hpre.2.1 fun _ hi => hk _ (mine_slice hmap hpre hi)

/-- **The runtime's invariant across a leaf** that writes the frame only. -/
theorem inv_leaf (hpre : Median3Pre rt S σ At sz xs v m0) (hS : 64 ≤ S) {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 64 (Out σ S m0) NoH B P g st (rtRel σ.own)) (hc : B.rs[0]? = some (17, 72))
    (hm : Match (B.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy frW = true)
    (hinv : rt.Inv σ st.data.dmem) : rt.Inv σ st'.data.dmem :=
  rt.inv_frame σ _ _ hinv fun a ho => hm.sameOutside_within hA.wf hw a fun ⟨q, hq, b, n, hb, h1, h2⟩ => by
    simp only [frW, List.mem_singleton] at hq; subst hq
    obtain ⟨h3, h4⟩ := frame_region hA hc hb (by decide) h1 h2
    exact (frame_ok hpre hS h3 h4).2.2 ho

/-- **An element of the slice**: its `sz` bytes the function's own, not wrapping. -/
theorem elem_mine (hmap : ElemMapped At sz) (hpre : Median3Pre rt S σ At sz xs v m0)
    {p : BitVec 64} (h : Elem sz v xs.length p) :
    NoWrap p sz ∧ ∀ j < sz, Mine σ S m0 (p + BitVec.ofNat 64 j) := by
  obtain ⟨i, hi, rfl⟩ := h
  have hend := hpre.2.2.2.2.1
  have hle : sz * (i + 1) ≤ sz * xs.length := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at hle
  refine ⟨?_, fun j hj => ?_⟩
  · unfold NoWrap; rw [off, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact mine_slice hmap hpre (by omega)

/-! ## The entry -/

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 64 r

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 64 := by
  rw [g0, entryG_low (by decide)]; rfl

/-- The entry's regions. -/
theorem entry_regions {s : Shape} {d : MachineData} :
    ((entry s).envAt k (g0 m0) d).regions = [(rspOf m0 - BitVec.ofNat 64 64, 72)] := by
  show [(g0 m0 17, 72)] = _
  rw [g0_17]

/-- A byte of the frame, from 64 below the entry's RSP, is not outer memory. -/
theorem frame_not_out (hpre : Median3Pre rt S σ At sz xs v m0) (hS : 64 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 64 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : ¬Out σ S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rintro (h | h)
  · exact (frame_ok hpre hS h1 h2).2.2 h
  · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
    omega

/-- **At the entry.** -/
theorem entry_at (s : Shape) (hpre : Median3Pre rt S σ At sz xs v m0) (hS : 64 ≤ S) :
    At2 k m0 64 (Out σ S m0) NoH (entry s) (PE rt σ) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have ht : ∀ i < 72, (rspOf m0 - BitVec.ofNat 64 64 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 64 + i :=
    fun i hi => by rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
  refine At2.entry2 (fsz := 64) (rest := []) (labs := []) (lw := []) (ret := s.i1) (ro := [])
    (wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_) (fun w hw => by cases hw)
    (fun r b n hr i hi => ?_) ⟨hpre.2.2.2.2.2.2, hpre.1.2.1⟩
  · have hx' : x ∈ [(rspOf m0 - BitVec.ofNat 64 64, 72)] := by
      rw [← entry_regions (s := s) (k := k) (d := m0)]; exact hx
    rw [List.mem_singleton] at hx'
    subst hx'
    unfold NoWrap; rw [rsp_sub (by omega)]; omega
  · have hx' : x ∈ [(rspOf m0 - BitVec.ofNat 64 64, 72)] := by
      rw [← entry_regions (s := s) (k := k) (d := m0)]; exact hx
    rw [List.mem_singleton] at hx'
    subst hx'
    intro i hi
    exact (frame_ok hpre hS (by rw [ht i hi]; omega) (by rw [ht i hi]; omega)).2.1
  · show List.Pairwise _ ((entry s).envAt k (g0 m0) m0).regions
    rw [entry_regions]; exact List.pairwise_singleton _ _
  · have hr' : ((entry s).envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
    rw [entry_regions] at hr'
    match r, hr' with
    | 0, hr' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr').symm
      exact frame_not_out hpre hS (by rw [ht i hi]; omega) (by rw [ht i hi]; omega)
    | r + 1, hr' => cases hr'

/-! ## A call -/

/-- A callee's stack, entered 64 bytes below the entry's RSP with `S'` bytes, is the function's. -/
theorem callee_stack (hpre : Median3Pre rt S σ At sz xs v m0) (hS' : S' + 64 ≤ S)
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
theorem callee_scratch (hpre : Median3Pre rt S σ At sz xs v m0) (hS' : S' + 64 ≤ S)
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

omit [Host] in
/-- The live blocks stay mapped where the runtime's own bytes are off the kept memory (`KeptRel`). -/
theorem liveApart_rt {σ : RtState} {d d' : DataMem} (h : LiveApart σ d)
    (hk : KeptRel (rtRel σ.own) d d') : LiveApart σ d' :=
  ⟨h.1, h.2.1, fun b hb => ⟨fun i hi => hk.getRt (h.1 b hb i hi) ((h.2.2 b hb).1 i hi), (h.2.2 b hb).2⟩⟩

/-- **A callee's runtime precondition**, entered 64 bytes below the entry's RSP. -/
theorem callee_rtPre (hpre : Median3Pre rt S σ At sz xs v m0) (hS' : S' + 64 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64)
    (hk : KeptRel (rtRel σ.own) m0.dmem d.dmem)
    (hkeep : Keeps σ S m0 d.dmem) (hinv : rt.Inv σ d.dmem) : RtPre rt S' σ d := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h64 := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  refine ⟨⟨by rw [hd, h64]; omega, by rw [hd, h64]; omega, fun i hi => ?_⟩, hinv,
    liveApart_rt hpre.1.2.2.1 hk, fun a ha => hpre.1.2.2.2.1 a (callee_stack hpre hS' hd ha),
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
theorem callee_regions (hpre : Median3Pre rt S σ At sz xs v m0) (hS' : S' + 64 ≤ S)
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
slice as at the entry. -/
theorem callee_pre (hloc : Local At sz) (hmap : ElemMapped At sz)
    (hpre : Median3Pre rt S σ At sz xs v m0) (hS' : S' + 64 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64)
    (hk0 : KeptRel (rtRel σ.own) m0.dmem d.dmem)
    (hkeep : Keeps σ S m0 d.dmem) (hinv : rt.Inv σ d.dmem) (hdf : d.df = false)
    (hq : 1 ≤ (reg d .rcx).toNat)
    (hruns : ∀ p ∈ [reg d .rdi, reg d .rsi, reg d .rdx], RunAt sz v xs.length (reg d .rcx).toNat p) :
    Median3Pre rt S' σ At sz xs v d :=
  ⟨callee_rtPre hpre hS' hd hk0 hkeep hinv, src_of hloc hmap hpre hkeep, hq, hruns, hpre.2.2.2.2.1,
    callee_regions hpre hS' hd hpre.2.2.2.2.2.1, hdf⟩

/-- **What a call does**: a `CallEff` over a cut whose one region is the frame. -/
theorem call_eff (hpre : Median3Pre rt S σ At sz xs v m0) (hS : 64 ≤ S) (hS' : S' + 64 ≤ S)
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

end ProverAsm.Bus.X64.Sort.Median3K
