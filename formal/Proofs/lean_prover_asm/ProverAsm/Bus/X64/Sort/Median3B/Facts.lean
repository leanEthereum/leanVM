module

public import ProverAsm.Bus.X64.Sort.Median3B.Cuts
public import ProverAsm.Bus.X64.Sort.Kit
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# `median3_rec<&LeafBlock>`: its contract, the memory it reads

`Median3BSpec`: from three runs of `n ≥ 1` pointers of the slice `ps` at `v`, each block's `offset` `key p` at `p + 32`
(`KeysAt`), `median3_rec` returns the address of a word of the slice, memory as it was but for the stack.

`median3_rec` writes only its frame (the 64 bytes below the return address, the callee's return slot included), and
its calls only the stack below it and the runtime's memory (`Out`): every byte of the slice and of the blocks'
`offset`s (`Mine`) is at every cut as at the entry (`keeps_at`).
-/

namespace ProverAsm.Bus.X64.Sort.Median3B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## The contract -/

/-- `median3_rec<&LeafBlock, _>` for `build_leaves`' `group.sort_by_key(|b| b.offset)`. -/
def median3Label : Label :=
  "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared5pivot11median3_recRNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf9LeafBlockNCINvMNtCsgFX3jaOk65H_5alloc5sliceSB14_11sort_by_keyjNCNCNvB17_12build_leavess3_0s_0E0EB19_"

/-- The `offset` of the `LeafBlock` at each pointer `p` of `ps`, at `p + 32`, is `key p`; its 8 bytes off the stack,
none of the runtime's and apart from the slice at `v`. `OffsetsAt` without the pointers' order. -/
def KeysAt [Kraken.Labels] (σ : RtState) (S : Nat) (m : MachineData) (v : BitVec 64) (ps : List Nat)
    (key : Nat → Nat) : Prop :=
  ∀ p ∈ ps, UsizeAt m.dmem (off (BitVec.ofNat 64 p) 32) (key p) ∧
    Regions σ m S [(v, 8 * ps.length), (off (BitVec.ofNat 64 p) 32, 8)]

/-- A run's start: `n` words of the `len` at `v` from it. -/
def RunAt (v : BitVec 64) (len n : Nat) (p : BitVec 64) : Prop := ∃ i, i + n ≤ len ∧ p = off v (8 * i)

/-- A word of the `len` words at `v`. -/
abbrev Elem (v : BitVec 64) (len : Nat) (p : BitVec 64) : Prop := RunAt v len 1 p

/-- `median3_rec`'s entry: the three runs' starts in RDI, RSI, RDX, each of `n` (RCX) `≥ 1` pointers of the slice `ps`
at `v`; the blocks' `offset`s; the slice off the stack, none of it the runtime's. -/
def Median3BPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (v : BitVec 64) (ps : List Nat)
    (key : Nat → Nat) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ ElemsAt UsizeAt 8 m.dmem v ps ∧ KeysAt σ S m v ps key ∧ 1 ≤ (reg m .rcx).toNat ∧
    (∀ p ∈ [reg m .rdi, reg m .rsi, reg m .rdx], RunAt v ps.length (reg m .rcx).toNat p) ∧
    Regions σ m S [(v, 8 * ps.length)] ∧ m.df = false

/-- `median3_rec`'s return: memory as it was but for the stack, RAX the address of a word of the slice. -/
def Median3BPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (v : BitVec 64) (ps : List Nat)
    (m m' : MachineData) : Prop :=
  RtPost rt S σ σ (fun _ ↦ False) m m' ∧ Elem v ps.length (reg m' .rax) ∧ m'.df = false

/-- **`median3_rec<&LeafBlock>`'s contract.** -/
def Median3BSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ v ps key, SpecOrStop (Kraken.label! median3Label) (Median3BPre rt S σ v ps key) (Median3BPost rt S σ v ps)

/-- **`median3_rec<&LeafBlock>`'s contract for runs shorter than `N`**: the induction `median3_spec` makes. -/
def Median3BSpecLt [Host] (rt : Runtime) (S N : Nat) : Prop :=
  ∀ σ v ps key, SpecOrStop (Kraken.label! median3Label)
    (fun m => Median3BPre rt S σ v ps key m ∧ (reg m .rcx).toNat < N) (Median3BPost rt S σ v ps)

/-! ## The memory -/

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

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {v : BitVec 64} {ps : List Nat} {key : Nat → Nat}
  {m0 : MachineData} {k : Nat}

/-- The stack's bounds at the entry. -/
theorem stack_facts (hpre : Median3BPre rt S σ v ps key m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hpre.1.1.1, hpre.1.1.2.1⟩

/-- A byte from 64 below the entry's RSP to its return address: on the stack, data memory, not the runtime's. -/
theorem frame_ok (hpre : Median3BPre rt S σ v ps key m0) (hS : 64 ≤ S) {a : BitVec 64}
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

/-- A byte of a range off the stack, none the runtime's, that is data memory: the function's own. -/
theorem mine_of (hpre : Median3BPre rt S σ v ps key m0) {b : BitVec 64} {n i : Nat}
    (hoff : OffStack m0 S b n) (hown : ∀ i < n, ¬σ.own (off b i)) (hm : Mapped m0.dmem b n)
    (hi : i < n) : Mine σ S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine ⟨hm i hi, hown i hi, fun hs => ?_⟩
  obtain ⟨hnw, hap⟩ := hoff
  unfold scratchRet at hs
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
    toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega)] at hs
  unfold Apart at hap
  rw [rsp_sub hS0] at hap
  unfold NoWrap at hnw
  omega

/-- **The slice's bytes** are the function's own. -/
theorem mine_slice (hpre : Median3BPre rt S σ v ps key m0) {i : Nat} (hi : i < 8 * ps.length) :
    Mine σ S m0 (v + BitVec.ofNat 64 i) := by
  obtain ⟨hoff, hown, -⟩ := hpre.2.2.2.2.2.1.1 _ List.mem_cons_self
  refine mine_of hpre hoff hown (fun j hj => ?_) hi
  have hb := bytes_of_usizeAt (hpre.2.1 (j / 8) (by omega)) (j % 8) (by omega)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (j / 8) + j % 8 = j by omega] at hb
  rw [hb]; rfl

/-- **A block's `offset`'s bytes** are the function's own. -/
theorem mine_key (hpre : Median3BPre rt S σ v ps key m0) {p : Nat} (hp : p ∈ ps) {i : Nat} (hi : i < 8) :
    Mine σ S m0 (off (BitVec.ofNat 64 p) 32 + BitVec.ofNat 64 i) := by
  obtain ⟨hu, hreg, -⟩ := hpre.2.2.1 p hp
  obtain ⟨hoff, hown, -⟩ := hreg (off (BitVec.ofNat 64 p) 32, 8) (by simp)
  exact mine_of hpre hoff hown (fun j hj => by rw [bytes_of_usizeAt hu j hj]; rfl) hi

omit [Host] in
theorem Mine.not_unm {a : BitVec 64} (h : Mine σ S m0 a) : ¬Unm m0 a := fun hu => by
  have := h.1; unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at this; cases this

theorem Mine.not_out (hpre : Median3BPre rt S σ v ps key m0) {a : BitVec 64} (h : Mine σ S m0 a) :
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
    (hc : c.rs[0]? = some (17, 72)) {b : BitVec 64} {sz : Nat} {d : MachineData}
    (hb : (c.envAt k g d).regions[0]? = some (b, sz)) {lo hi : Nat} (hhi : hi ≤ 72) {a : BitVec 64}
    (h1 : b.toNat + lo ≤ a.toNat) (h2 : a.toNat < b.toNat + hi) :
    (rspOf m0).toNat - 64 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  have hb' : (c.regions g)[0]? = some (g 17, 72) := by rw [Cut.regions_get, hc]; rfl
  have : (b, sz) = (g 17, 72) := Option.some.inj (hb.symm.trans hb')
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
theorem keeps_at (hpre : Median3BPre rt S σ v ps key m0) (hS : 64 ≤ S) {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 64 (Out σ S m0) NoH B P g st (rtRel σ.own)) (hc : FrameCut B) : Keeps σ S m0 st.data.dmem :=
  fun a ha => hA.frame a fun h => by
    rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h | h | h
    · obtain rfl := hc.2 q hq
      obtain ⟨h3, h4⟩ := frame_region hA hc.1 hb (by decide) h1 h2
      exact ha.2.2 (frame_ok hpre hS h3 h4).1
    · exact h
    · exact ha.not_out hpre h
    · exact ha.not_unm h

/-- **The function's own bytes are as at the entry** after a leaf from such a cut that writes the frame only. -/
theorem keeps_leaf (hpre : Median3BPre rt S σ v ps key m0) (hS : 64 ≤ S) {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 64 (Out σ S m0) NoH B P g st (rtRel σ.own)) (hc : FrameCut B)
    (hm : Match (B.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 0, 64)] = true) :
    Keeps σ S m0 st'.data.dmem := fun a ha =>
  (hm.sameOutside_within hA.wf hw a fun ⟨q, hq, b, sz, hb, h1, h2⟩ => by
    simp only [List.mem_singleton] at hq; subst hq
    obtain ⟨h3, h4⟩ := frame_region hA hc.1 hb (by decide) h1 h2
    exact ha.2.2 (frame_ok hpre hS h3 h4).1).trans (keeps_at hpre hS hA hc a ha)

/-- **The slice**, where the function's own bytes are kept. -/
theorem src_of (hpre : Median3BPre rt S σ v ps key m0) {d : DataMem} (hk : Keeps σ S m0 d) :
    ElemsAt UsizeAt 8 d v ps :=
  ElemsAt.of_eq usizeAt_local hpre.2.1 fun _ hi => hk _ (mine_slice hpre hi)

/-- **The blocks' `offset`s**, where the function's own bytes are kept. -/
theorem key_of (hpre : Median3BPre rt S σ v ps key m0) {d : DataMem} (hk : Keeps σ S m0 d) {p : Nat}
    (hp : p ∈ ps) : UsizeAt d (off (BitVec.ofNat 64 p) 32) (key p) :=
  UsizeAt.of_eq (hpre.2.2.1 p hp).1 fun _ hi => hk _ (mine_key hpre hp hi)

/-- **The runtime's invariant across a leaf** that writes the frame only. -/
theorem inv_leaf (hpre : Median3BPre rt S σ v ps key m0) (hS : 64 ≤ S) {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 64 (Out σ S m0) NoH B P g st (rtRel σ.own)) (hc : B.rs[0]? = some (17, 72))
    (hm : Match (B.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 0, 64)] = true)
    (hinv : rt.Inv σ st.data.dmem) : rt.Inv σ st'.data.dmem :=
  rt.inv_frame σ _ _ hinv fun a ho => hm.sameOutside_within hA.wf hw a fun ⟨q, hq, b, sz, hb, h1, h2⟩ => by
    simp only [List.mem_singleton] at hq; subst hq
    obtain ⟨h3, h4⟩ := frame_region hA hc hb (by decide) h1 h2
    exact (frame_ok hpre hS h3 h4).2.2 ho

/-- **A word of the slice**: its 8 bytes the function's own, not wrapping. -/
theorem elem_mine (hpre : Median3BPre rt S σ v ps key m0) {p : BitVec 64} (h : Elem v ps.length p) :
    NoWrap p 8 ∧ ∀ j < 8, Mine σ S m0 (p + BitVec.ofNat 64 j) := by
  obtain ⟨i, hi, rfl⟩ := h
  have hnw : NoWrap v (8 * ps.length) := (hpre.2.2.2.2.2.1.1 _ List.mem_cons_self).1.1
  unfold NoWrap at hnw
  refine ⟨?_, fun j hj => ?_⟩
  · unfold NoWrap; rw [off, toNat_add_ofNat _ _ (by omega)]; omega
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact mine_slice hpre (by omega)

/-- **A block's `offset`**: its 8 bytes the function's own, not wrapping. -/
theorem key_mine (hpre : Median3BPre rt S σ v ps key m0) {p : Nat} (hp : p ∈ ps) :
    NoWrap (off (BitVec.ofNat 64 p) 32) 8 ∧ ∀ j < 8, Mine σ S m0 (off (BitVec.ofNat 64 p) 32 + BitVec.ofNat 64 j) :=
  ⟨(((hpre.2.2.1 p hp).2.1 (off (BitVec.ofNat 64 p) 32, 8) (by simp)).1).1, fun _ hj => mine_key hpre hp hj⟩

/-- A word of the slice, read from a region at it: a pointer of `ps`. -/
theorem load_elem (hpre : Median3BPre rt S σ v ps key m0) {env : Env} {r : Nat}
    {p : BitVec 64} (hp : Elem v ps.length p) (hr : env.regions[r]? = some (p, 8)) (hk : Keeps σ S m0 env.mem0) :
    ∃ i < ps.length, env.load r 0 8 = BitVec.ofNat 64 (ps.getD i 0) := by
  obtain ⟨i, hi, rfl⟩ := hp
  refine ⟨i, by omega, Coarsen.load_usize hr ?_⟩
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact src_of hpre hk i (by omega)

end

end

end ProverAsm.Bus.X64.Sort.Median3B
