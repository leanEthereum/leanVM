module

public import Elf.X64.Sym.Cfg.Got
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverAsm.Bus.X64.LayoutTables.Contract
public import ProverAsm.Contract.Prove.LayoutHeld
public import ProverAsm.Runtime.X64.AllocStop
import ProverAsm.Heavy

/-!
# `layout_of`'s body: the heap and the runtime between its calls

`Held bx pad P σ d`: what the body keeps of memory and of the runtime from its entry `m0` to the state `d`. The live
blocks are those of the entry, the blocks `pad` that the code writes at the moment, and the blocks `bx`, of which `P`
says what they hold. `P` holds in every memory that agrees with `d` on `bx`, so it stays true while the code writes
elsewhere.

- `Held.leaf`: across the body's own writes;
- `Held.call`: across a call (`Eff`: what a callee did);
- `Held.rtPre`: the runtime's precondition at a call.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Body

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables (SwapLive)
open ProverX64V3Clmul.Runtime (inRange_iff)
open ProverAsm.Runtime (range_offset)
open ProverX64V3Clmul.KeccakGkr (Frame scratch_iff scratchRet_iff inRange_num toNat_sub_of_le stackOk_mapped)

set_option linter.unusedSectionVars false

@[expose] public section

/-- A heap block: its address and its bytes. -/
abbrev Blk := BitVec 64 × Nat

/-- The frame below the return address: six pushes, the body's 856 bytes and the callees' return slot. -/
abbrev fsz : Nat := 912

/-- The frame's base. -/
def base (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 fsz

/-- A byte that the runtime may hand out in the call: its own at the entry, or no data memory then. -/
def Src (σ0 : RtState) (m0 : MachineData) (a : BitVec 64) : Prop := σ0.own a ∨ (m0.dmem.get? a).isNone

/-- A byte of the frame or of the result. -/
def Mine (m0 : MachineData) (a : BitVec 64) : Prop := InRange (base m0) fsz a ∨ InRange (reg m0 .rdi) 208 a

/-- What the body may write of its caller's memory. -/
def Wr (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop := scratch m0 S a ∨ InRange (reg m0 .rdi) 208 a

section
variable [Kraken.Labels]

/-- **The body's entry**: the contract's precondition, and a stack that holds the frame. -/
structure Ctx (rt : Runtime) (S : Nat) (σ0 : RtState) (lb lm : Nat) (rows : Vector Nat 6) (m0 : MachineData) :
    Prop where
  pre : LayoutOfImagePre rt S σ0 lb lm rows m0
  hS : fsz ≤ S

/-- **The state between the body's calls**, in `d`, the runtime at `σ`. -/
structure Held (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (bx pad : List Blk) (P : DataMem → Prop)
    (σ : RtState) (d : MachineData) : Prop where
  df : d.df = false
  hole : HoleKept m0 d
  frame : Frame rt σ0 σ (Wr S m0) (fun _ ↦ False) m0 d
  live : σ.live.Perm (bx ++ pad ++ σ0.live)
  new : ∀ b ∈ bx ++ pad, ∀ a, InRange b.1 b.2 a → Src σ0 m0 a
  box : ∀ d' : DataMem, (∀ a, InRegions bx a → d'.get? a = d.dmem.get? a) → P d'

/-- **What a callee did** from `m1` to `d2`, `Sc` its stack: the runtime from `σ` to `σ2`; it wrote `W` of the caller's
memory, took the blocks `gone`, and the blocks `came` are there in their place. -/
structure Eff (rt : Runtime) (Sc : Nat) (σ σ2 : RtState) (W : BitVec 64 → Prop) (gone came : List Blk)
    (m1 d2 : MachineData) : Prop where
  frame : Frame rt σ σ2 (fun a ↦ scratch m1 Sc a ∨ W a) (InRegions gone) m1 d2
  saved : ∀ r, calleeSaved r = true → d2.regs.get64 r = m1.regs.get64 r
  df : d2.df = false
  hole : HoleKept m1 d2
  live : SwapLive σ σ2 gone came
  new : ∀ b ∈ came, ∀ a, InRange b.1 b.2 a → σ.own a ∨ (m1.dmem.get? a).isNone ∨ InRegions gone a

end

end

public section

/-! ## Ranges and lists -/

theorem inRegions_append {l l' : List Blk} {a : BitVec 64} :
    InRegions (l ++ l') a ↔ InRegions l a ∨ InRegions l' a := by
  unfold InRegions
  simp only [List.mem_append]
  constructor
  · rintro ⟨b, h | h, hb⟩
    · exact .inl ⟨b, h, hb⟩
    · exact .inr ⟨b, h, hb⟩
  · rintro (⟨b, h, hb⟩ | ⟨b, h, hb⟩)
    · exact ⟨b, .inl h, hb⟩
    · exact ⟨b, .inr h, hb⟩

theorem inRegions_perm {l l' : List Blk} (h : l.Perm l') {a : BitVec 64} : InRegions l a ↔ InRegions l' a :=
  ⟨fun ⟨b, hb, ha⟩ ↦ ⟨b, h.mem_iff.mp hb, ha⟩, fun ⟨b, hb, ha⟩ ↦ ⟨b, h.mem_iff.mpr hb, ha⟩⟩

theorem inRegions_nil {a : BitVec 64} : ¬ InRegions [] a := fun ⟨_, h, _⟩ ↦ nomatch h

theorem inRegions_one {b : Blk} {a : BitVec 64} : InRegions [b] a ↔ InRange b.1 b.2 a :=
  ⟨fun ⟨_, h, ha⟩ ↦ List.mem_singleton.mp h ▸ ha, fun h ↦ ⟨b, List.mem_singleton_self b, h⟩⟩

theorem apart_no_byte {b b' : Blk} (hw : NoWrap b.1 b.2) (hw' : NoWrap b'.1 b'.2) (h : Apart b.1 b.2 b'.1 b'.2)
    {a : BitVec 64} (ha : InRange b.1 b.2 a) : ¬ InRange b'.1 b'.2 a := fun ha' ↦ by
  unfold NoWrap at hw hw'
  rw [inRange_iff hw] at ha
  rw [inRange_iff hw'] at ha'
  unfold Apart at h
  omega

theorem some_of_not_none {o : Option UInt8} (h : ¬ o.isNone = true) : o.isSome = true := by cases o <;> simp_all

variable [Kraken.Labels] {rt : Runtime} {S Sc lb lm : Nat} {σ0 σ σ2 : RtState} {rows : Vector Nat 6}
  {m0 d d' d2 : MachineData} {bx pad bx' pad' gone came rest : List Blk} {P P' : DataMem → Prop}
  {W : BitVec 64 → Prop}

/-- **The live blocks share no byte.** -/
theorem live_apart (h : LiveApart σ d.dmem) {l l' r : List Blk} (hp : σ.live.Perm (l ++ l' ++ r)) {a : BitVec 64}
    (ha : InRegions l a) : ¬ InRegions l' a := by
  obtain ⟨b, hb, hba⟩ := ha
  rintro ⟨b', hb', hba'⟩
  have hpw : (l ++ l' ++ r).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 :=
    (hp.pairwise_iff fun h ↦ by unfold Apart at h ⊢; omega).mp h.2.1
  have hap := (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).2.2 b hb b' hb'
  have hm : ∀ {c}, c ∈ l ∨ c ∈ l' → c ∈ σ.live := fun hc ↦
    hp.mem_iff.mpr (List.mem_append_left _ (List.mem_append.mpr hc))
  exact apart_no_byte (h.2.2 b (hm (.inl hb))).2.1 (h.2.2 b' (hm (.inr hb'))).2.1 hap hba hba'

/-! ## The entry's memory -/

theorem Ctx.rtPre (C : Ctx rt S σ0 lb lm rows m0) : RtPre rt S σ0 m0 := C.pre.1.1

theorem Ctx.stack (C : Ctx rt S σ0 lb lm rows m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧ fsz ≤ S ∧
      (base m0).toNat = (rspOf m0).toNat - fsz :=
  have h := C.hS
  ⟨C.rtPre.1.1, C.rtPre.1.2.1, h, toNat_sub_of_le (h.trans C.rtPre.1.1)⟩

/-- A byte of the call's stack: data memory, none that the runtime may hand out, none of its GOT slots. -/
theorem Ctx.stack_byte (C : Ctx rt S σ0 lb lm rows m0) {a : BitVec 64} (ha : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬ Src σ0 m0 a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a := by
  have hm := stackOk_mapped C.rtPre.1 ha
  refine ⟨hm, fun h ↦ h.elim (C.rtPre.2.2.2.1 a ha) fun h ↦ ?_, fun l hl i hi he ↦
    C.rtPre.2.2.2.2.2 l hl i hi (he ▸ ha)⟩
  exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm h

theorem Ctx.frame_scratch (C : Ctx rt S σ0 lb lm rows m0) {a : BitVec 64} (ha : InRange (base m0) fsz a) :
    scratch m0 S a := by
  obtain ⟨h1, h2, h3, h4⟩ := C.stack
  rw [inRange_num h4 (by omega)] at ha
  rw [scratch_iff h1]
  omega

theorem scratchRet_of_scratch {m : MachineData} {n : Nat} {a : BitVec 64} (h : scratch m n a) : scratchRet m n a := by
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

/-- A byte of the result. -/
theorem Ctx.res_byte (C : Ctx rt S σ0 lb lm rows m0) {a : BitVec 64} (ha : InRange (reg m0 .rdi) 208 a) :
    (m0.dmem.get? a).isSome ∧ ¬ Src σ0 m0 a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a := by
  obtain ⟨-, hmap, -, -, -, ⟨hr, -⟩, -⟩ := C.pre.1
  obtain ⟨-, ho, hg⟩ := hr _ List.mem_cons_self
  obtain ⟨i, hi, rfl⟩ := range_offset ha
  have hm := hmap i hi
  exact ⟨hm, fun h ↦ h.elim (ho i hi) fun h ↦ ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm h,
    fun l hl j hj he ↦ hg l hl j hj (he ▸ ha)⟩

theorem Ctx.mine (C : Ctx rt S σ0 lb lm rows m0) {a : BitVec 64} (ha : Mine m0 a) :
    (m0.dmem.get? a).isSome ∧ ¬ Src σ0 m0 a ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a) ∧
      Wr S m0 a := by
  rcases ha with ha | ha
  · have hs := C.frame_scratch ha
    obtain ⟨h1, h2, h3⟩ := C.stack_byte (scratchRet_of_scratch hs)
    exact ⟨h1, h2, h3, .inl hs⟩
  · obtain ⟨h1, h2, h3⟩ := C.res_byte ha
    exact ⟨h1, h2, h3, .inr ha⟩

/-! ## The state -/

/-- A byte that the runtime owns now is one that it may hand out. -/
theorem Held.own (H : Held rt S σ0 m0 bx pad P σ d) {a : BitVec 64} (h : σ.own a) : Src σ0 m0 a := by
  rcases H.frame.2.2.2.2.1 a h with h | h | h
  · exact .inl h
  · exact .inr h
  · exact h.elim

theorem Held.none_now (H : Held rt S σ0 m0 bx pad P σ d) {a : BitVec 64} (h : (d.dmem.get? a).isNone = true) :
    Src σ0 m0 a := (H.frame.none_at h).imp_left fun h ↦ h.elim id False.elim

/-- A byte that the runtime may not hand out stays data memory. -/
theorem Held.kept (H : Held rt S σ0 m0 bx pad P σ d) {a : BitVec 64} (h : ¬ Src σ0 m0 a) :
    (d.dmem.get? a).isSome = true := some_of_not_none fun hn ↦ h (H.none_now hn)

/-- **A byte outside what the body writes keeps the entry's value.** -/
theorem Held.same (H : Held rt S σ0 m0 bx pad P σ d) {a : BitVec 64} (h : ¬ Src σ0 m0 a) (hw : ¬ Wr S m0 a) :
    d.dmem.get? a = m0.dmem.get? a :=
  H.frame.2.2.2.1 a fun h' ↦ by
    rcases h' with h' | h' | h' | h'
    · exact h (.inl h')
    · exact hw h'
    · exact h'
    · exact h (.inr h')

theorem Held.apart (H : Held rt S σ0 m0 bx pad P σ d) : LiveApart σ d.dmem := H.frame.2.2.1

theorem Held.got (H : Held rt S σ0 m0 bx pad P σ d) : GotSlots σ d.dmem := H.frame.2.2.2.2.2.1

theorem Held.block (H : Held rt S σ0 m0 bx pad P σ d) {b : Blk} (hb : b ∈ bx ++ pad) : b ∈ σ.live :=
  H.live.mem_iff.mpr (List.mem_append_left _ hb)

/-- A byte of the body's blocks: data memory, not the runtime's, none of its GOT slots. -/
theorem Held.block_byte (H : Held rt S σ0 m0 bx pad P σ d) {a : BitVec 64} (ha : InRegions (bx ++ pad) a) :
    (d.dmem.get? a).isSome ∧ ¬ σ.own a ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a) ∧
      Src σ0 m0 a := by
  obtain ⟨b, hb, hba⟩ := ha
  have hl := H.block hb
  refine ⟨?_, ?_, fun l hl' i hi he ↦ H.got.2.1 b hl l hl' i hi (he ▸ hba), H.new b hb a hba⟩
  · obtain ⟨i, hi, rfl⟩ := range_offset hba
    exact (H.apart.2.2 b hl).1 i hi
  · obtain ⟨i, hi, rfl⟩ := range_offset hba
    exact H.apart.1 b hl i hi

/-- **The body's entry**: no block of its own. -/
theorem Ctx.held (C : Ctx rt S σ0 lb lm rows m0) (hP : ∀ d, P d) : Held rt S σ0 m0 [] [] P σ0 m0 :=
  ⟨C.pre.1.2.2.2.2.2.2.2.2.2.1, fun _ _ h ↦ h, .refl C.rtPre, .rfl, (fun _ h ↦ nomatch h), fun d _ ↦ hP d⟩

/-- **Across the body's own writes `W`**, in the frame, the result and the open blocks. -/
theorem Held.leaf (H : Held rt S σ0 m0 bx pad P σ d) (C : Ctx rt S σ0 lb lm rows m0)
    (hk : Kept d.dmem d'.dmem) (hw : SameOutside d.dmem d'.dmem W) (hdf : d'.df = d.df)
    (hW : ∀ a, W a → Mine m0 a ∨ InRegions pad a) : Held rt S σ0 m0 bx pad P σ d' := by
  have hb : ∀ a, W a → (d.dmem.get? a).isSome ∧ ¬ σ.own a ∧
      (∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a) ∧ (Wr S m0 a ∨ Src σ0 m0 a) ∧
      ¬ InRegions bx a := fun a ha ↦ by
    rcases hW a ha with h | h
    · obtain ⟨-, h2, h3, h4⟩ := C.mine h
      exact ⟨H.kept h2, fun ho ↦ h2 (H.own ho), h3, .inl h4, fun hx ↦
        h2 (H.block_byte (inRegions_append.mpr (.inl hx))).2.2.2⟩
    · obtain ⟨h1, h2, h3, h4⟩ := H.block_byte (inRegions_append.mpr (.inr h))
      exact ⟨h1, h2, h3, .inr h4, fun hx ↦ live_apart H.apart H.live hx h⟩
  have hf := H.frame.ext hk hw (fun p hp ↦ (hb p hp).2.1) fun l hl i hi h ↦ (hb _ h).2.2.1 l hl i hi rfl
  refine ⟨hdf.trans H.df, H.hole.trans (HoleKept.of_sameOutside hw fun a ha ↦ (hb a ha).1),
    ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1.mono fun a h ↦ ?_, hf.2.2.2.2⟩, H.live, H.new, fun d'' h ↦
      H.box d'' fun a ha ↦ (h a ha).trans (hw a fun hx ↦ (hb a hx).2.2.2.2 ha)⟩
  rcases h with h | (h | h) | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact (hb a h).2.2.2.1.elim (fun h ↦ .inr (.inl h)) fun h ↦ h.elim .inl fun h ↦ .inr (.inr (.inr h))
  · exact h.elim
  · exact .inr (.inr (.inr h))

/-- The blocks in another order, or moved between the boxes and the open blocks, with what the boxes then hold. -/
theorem Held.move (H : Held rt S σ0 m0 bx pad P σ d) (hp : (bx' ++ pad').Perm (bx ++ pad))
    (hP : ∀ d' : DataMem, (∀ a, InRegions bx' a → d'.get? a = d.dmem.get? a) → P' d') :
    Held rt S σ0 m0 bx' pad' P' σ d :=
  ⟨H.df, H.hole, H.frame, H.live.trans (hp.symm.append_right _), fun b hb ↦ H.new b (hp.mem_iff.mp hb), hP⟩

/-- A byte of the stack that a callee entered at the frame's base may use is one of the call's stack below the
frame. -/
theorem Ctx.callee_stack (C : Ctx rt S σ0 lb lm rows m0) (hr : rspOf d = base m0) (hSc : Sc + fsz ≤ S)
    {a : BitVec 64} (ha : scratchRet d Sc a) : scratchRet m0 S a := by
  obtain ⟨h1, h2, h3, h4⟩ := C.stack
  rw [scratchRet_iff (by rw [hr, h4]; omega) (by rw [hr, h4]; omega), hr, h4] at ha
  rw [scratchRet_iff h1 h2]
  omega

theorem Ctx.callee_out (C : Ctx rt S σ0 lb lm rows m0) (hr : rspOf d = base m0) (hSc : Sc + fsz ≤ S)
    {a : BitVec 64} (ha : scratch d Sc a) : InRange (rspOf m0 - BitVec.ofNat 64 S) (S - fsz) a := by
  obtain ⟨h1, h2, h3, h4⟩ := C.stack
  rw [scratch_iff (by rw [hr, h4]; omega), hr, h4] at ha
  rw [inRange_num (toNat_sub_of_le h1) (by omega)]
  omega

/-- **The runtime's precondition at a call**, RSP at the frame's base. -/
theorem Held.rtPre (H : Held rt S σ0 m0 bx pad P σ d) (C : Ctx rt S σ0 lb lm rows m0) (hr : rspOf d = base m0)
    (hSc : Sc + fsz ≤ S) : RtPre rt Sc σ d := by
  obtain ⟨h1, h2, h3, h4⟩ := C.stack
  have hin : ∀ {a}, scratchRet d Sc a → ¬ Src σ0 m0 a := fun ha ↦
    (C.stack_byte (C.callee_stack hr hSc ha)).2.1
  have hle : Sc ≤ (rspOf d).toNat := by rw [hr, h4]; omega
  refine ⟨⟨hle, by rw [hr, h4]; omega, fun i hi ↦ H.kept (hin ?_)⟩, H.frame.2.1, H.apart,
    fun p hp ho ↦ hin hp (H.own ho), H.got, fun l hl i hi hp ↦
      C.rtPre.2.2.2.2.2 l hl i hi (C.callee_stack hr hSc hp)⟩
  exact inRange_base hi

/-- **Across a call**: the blocks `rest` are neither among the ones that go nor among the new ones. -/
theorem Held.call {m1 : MachineData} (H : Held rt S σ0 m0 bx pad P σ m1) (C : Ctx rt S σ0 lb lm rows m0)
    (hr : rspOf m1 = base m0) (hSc : Sc + fsz ≤ S) (E : Eff rt Sc σ σ2 W gone came m1 d2)
    (hW : ∀ a, W a → Mine m0 a ∨ Src σ0 m0 a) (hp : (bx ++ pad).Perm (gone ++ rest))
    (hp' : (bx' ++ pad').Perm (came ++ rest))
    (hP : (∀ a, InRegions rest a → ¬ W a → d2.dmem.get? a = m1.dmem.get? a) →
      ∀ d' : DataMem, (∀ a, InRegions bx' a → d'.get? a = d2.dmem.get? a) → P' d') :
    Held rt S σ0 m0 bx' pad' P' σ2 d2 := by
  have htk : ∀ {a}, InRegions gone a → Src σ0 m0 a := fun h ↦
    (H.block_byte ((inRegions_perm hp).mpr (inRegions_append.mpr (.inl h)))).2.2.2
  have hf := H.frame.trans E.frame
  refine ⟨E.df, H.hole.trans E.hole, ⟨fun p hp' hm ↦ hf.1 p (fun h ↦ hp' ?_) hm, hf.2.1, hf.2.2.1,
    hf.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ ?_, hf.2.2.2.2.2⟩, ?_, fun b hb a ha ↦ ?_, hP fun a ha hwa ↦ ?_⟩
  · rcases h with h | h | h
    · exact .inl h
    · exact .inr h
    · exact (htk h).elim .inl fun h ↦ absurd h (ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm)
  · have hs : Src σ0 m0 a → σ0.own a ∨ Wr S m0 a ∨ False ∨ (m0.dmem.get? a).isNone = true := fun h ↦
      h.elim .inl fun h ↦ .inr (.inr (.inr h))
    rcases h with h | (h | h | h) | (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inl (.inl ?_))
      obtain ⟨h1, h2, h3, h4⟩ := C.stack
      rw [scratch_iff (by rw [hr, h4]; omega), hr, h4] at h
      rw [scratch_iff h1]
      omega
    · exact (hW a h).elim (fun h ↦ .inr (.inl (C.mine h).2.2.2)) hs
    · exact h.elim
    · exact hs (htk h)
    · exact .inr (.inr (.inr h))
  · rcases hf.2.2.2.2.1 a h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact h.elim
    · exact (htk h).imp_right .inl
  · obtain ⟨r0, h1, h2⟩ := E.live
    have h3 : (gone ++ (rest ++ σ0.live)).Perm (gone ++ r0) := by
      rw [← List.append_assoc]
      exact ((hp.symm.append_right _).trans H.live.symm).trans h1
    refine h2.trans (((List.perm_append_left_iff _).mp h3).symm.append_left came |>.trans ?_)
    rw [← List.append_assoc]
    exact hp'.symm.append_right _
  · rcases List.mem_append.mp (hp'.mem_iff.mp hb) with hb | hb
    · rcases E.new b hb a ha with h | h | h
      · exact H.own h
      · exact H.none_now h
      · exact htk h
    · exact H.new b (hp.mem_iff.mpr (List.mem_append_right _ hb)) a ha
  · obtain ⟨h1, h2, -, h4⟩ := H.block_byte ((inRegions_perm hp).mpr (inRegions_append.mpr (.inr ha)))
    refine E.frame.get_eq h2 (fun h ↦ h.elim (fun h ↦ ?_) hwa) (fun h ↦ ?_) h1
    · exact (C.stack_byte (C.callee_stack hr hSc (scratchRet_of_scratch h))).2.1 h4
    · exact live_apart H.apart (H.live.trans (hp.append_right _)) h ha

end

#guard_axioms Held.leaf
#guard_axioms Held.rtPre
#guard_axioms Held.call

end ProverAsm.Bus.X64.LayoutOf.Body
