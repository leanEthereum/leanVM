module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.WalksI
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.WalksS
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sorts
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.Sem
public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.ScratchSort.Facts

/-!
# `quicksort`: the memory it reads and writes

`quicksort` writes its frame (the 128 bytes below the return address), `v` and the scratch (`VS`).
Its outer memory (`Out`) is the runtime's, the stack below the frame, `v` and the scratch: the
callees write the last two. Every byte of `sizes`, the closure, the captured `sizes`' pointer and
length, the stack argument and the GOT slot (`Mine`) is at every cut as at the entry (`keeps_at`).

A cut's born regions lie in `v` or the scratch (`BornVS`, a fact every cut carries): a walk writes
the frame and those (`writable`), so the runtime's memory and the function's own bytes stay
(`inv_leaf`, `keeps_leaf`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

/-- `v`'s and the scratch's bytes, as the entry has them. -/
abbrev VS (m0 : MachineData) (a : BitVec 64) : Prop := ScratchSort.VS m0 a

/-- The function's outer memory: the runtime's, the stack below the frame, `v` and the scratch. -/
abbrev Out (σ : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  ScratchSort.Out 128 σ S m0 a

/-- The heap part of the frame: `v` and the scratch, which the walks write. -/
abbrev Hv (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop := ScratchSort.Hv m0

/-- A byte the function only reads. -/
abbrev Mine (σ : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop := ScratchSort.Mine σ S m0 a

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 128 (gotLabs syms)

/-- A cut whose frame is its first region, 136 bytes, and whose dirty ranges are the frame's 128 bytes
below the return address. -/
abbrev FrameCut (c : Cut2) : Prop := ScratchSort.FrameCut 128 c

/-- A byte of the frame below the return address. -/
abbrev FrameByte (m0 : MachineData) (a : BitVec 64) : Prop := ScratchSort.FrameByte 128 m0 a

/-- A cut's born regions lie in `v` or the scratch. -/
abbrev BornVS (m0 : MachineData) (c : Cut2) (g : Nat → BitVec 64) : Prop := ScratchSort.BornVS m0 c g

/-- The regions of `quicksort`'s precondition that it only reads: `sizes`, the closure, the captured
`sizes`' pointer and length, the stack argument. -/
def rsMine (sizes : List Nat) (sp e c : BitVec 64) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(sp, 8 * sizes.length), (e, 8), (c, 16), (rspOf m0 + 8#64, 8)]

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat} {e c sp : BitVec 64}
  {rel : Option (BitVec 64 → Prop)}
  {m0 : MachineData} {k : Nat}

/-- The entry state, unpacked. -/
theorem pre_parts (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) :
    RtPre rt S σ m0 ∧ UsizesAt m0.dmem (reg m0 .rdi) xs ∧ (reg m0 .rsi).toNat = xs.length ∧
      (∀ x ∈ xs, x < sizes.length) ∧ xs.Nodup ∧ Mapped m0.dmem (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) ∧
      xs.length ≤ (reg m0 .rcx).toNat ∧ 48 ≤ (reg m0 .rcx).toNat ∧ (reg m0 .r8).toNat % 2 ^ 32 ≤ L ∧
      UsizeAt m0.dmem (rspOf m0 + 8#64) e.toNat ∧ ClosAt m0.dmem e c sp sizes ∧
      AncAt m0.dmem (reg m0 .r9) sizes xs ∧
      Regions σ m0 S ((reg m0 .rdi, 8 * xs.length) :: (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) ::
        (rsMine sizes sp e c m0 ++ ancRegion (reg m0 .r9))) ∧ m0.df = false :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _⟩ := hpre
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- **`quicksort`'s precondition as a sort with a scratch**: the ranges it only reads are `sizes`,
the closure, the captured `sizes`' pointer and length, the stack argument and the ancestor pivot. -/
theorem pre_base (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) :
    ScratchSort.Base rt S σ xs (rsMine sizes sp e c m0 ++ ancRegion (reg m0 .r9)) m0 := by
  obtain ⟨hrt, hv, hn, -, -, hms, -, -, -, hsa, ⟨he, hcs, hcl, hsz⟩, hanc, hreg, hdf, hend⟩ := hpre
  refine ⟨hrt, hv, hn, hms, fun x hx => ?_, hreg, hdf, hend⟩
  rcases List.mem_append.mp hx with hx | hx
  · simp only [rsMine, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact StackOffsets.usizes_mapped hsz
    · exact fun j hj => by rw [ProverAsm.Bus.X64.bytes_of_usizeAt he j hj]; rfl
    · intro j hj
      rcases Nat.lt_or_ge j 8 with h | h
      · rw [ProverAsm.Bus.X64.bytes_of_usizeAt hcs j h]; rfl
      · have := ProverAsm.Bus.X64.bytes_of_usizeAt hcl (j - 8) (by omega)
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega] at this
        rw [this]; rfl
    · exact fun j hj => by rw [ProverAsm.Bus.X64.bytes_of_usizeAt hsa j hj]; rfl
  · unfold ancRegion at hx
    split at hx
    · cases hx
    · rcases hanc with h | ⟨p, hp, -⟩
      · contradiction
      · simp only [List.mem_singleton] at hx
        subst hx
        exact fun j hj => by rw [ProverAsm.Bus.X64.bytes_of_usizeAt hp j hj]; rfl

/-- `memcpy`'s GOT slot, the runtime's (`RtPre`'s `GotSlots`): apart from the stack, not the
runtime's. -/
theorem pre_got (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) :
    GotAt m0 S (((reg m0 .rdi, 8 * xs.length) :: (reg m0 .rdx, 8 * (reg m0 .rcx).toNat) ::
        (rsMine sizes sp e c m0 ++ ancRegion (reg m0 .r9))).filter fun r => 0 < r.2) syms ∧
      ∀ l ∈ syms, ∀ i < 8, ¬σ.own (off (gotAddr l) i) :=
  (pre_base hpre).got (by decide)

/-- `v`'s end, below `2^64`. -/
theorem v_end (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) :
    (reg m0 .rdi).toNat + 8 * xs.length < 2 ^ 64 :=
  (pre_base hpre).v_end

/-- The stack's bounds at the entry. -/
theorem stack_facts (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  (pre_base hpre).stack

/-- A byte from 128 below the entry's RSP to its return address: on the stack, data memory, not the
runtime's. -/
theorem frame_ok (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 128 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a ∧ (m0.dmem.get? a).isSome ∧ ¬σ.own a :=
  (pre_base hpre).frame_ok hS h1 h2

/-- `v`: off the stack, none of its bytes the runtime's. -/
theorem v_region (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) :
    OffStack m0 S (reg m0 .rdi) (8 * (reg m0 .rsi).toNat) ∧
      ∀ i < 8 * (reg m0 .rsi).toNat, ¬σ.own (off (reg m0 .rdi) i) :=
  (pre_base hpre).v_region

/-- The scratch: off the stack, none of its bytes the runtime's. -/
theorem s_region (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) :
    OffStack m0 S (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) ∧
      ∀ i < 8 * (reg m0 .rcx).toNat, ¬σ.own (off (reg m0 .rdx) i) :=
  (pre_base hpre).s_region

/-- A byte of `v` or the scratch: off the stack, not the runtime's. -/
theorem VS.ok (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {a : BitVec 64} (h : VS m0 a) :
    ¬σ.own a ∧ ¬scratchRet m0 S a ∧ ¬InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 128) a :=
  ScratchSort.VS.ok (pre_base hpre) h

/-- **The function's own bytes**: `sizes`, the closure, the captured pointer and length, the stack
argument. -/
theorem mine_pre (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {x : BitVec 64 × Nat}
    (hx : x ∈ rsMine sizes sp e c m0) {i : Nat} (hi : i < x.2) :
    Mine σ S m0 (x.1 + BitVec.ofNat 64 i) :=
  (pre_base hpre).mine (List.mem_append_left _ hx) hi

/-- **The runtime's GOT slots are the function's own.** -/
theorem got_mine (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {l : Label} (hl : l ∈ runtimeSyms)
    {i : Nat} (hi : i < 8) : Mine σ S m0 (gotAddr l + BitVec.ofNat 64 i) :=
  (pre_base hpre).got_mine hl hi

theorem Mine.not_out (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {a : BitVec 64}
    (h : Mine σ S m0 a) : ¬Out σ S m0 a :=
  ScratchSort.Mine.not_out (pre_base hpre) h

/-- A byte of the frame is not outer memory. -/
theorem frame_not_out (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S)
    {a : BitVec 64} (h1 : (rspOf m0).toNat - 128 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    ¬Out σ S m0 a :=
  (pre_base hpre).frame_not_out hS h1 h2

/-- A byte of a range off the stack, none the runtime's, apart from `v` and the scratch, that is data
memory: the function's own. -/
theorem mine_of (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {b : BitVec 64} {n i : Nat}
    (hoff : OffStack m0 S b n) (hown : ∀ i < n, ¬σ.own (off b i)) (hm : Mapped m0.dmem b n)
    (hv : Apart b n (reg m0 .rdi) (8 * (reg m0 .rsi).toNat))
    (hs : Apart b n (reg m0 .rdx) (8 * (reg m0 .rcx).toNat)) (hi : i < n) :
    Mine σ S m0 (b + BitVec.ofNat 64 i) :=
  (pre_base hpre).mine_of hoff hown hm hv hs hi

/-! ## The frame and the dirty bytes -/

export ScratchSort (base17 frame_region)

/-- A dirty byte of a cut: in the frame below the return address. -/
theorem dirty_frame {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) H c P g st rel) (hc : FrameCut c) {d : MachineData} {a : BitVec 64}
    (h : InLim (c.envAt k g d) [(0, 0, 128)] a) : FrameByte m0 a :=
  ScratchSort.dirty_frame hA hc h

/-- **A byte a walk from a cut may write**: in the frame or in `v` or the scratch. -/
theorem writable_cases {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) H c P g st rel) (hc : FrameCut c) (hb : BornVS m0 c g)
    {a : BitVec 64} (h : InLim (c.envAt k g st.data) (writable c) a) :
    FrameByte m0 a ∨ VS m0 a :=
  ScratchSort.writable_cases hA hc hb h

/-- A byte of the frame below the return address: on the stack, data memory, not the runtime's,
not outer memory. -/
theorem FrameByte.ok (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {a : BitVec 64}
    (h : FrameByte m0 a) :
    scratchRet m0 S a ∧ (m0.dmem.get? a).isSome ∧ ¬σ.own a ∧ ¬Out σ S m0 a :=
  ScratchSort.FrameByte.ok (pre_base hpre) hS h

/-- **The runtime's invariant across a leaf** that writes where it may. -/
theorem inv_leaf (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) H A P g st rel) (hc : FrameCut A) (hb : BornVS m0 A g)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy (writable A) = true)
    (hinv : rt.Inv σ st.data.dmem) : rt.Inv σ st'.data.dmem :=
  ScratchSort.inv_leaf (pre_base hpre) hS hA hc hb hm hw hinv

/-- Memory that holds the function's own bytes as at the entry. -/
abbrev Keeps (σ : RtState) (S : Nat) (m0 : MachineData) (d : DataMem) : Prop := ScratchSort.Keeps σ S m0 d

/-- **The function's own bytes are as at the entry** at a cut. -/
theorem keeps_at (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) B P g st rel) (hc : FrameCut B) :
    Keeps σ S m0 st.data.dmem :=
  ScratchSort.keeps_at (pre_base hpre) hS hA hc

/-- **The function's own bytes are as at the entry** after a leaf that writes where it may. -/
theorem keeps_leaf (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A P g st rel) (hc : FrameCut A)
    (hb : BornVS m0 A g) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy (writable A) = true) : Keeps σ S m0 st'.data.dmem :=
  ScratchSort.keeps_leaf (pre_base hpre) hS hA hc hb hm hw

/-- **`sizes`**, where the function's own bytes are kept. -/
theorem sizes_of (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {d : DataMem}
    (hk : Keeps σ S m0 d) : UsizesAt d sp sizes :=
  StackOffsets.UsizesAt.of_eq (pre_parts hpre).2.2.2.2.2.2.2.2.2.2.1.2.2.2 fun i hi =>
    hk _ (mine_pre hpre (x := (sp, 8 * sizes.length)) (by simp [rsMine]) hi)

/-- **The closure**, where the function's own bytes are kept. -/
theorem clos_of (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {d : DataMem}
    (hk : Keeps σ S m0 d) : ClosAt d e c sp sizes := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨he, hcs, hcl, -⟩, -⟩ := pre_parts hpre
  have hk' := fun (x : BitVec 64 × Nat) (hx : x ∈ rsMine sizes sp e c m0) i (hi : i < x.2) =>
    hk _ (mine_pre hpre hx hi)
  refine ⟨ProverAsm.Bus.X64.UsizeAt.of_eq he fun i hi => hk' (e, 8) (by simp [rsMine]) i hi,
    ProverAsm.Bus.X64.UsizeAt.of_eq hcs fun i hi => hk' (c, 16) (by simp [rsMine]) i (by omega),
    ProverAsm.Bus.X64.UsizeAt.of_eq hcl fun i hi => ?_, sizes_of hpre hk⟩
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hk' (c, 16) (by simp [rsMine]) (8 + i) (by omega)

/-- **The stack argument**, where the function's own bytes are kept. -/
theorem stackArg_of (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {d : DataMem}
    (hk : Keeps σ S m0 d) : UsizeAt d (rspOf m0 + 8#64) e.toNat :=
  ProverAsm.Bus.X64.UsizeAt.of_eq (pre_parts hpre).2.2.2.2.2.2.2.2.2.1 fun i hi =>
    hk _ (mine_pre hpre (x := (rspOf m0 + 8#64, 8)) (by simp [rsMine]) hi)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
