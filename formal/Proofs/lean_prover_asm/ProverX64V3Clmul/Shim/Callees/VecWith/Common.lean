module

public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Relabel
public import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.FinishGrow
public import ProverAsm.Runtime.LibcWitness.Bcmp
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow3
public meta import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Relabel
public meta import ProverAsm.Runtime.X64.FinishGrow
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow3

/-!
# `vec_with::<T>`: its contract and the facts its proofs share

`leanvm_prover_pin::vec_with::<T>(out, n)` (RDI, RSI) returns in the 24 bytes at `out` a
`Status<Vec<T>>` (`VwSpec`): for `n = 0` the empty `Vec` (capacity `0`, the dangling pointer `8`,
length `0`); else it calls the pin's `finish_grow(tmp, 0, 8, n, 8, size)` with `tmp` 24 bytes of
its frame, and returns the `Vec` of capacity `n`, the new block and length `0`, or, where
`finish_grow` reports the error `1` in `tmp`, `ALLOC_FAILED`: the capacity word all ones (the `Err`
niche) and the `u32` `4` at byte `8`. The copies for `T` of alignment `8` differ only in the size
(`VecWith/Op.lean`, `RHint.lean`, `VecF192.lean`).

The pin's `finish_grow` is `lean_vm_core`'s with its labels renamed (`pin_copy`), so lane A's
proof gives its contract (`fg_spec_pin`).

The cuts: the entry (the frame of 48 bytes, the two pushes, 24 bytes and the callee's return slot;
`out`), and `post` after the call (`tmp`'s first two words the ghosts `20` and `21`).
-/
namespace ProverX64V3Clmul.Shim.Callees.VecWith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Runtime.X64.FinishGrow (FgPre FgPost FgSpec rsp_sub add_ofNat_sub inRange_nat
  toNat_off unm_of_kept wfro_of word_at old)

set_option Elab.async false

@[expose] public section

/-! ## The contract -/

/-- The pin's `finish_grow`. -/
def pinFgSym : Label :=
  "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4d0hOShpCcT_17leanvm_prover_pin"

/-- The precondition of a function with this frame and an object of `osz` bytes at RDI, the
runtime at `σ` and `S` bytes of stack: DF clear, the runtime's precondition, the object data memory,
not wrapping, apart from the stack, not the runtime's and none of its GOT slots. -/
def FPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (osz : Nat) (m : MachineData) :
    Prop :=
  let out := reg m .rdi
  m.df = false ∧ RtPre rt S σ m ∧ Mapped m.dmem out osz ∧ NoWrap out osz ∧
    Apart out osz (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
    (∀ i < osz, ¬σ.own (out + BitVec.ofNat 64 i)) ∧ GotApart out osz

/-- `vec_with`'s precondition: `FPre` with `out`'s 24 bytes at RDI. -/
abbrev VwPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  FPre rt S σ 24 m

/-- **`vec_with`'s postcondition** for elements of `size` bytes: DF clear; the runtime from `σ` to
some `σ'`, memory changed only in `out` (`RtPost`), the runtime owning only what it owned or what
was not data memory; at `out` `ALLOC_FAILED` (the capacity word all ones, the bytes `4, 0, 0, 0` at
`8`), or the `Vec` of capacity `n` (RSI) and length `0` whose pointer `q` is `8` for `n = 0`, else
a new live block of `size · n` bytes, aligned to `8`, the allocator's. -/
def VwPost [Kraken.Labels] (size : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) :
    Prop :=
  let out := reg m .rdi; let n := (reg m .rsi).toNat; let q := word m'.dmem (out + 8#64)
  m'.df = false ∧ ∃ σ', RtPost rt S σ σ' (InRange out 24) m m' ∧
    (∀ a, σ'.own a → σ.own a ∨ (m.dmem.get? a).isNone) ∧
    ((word m'.dmem out = BitVec.ofNat 64 (2 ^ 64 - 1) ∧ BytesAt m'.dmem (out + 8#64) [4, 0, 0, 0]) ∨
      (word m'.dmem out = reg m .rsi ∧ word m'.dmem (out + 16#64) = 0#64 ∧
        ((n = 0 ∧ q = 8#64 ∧ σ'.live = σ.live) ∨
          (n ≠ 0 ∧ q ≠ 0 ∧ q.toNat % 8 = 0 ∧ size * n + 8 ≤ 2 ^ 63 ∧
            Handed S σ σ' (fun _ ↦ False) m m' q (size * n) ∧ σ'.live = (q, size * n) :: σ.live))))

/-- **`vec_with`'s contract** at the copy `sym`, for every runtime state. -/
def VwSpec [Host] (sym : Label) (size : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! sym) (VwPre rt S σ) (VwPost size rt S σ)

/-! ## The cuts -/

/-- The entry: the frame (two pushes, 24 bytes, the callee's return slot: 48 bytes), region 1
the object at RDI (`osz` bytes); the call of `finish_grow` returns to directive `ret`. -/
def entryC (osz ret : Nat) : Cut2 := Cut2.entry 48 [(Reg64.rdi.idx, osz)] [] [] ret

/-- `vec_with`'s entry: `out`'s 24 bytes; the call returns to directive 26. -/
abbrev entry : Cut2 := entryC 24 26

/-- After the call: RSP 8 into the frame, RBX `out`, R14 `n`, the other callee-saved registers
the entry's; `tmp`'s first two words, `finish_grow`'s
result, the ghosts 20 and 21. -/
def post : Cut2 where
  i := 26
  rs := [(17, 56), (Reg64.rdi.idx, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var Reg64.rsi.idx),
    (.rbp, .var Reg64.rbp.idx), (.r12, .var Reg64.r12.idx), (.r13, .var Reg64.r13.idx),
    (.r15, .var Reg64.r15.idx)]
  words := [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var Reg64.r14.idx⟩, ⟨0, 32, 8, .var Reg64.rbx.idx⟩,
    ⟨0, 8, 8, .var 20⟩, ⟨0, 16, 8, .var 21⟩]
  dirty := [(0, 0, 48)]

end

/-! ## The pin's `finish_grow` -/

/-- **The pin's `finish_grow` is `lean_vm_core`'s**, its labels renamed. -/
theorem pin_copy :
    ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code =
        ProverX64V3Clmul.Runtime.FinishGrowCore.code.map
          (relabel (relabelOf ProverX64V3Clmul.Runtime.FinishGrowCore.code
            ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code)) ∧
      relabelOf ProverX64V3Clmul.Runtime.FinishGrowCore.code
        ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code ProverAsm.Runtime.X64.FinishGrow.fgSym =
        pinFgSym := by
  heavy_decide

/-- **The pin's `finish_grow` meets its contract**, given the allocator's. -/
theorem fg_spec_pin [Host] {k : Nat}
    (hp : Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code k) {rt : Runtime}
    {S Sr size : Nat} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) :
    FgSpec pinFgSym rt S size := by
  rw [← pin_copy.2]
  exact ProverAsm.Runtime.X64.FinishGrow.fg_spec_relabel _ (pin_copy.1 ▸ hp) hmal hre hS

/-! ## The function's memory -/

@[expose] public section
variable [Host] {k : Nat} {rt : Runtime} {S Sf osz : Nat} {σ0 : RtState} {m0 : MachineData}
  {old : List (BitVec 64 × Nat)}

/-- The function's outer memory: the runtime's at the entry, the stack below the frame, the blocks
`old` the callee may give back (a `Vec`'s buffer to grow; none for `vec_with`). -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (old : List (BitVec 64 × Nat))
    (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) a ∨ InRegions old a

/-- A byte the function owns at the entry: data memory, not outer memory. -/
def Ent (σ0 : RtState) (S : Nat) (m0 : MachineData) (old : List (BitVec 64 × Nat))
    (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬Out σ0 S m0 old a

/-- The blocks `old` do not wrap and are apart from the stack, the return address included, and
from the object at RDI. -/
def OldOk (S osz : Nat) (old : List (BitVec 64 × Nat)) (m0 : MachineData) : Prop :=
  ∀ r ∈ old, NoWrap r.1 r.2 ∧ Apart r.1 r.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
    Apart r.1 r.2 (reg m0 .rdi) osz

omit [Host] in
theorem oldOk_nil (S osz : Nat) (m0 : MachineData) : OldOk S osz [] m0 := fun _ h => by cases h

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The regions of both cuts: the frame and `out`. -/
def frameRs (osz : Nat) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m0 - BitVec.ofNat 64 48, 56), (reg m0 .rdi, osz)]

/-- The stack's bytes, the return address's included, are data memory and not the runtime's. -/
theorem stack_ok (hpre : FPre rt S σ0 osz m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, hscr, -⟩ := hpre.2.1
  have hlo := rsp_sub (x := rspOf m0) hS0
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  refine ⟨hmap i hi, hscr _ ?_⟩
  unfold scratchRet InRange
  rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- **A byte is the function's** when it is data memory, not the runtime's and not in the stack
below the frame. -/
theorem ent_of (hpre : FPre rt S σ0 osz m0) {a : BitVec 64} (hmap : (m0.dmem.get? a).isSome)
    (hown : ¬σ0.own a) (hst : ¬((rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 48))
    (hold : ∀ r ∈ old, ¬InRange r.1 r.2 a) : Ent σ0 S m0 old a := by
  have hS0 := hpre.2.1.1.1
  refine ⟨hmap, fun h => h.elim hown fun h => h.elim (fun hb => hst ?_) fun ⟨r, hr, h⟩ =>
    hold r hr h⟩
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hb
  omega

/-- **The regions of the cuts are the function's**, do not wrap and are apart. -/
theorem frame_facts (hpre : FPre rt S σ0 osz m0) (hold : OldOk S osz old m0) (hS : 48 ≤ S) :
    (∀ x ∈ frameRs osz m0, NoWrap x.1 x.2 ∧ ∀ i < x.2, Ent σ0 S m0 old (x.1 + BitVec.ofNat 64 i)) ∧
      (frameRs osz m0).Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -⟩, hmo, hnwo, hapo, hono, -⟩ := id hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hlo48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  unfold Apart at hapo
  unfold NoWrap at hnwo
  rw [hlo] at hapo
  refine ⟨?_, ?_⟩
  · simp only [frameRs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by unfold NoWrap; rw [hlo48]; omega, fun i hi => ?_⟩, ⟨hnwo, fun i hi => ?_⟩⟩
    · have ht : (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i).toNat =
          (rspOf m0).toNat - 48 + i := by
        rw [toNat_add_ofNat _ _ (by omega), hlo48]
      obtain ⟨hm, ho⟩ := stack_ok hpre (a := rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i)
        (by omega) (by omega)
      refine ent_of hpre hm ho (by omega) fun r hr hin => ?_
      obtain ⟨hnw, hap, -⟩ := hold r hr
      unfold NoWrap at hnw
      unfold Apart at hap
      rw [hlo] at hap
      rw [inRange_nat hnw] at hin
      omega
    · have ht := toNat_off hnwo hi
      refine ent_of hpre (hmo i hi) (hono i hi) (by omega) fun r hr hin => ?_
      obtain ⟨hnw, -, hap⟩ := hold r hr
      unfold NoWrap at hnw
      unfold Apart at hap
      rw [inRange_nat hnw] at hin
      omega
  · simp only [frameRs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, Apart, List.Pairwise.nil, and_true, false_implies,
      implies_true]
    rw [hlo48]
    omega

/-! ## The cuts' regions -/

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 48 []

/-- The entry's regions are `frameRs`. -/
theorem entry_regions (osz ret : Nat) (m0 : MachineData) :
    (entryC osz ret).regions (g0 m0) = frameRs osz m0 := by
  show [(g0 m0 17, 56), (g0 m0 5, osz)] = _
  rw [g0, entryG_low (by decide), entryG_low (by decide)]
  show [(fixedG m0 48 17, 56), (fixedG m0 48 Reg64.rdi.idx, osz)] = _
  rw [fixedG_reg]
  rfl

/-- The regions of `post` are `frameRs`. -/
theorem post_regions {O : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 O H post P g st) : post.regions g = frameRs 24 m0 := by
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := by rw [← hA.fixed.base]; bv_omega
  show [(g 17, 56), (g 5, 24)] = _
  rw [h17, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
  rfl

/-- The regions of an environment that are `frameRs` are the function's bytes. -/
theorem regions_ent (hpre : FPre rt S σ0 osz m0) (hold : OldOk S osz old m0) (hS : 48 ≤ S) {rs : List (BitVec 64 × Nat)}
    (he : rs = frameRs osz m0) {r : Nat} {b : BitVec 64} {n : Nat} (h : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, Ent σ0 S m0 old (b + BitVec.ofNat 64 i) := by
  rw [he] at h
  exact (frame_facts hpre hold hS).1 _ (List.mem_of_getElem? h)

/-- **The entry.** -/
theorem entry_at (ret : Nat) (hpre : FPre rt S σ0 osz m0) (hold : OldOk S osz old m0) (hS : 48 ≤ S) :
    At2 k m0 48 (Out σ0 S m0 old) NoH (entryC osz ret) (fun _ d => d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  have he : ((entryC osz ret).envAt k (g0 m0) m0).regions = frameRs osz m0 := entry_regions osz ret m0
  obtain ⟨h1, h2⟩ := frame_facts hpre hold hS
  have hwf : ((entryC osz ret).envAt k (g0 m0) m0).WFRo :=
    wfro_of (by rw [he]; exact fun x hx => (h1 x hx).1)
      (by rw [he]; exact fun x hx i hi => ((h1 x hx).2 i hi).1) (by rw [he]; exact h2)
  exact At2.entry2 (rest := [(Reg64.rdi.idx, osz)]) (labs := []) (lw := []) (ret := ret) (ro := [])
    hwf
    (fun _ hw => by cases hw)
    (fun _ _ _ hr i hi => (regions_ent hpre hold hS (entry_regions osz ret m0) hr).2 i hi |>.2) hpre.1

/-! ## The runtime across the cuts -/

/-- The runtime at `σ1` in `d`: its invariant, its live blocks apart from its memory and mapped,
its GOT slots, its memory what it owned at the entry or was not data memory then. -/
def RtAt (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (old : List (BitVec 64 × Nat))
    (σ1 : RtState) (d : MachineData) : Prop :=
  rt.Inv σ1 d.dmem ∧ LiveApart σ1 d.dmem ∧ GotSlots σ1 d.dmem ∧
    ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a ∨ InRegions old a

/-- After `finish_grow`: `tmp`'s first word (ghost 20) the error `1`, or `0` and the new block
(ghost 21). -/
def PostP (size : Nat) (rt : Runtime) (σ0 : RtState) (S : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ reg m0 .rsi ≠ 0 ∧ ∃ σ1, RtAt rt σ0 m0 [] σ1 d ∧
    (g 20 = 1#64 ∨ (g 20 = 0#64 ∧ g 21 ≠ 0 ∧ (g 21).toNat % 8 = 0 ∧
      size * (reg m0 .rsi).toNat + 8 ≤ 2 ^ 63 ∧
      Handed S σ0 σ1 (fun _ ↦ False) m0 d (g 21) (size * (reg m0 .rsi).toNat) ∧
      σ1.live = (g 21, size * (reg m0 .rsi).toNat) :: σ0.live))

/-- A byte the runtime owned or that was not data memory is not on the stack. -/
theorem not_stack (hpre : FPre rt S σ0 osz m0) (hold : OldOk S osz old m0) {a : BitVec 64}
    (h : σ0.own a ∨ Unm m0 a ∨ InRegions old a)
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : False := by
  obtain ⟨hm, ho⟩ := stack_ok hpre h1 h2
  rcases h with h | h | ⟨r, hr, hin⟩
  · exact ho h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · obtain ⟨hnw, hap, -⟩ := hold r hr
    have hS0 := hpre.2.1.1.1
    unfold NoWrap at hnw
    unfold Apart at hap
    rw [rsp_sub hS0] at hap
    rw [inRange_nat hnw] at hin
    omega

omit [Host] in
/-- Such a byte is not the function's. -/
theorem not_ent {a : BitVec 64} (h : σ0.own a ∨ Unm m0 a ∨ InRegions old a)
    (he : Ent σ0 S m0 old a) : False := by
  rcases h with h | h | h
  · exact he.2 (.inl h)
  · have := he.1; unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
  · exact he.2 (.inr (.inr h))

/-- **The callee's stack**: entered with RSP 48 bytes below the entry's, its `Sf` bytes and return
address are the function's stack. -/
theorem rtpre_callee (hpre : FPre rt S σ0 osz m0) (hS : Sf + 48 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 48) (hk : Kept m0.dmem d.dmem)
    (hinv : rt.Inv σ0 d.dmem) (hgs : GotSlots σ0 d.dmem) : RtPre rt Sf σ0 d := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, hla, -, -, hoff⟩ := hpre.2.1
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have hin : ∀ a, scratchRet d Sf a → scratchRet m0 S a := fun a ha => by
    unfold scratchRet at ha ⊢
    rw [hd] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf).toNat =
        (rspOf m0).toNat - 48 - Sf := by rw [rsp_sub (by omega), h48]
    rw [inRange_iff (by omega), h3] at ha
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  refine ⟨⟨by rw [hd, h48]; omega, by rw [hd, h48]; omega, fun i hi => ?_⟩, hinv,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun a ha ho => ?_, hgs,
    fun l hl i hi h => hoff l hl i hi (hin _ h)⟩
  · have := hk _ (hmap (S - 48 - Sf + i) (by omega))
    have he : rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf + BitVec.ofNat 64 i =
        rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 48 - Sf + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), h48]; omega), rsp_sub (by omega), h48,
        toNat_add_ofNat _ _ (by omega), hlo]
      omega
    rw [hd, he]
    exact this
  · unfold scratchRet at ha
    rw [hd] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf).toNat =
        (rspOf m0).toNat - 48 - Sf := by rw [rsp_sub (by omega), h48]
    rw [inRange_iff (by omega), h3] at ha
    exact (stack_ok hpre (a := a) (by omega) (by omega)).2 ho

/-- The callee's scratch stack is the function's outer memory. -/
theorem scratch_out (hpre : FPre rt S σ0 osz m0) (hS : Sf + 48 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 48) {a : BitVec 64} (ha : scratch d Sf a) :
    Out σ0 S m0 old a := by
  have hS0 := hpre.2.1.1.1
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf).toNat =
      (rspOf m0).toNat - 48 - Sf := by rw [rsp_sub (by omega), h48]
  rw [inRange_iff (by omega), h3] at ha
  refine .inr (.inl ?_)
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- The ranges a walk may write: in the frame, or in `out`. -/
def okq (osz : Nat) (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ 56)) || (q.1 == 1 && decide (q.2.2 ≤ osz))

/-- A byte a walk wrote is the function's. -/
theorem inLim_ent (hpre : FPre rt S σ0 osz m0) (hold : OldOk S osz old m0) (hS : 48 ≤ S) {env : Env}
    (he : env.regions = frameRs osz m0) {L : List (Nat × Nat × Nat)} (hL : L.all (okq osz) = true)
    {a : BitVec 64} (h : InLim env L a) : Ent σ0 S m0 old a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  have hsz : q.2.2 ≤ sz := by
    rw [he] at hb
    rcases q with ⟨_ | _ | r, lo, hi⟩ <;> dsimp only at hq' ⊢ <;> simp [okq] at hq' <;>
      simp [frameRs] at hb <;> omega
  obtain ⟨hnw, hent⟩ := regions_ent hpre hold hS he hb
  unfold NoWrap at hnw
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  exact hent i hi

/-- A byte the walk wrote in the frame's first 48 bytes or in `out` is on the scratch stack or in
`out`; in the frame, on the stack with the return address. -/
theorem inLim_out (hpre : FPre rt S σ0 osz m0) (hS : 48 ≤ S) {env : Env}
    (he : env.regions = frameRs osz m0) {L : List (Nat × Nat × Nat)} (hL : L.all (okq osz) = true)
    {a : BitVec 64} (h : InLim env L a) :
    (scratchRet m0 S a ∨ InRange (reg m0 .rdi) osz a) ∧
      (L.all (fun q => q.1 != 0 || decide (q.2.2 ≤ 48)) = true →
        scratch m0 S a ∨ InRange (reg m0 .rdi) osz a) := by
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -⟩, -, hnwo, -⟩ := id hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  rw [he] at hb
  rcases q with ⟨_ | _ | r, lo, hi⟩ <;> simp [okq] at hq' <;> simp [frameRs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    rw [h48] at h1 h2
    refine ⟨.inl ?_, fun hL' => .inl ?_⟩
    · unfold scratchRet
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
    · have := List.all_eq_true.mp hL' _ hq
      simp at this
      unfold scratch
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
  · obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    have : InRange (reg m0 .rdi) osz a := by rw [inRange_nat hnwo]; omega
    exact ⟨.inr this, fun _ => .inr this⟩

/-- A byte a walk wrote is no byte of the runtime's GOT slots. -/
theorem inLim_not_got (hpre : FPre rt S σ0 osz m0) (hS : 48 ≤ S) {env : Env}
    (he : env.regions = frameRs osz m0) {L : List (Nat × Nat × Nat)} (hL : L.all (okq osz) = true) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim env L (gotAddr l + BitVec.ofNat 64 i) := by
  intro l hl i hi h
  rcases (inLim_out hpre hS he hL h).1 with h | h
  · exact hpre.2.1.2.2.2.2.2 l hl i hi h
  · exact hpre.2.2.2.2.2.2 l hl i hi h

/-- `RtAt` across writes to the function's bytes, none of the runtime's GOT slots. -/
theorem RtAt.frame {σ1 : RtState} {d d' : MachineData} (hrt : RtAt rt σ0 m0 old σ1 d)
    {W : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hW : ∀ a, W a → Ent σ0 S m0 old a)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬W (gotAddr l + BitVec.ofNat 64 i)) :
    RtAt rt σ0 m0 old σ1 d' :=
  ⟨rt.inv_frame σ1 _ _ hrt.1 fun a ha => hso a fun hw => not_ent (hrt.2.2.2 a ha) (hW a hw),
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2.1 hso hgot, hrt.2.2.2⟩

/-- **A `ret` leaf**: the return, DF clear, the runtime at `σ1`, the frame as `RtPost` says. -/
theorem exit_rt (hpre : FPre rt S σ0 osz m0) (hold : OldOk S osz old m0) (hS : 48 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {S' : SState} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 48 (Out σ0 S m0 old) NoH c P g st) (hreg : c.regions g = frameRs osz m0)
    (hm : Match (c.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk 48 c.toCut S' (.var 16) lim = true)
    (hL : (c.dirty ++ lim).all
      (fun q => (q.1 == 0 && decide (q.2.2 ≤ 48)) || (q.1 == 1 && decide (q.2.2 ≤ osz))) = true)
    (hdf : st.data.df = false) {σ1 : RtState} (hrt : RtAt rt σ0 m0 old σ1 st.data) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ st'.data.df = false ∧
      RtAt rt σ0 m0 old σ1 st'.data ∧
      RtPost rt S σ0 σ1 (fun a ↦ InRange (reg m0 .rdi) osz a ∨ InRegions old a) m0 st'.data ∧
      SameOutside st.data.dmem st'.data.dmem (Ent σ0 S m0 old) ∧ Kept st.data.dmem st'.data.dmem := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  have hokq : (c.dirty ++ lim).all (okq osz) = true := by
    rw [List.all_eq_true] at hL ⊢
    intro q hq
    have := hL q hq
    simp only [okq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢
    omega
  have h48 : (c.dirty ++ lim).all (fun q => q.1 != 0 || decide (q.2.2 ≤ 48)) = true := by
    rw [List.all_eq_true] at hL ⊢
    intro q hq
    have := hL q hq
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne,
      ne_eq] at this ⊢
    omega
  have hwl : writesWithin S' lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hso := hm.sameOutside_within hA.wf hwl
  have hlimq : lim.all (okq osz) = true := by
    rw [List.all_eq_true] at hokq ⊢
    exact fun q hq => hokq q (List.mem_append_right _ hq)
  have hrt' := hrt.frame hso (hm.kept_ro hA.wf) (fun a h => inLim_ent hpre hold hS hreg hlimq h)
    (inLim_not_got hpre hS hreg hlimq)
  have hS0 := hpre.2.1.1.1
  refine ⟨h1, h2, hm.df.trans hdf, hrt', ⟨h3, hrt'.1, hrt'.2.1, h4.mono fun a h => ?_,
    fun a ha => ?_, hrt'.2.2.1⟩, hso.mono fun a h => inLim_ent hpre hold hS hreg hlimq h,
    hm.kept_ro hA.wf⟩
  · rcases h with h | h | h | h
    · rcases (inLim_out hpre hS hreg hokq h).2 h48 with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (.inl h)))
    · exact h.elim
    · rcases h with h | h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h ⊢
        omega
      · exact .inr (.inr (.inl (.inr h)))
    · exact .inr (.inr (.inr h))
  · rcases hrt'.2.2.2 a ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

/-- **A block `finish_grow` handed out** to a callee entered 48 bytes below is one handed out to
the function. -/
theorem handed_up (hpre : FPre rt S σ0 osz m0) (hold : OldOk S osz old m0)
    {G G' : BitVec 64 → Prop} (hG : ∀ a, G a → G' a) (hG' : ∀ a, G' a → InRegions old a)
    {σ1 : RtState} {d1 d2 : MachineData} (hk1 : Kept m0.dmem d1.dmem) {q : BitVec 64} {n : Nat}
    (h : Handed Sf σ0 σ1 G d1 d2 q n) : Handed S σ0 σ1 G' m0 d2 q n := by
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨h1, h2, -⟩ := h.2.2 i hi
  have h1' : σ0.own (q + BitVec.ofNat 64 i) ∨ Unm m0 (q + BitVec.ofNat 64 i) ∨
      G' (q + BitVec.ofNat 64 i) :=
    h1.elim .inl fun h => h.elim (fun h => .inr (.inl (unm_of_kept hk1 h))) fun h => .inr (.inr (hG _ h))
  refine ⟨h1'.elim .inl fun h => h.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr h)), h2,
    fun hs => ?_⟩
  have hS0 := hpre.2.1.1.1
  have hS1 := hpre.2.1.1.2.1
  unfold scratchRet at hs
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hs
  exact not_stack hpre hold (h1'.imp_right (Or.imp_right (hG' _))) (by omega) (by omega)

omit [Host] in
/-- An 8-byte load of the environment is the word there. -/
theorem load8 [Kraken.Labels] (env : Env) (r off : Nat) :
    env.load r off 8 = BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) 8) := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast,
    ProverAsm.Runtime.LibcWitness.wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- The function's return, its contract's. -/
def Done (size : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ VwPost size rt S σ0 m0 st.data


/-- The `tmp` slot `finish_grow` writes: 8 bytes into the frame. -/
abbrev tmpA (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 40

/-- `tmp`'s bytes are on the stack, the return address included. -/
theorem tmp_scr (hpre : FPre rt S σ0 osz m0) (hS : 48 ≤ S) {a : BitVec 64}
    (h : InRange (tmpA m0) 24 a) : scratchRet m0 S a ∧ (rspOf m0).toNat - 40 ≤ a.toNat ∧
      a.toNat < (rspOf m0).toNat - 16 := by
  obtain ⟨hS0, hS1, -⟩ := hpre.2.1.1
  have h40 := rsp_sub (x := rspOf m0) (n := 40) (by omega)
  rw [inRange_iff (by rw [h40]; omega), h40] at h
  refine ⟨?_, by omega, by omega⟩
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

omit [Host] in
/-- A `Handed` block stays handed out across later memory that keeps data memory. -/
theorem handed_kept {S' : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop} {m m1 m2 : MachineData}
    {q : BitVec 64} {n : Nat} (h : Handed S' σ σ' G m m1 q n) (hk : Kept m1.dmem m2.dmem) :
    Handed S' σ σ' G m m2 q n :=
  ⟨fun i hi => hk _ (h.1 i hi), h.2.1, h.2.2⟩

omit [Host] in
/-- Four bytes a leaf wrote, the `u32` `4`. -/
theorem bytes4 [Kraken.Labels] {env : Env} {S' : SState} {m : MachineData} (hm : Match env S' m)
    {r : Nat} {b : BitVec 64} {n off : Nat} (hb : env.regions[r]? = some (b, n))
    (hoff : off + 4 ≤ n) (hw : ∀ t < 4, findWrite r (off + t) S'.mem = some (.lit 4, t)) :
    BytesAt m.dmem (b + BitVec.ofNat 64 off) [4, 0, 0, 0] := by
  intro t ht
  simp only [List.length_cons, List.length_nil] at ht
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb (off + t) (by omega)]
  unfold memByte
  rw [hw t ht]
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl <;>
    simp only [Sym.eval] <;> rfl

end

end ProverX64V3Clmul.Shim.Callees.VecWith
