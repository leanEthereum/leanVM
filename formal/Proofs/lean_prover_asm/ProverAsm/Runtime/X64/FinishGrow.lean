module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.ReplaceLow
public import Elf.X64.Sym.Relabel
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverAsm.Statement.RawVec
public import ProverAsm.Runtime.X64.GotSlots
public import ProverX64V3Clmul.Runtime.Common
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowCore
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowCore
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow2
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow2
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowIsa
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowIsa
public meta import Elf.X64.Sym.Relabel

/-!
# `finish_grow` of `lean_vm_core`, by its cuts

`RawVecInner::finish_grow(out, cap, ptr, new_cap, align, size)` (RDI, RSI, RDX, RCX, R8, R9) of the
`lean_vm_core` crate, for an alignment `0 < align ≤ 8`: it computes the new block's size
`size · new_cap` (R14); on an overflow, or a size above `2^63 - align`, it writes the error `1` at
`out`; else it regrows
the block `ptr` of `cap` elements with `realloc` (`cap ≠ 0`) or takes a new one from `malloc`, and
writes `0` and the block at `out`, or the error `1` when the allocator fails. Its `posix_memalign`
paths, taken for a size below the alignment, and the dangling pointer of size `0` are never taken
here: the precondition asks the size to be at least the alignment (`FgPreAl`). The block is
aligned as `malloc`'s (`MallocAligned`), so to `align` (`FgSpecAl`).

`FgSpec` is the contract for the callers that ask at least `8` bytes, for an alignment from `1` to
`8`: `FgSpecAl` for a new block of at least `8` bytes (`fgSpec_of_al`). A new block of `n` bytes
then has `n + align ≤ 2^63`.

The cuts: the entry (the frame of 80 bytes, `out`, the GOT slots of `malloc` and `realloc`), `mal`
before the call of `malloc`, `postR` and `postM` after the calls. Its contract `FgSpec sym` is the
one `do_reserve_and_handle`'s proof calls it under.

The cuts (`fgEntry`, `fgMid`), the memory lemmas and each leaf's lemma (`entry_mal`, `entry_realloc`,
`mal_call`, `post_ok`, `post_err`, `entry_err`) serve a copy whose frame is `F` bytes:
`primitives`' copy, of 48 bytes, is `FinishGrowPrim.lean`.

The proof serves every copy of the function whose code is `lean_vm_core`'s with its labels renamed
(`fg_spec_relabel`): its walks are the original's (`run_relabel`). The verifier's copy is one
(`verifier_copy`, `fg_spec_verifier`), and `isa`'s (`isa_copy`, `fg_spec_isa`).
-/

namespace ProverAsm.Runtime.X64.FinishGrow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Runtime.FinishGrowCore

set_option Elab.async false

public section

@[expose] public section

/-- The entry of a copy whose frame is `F` bytes (its pushes, its locals and its callee's return
slot): region 1 `out` (RDI, 24 bytes), regions 2 and 3 the GOT slots of `malloc` and `realloc`; the
call of `realloc` returns to directive `ret`. -/
def fgEntry (F ret : Nat) : Cut2 := Cut2.entryGot F [(5, 24)] ["malloc", "realloc"] ret

/-- The entry: the frame of 80 bytes (six pushes, 24 bytes, the callee's return slot); the call of
`realloc` returns to directive 72. -/
def entry : Cut2 := fgEntry 80 72

/-- The new block's size, `size · new_cap` (R9 · RCX). -/
def nbytes : Sym := .bin .mul .W64 (.var 9) (.var 2)

/-- The frame's words: the return address and the six pushed registers. -/
def frameWords : List Write :=
  [⟨0, 80, 8, .var 16⟩, ⟨0, 72, 8, .var 7⟩, ⟨0, 64, 8, .var 15⟩, ⟨0, 56, 8, .var 14⟩,
    ⟨0, 48, 8, .var 13⟩, ⟨0, 40, 8, .var 12⟩, ⟨0, 32, 8, .var 1⟩]

/-- The GOT slots' words. -/
def slotWords : List Write := [⟨2, 0, 8, .label "malloc"⟩, ⟨3, 0, 8, .label "realloc"⟩]

/-- A cut at `i` inside a copy whose frame is `F` bytes: the registers `regs`, the frame's words
`words`, its calls returning to `ret`, RAX `rax`. -/
def fgMid (F : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (i ret : Nat)
    (rax : List (Reg64 × Sym)) : Cut2 where
  i := i
  rs := [(17, F + 8), (5, 24), (18, 8), (19, 8)]
  regs := regs ++ rax
  words := words ++ slotWords
  dirty := [(0, 0, F)]
  labels := [(gotLabel "malloc", 2), (gotLabel "realloc", 3)]
  ret := ret
  ro := [2, 3]

/-- The registers at a cut inside the function. -/
def midRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, nbytes), (.r15, .var 8), (.rbp, .lit 1),
    (.r12, .var 3), (.r13, .var 13)]

/-- A cut inside the function at `i`, its calls returning to `ret`, RAX `rax`. -/
abbrev mid (i ret : Nat) (rax : List (Reg64 × Sym)) : Cut2 := fgMid 80 midRegs frameWords i ret rax

/-- Before the call of `malloc`. -/
def mal : Cut2 := mid 82 85 []

/-- After the call of `realloc`: RAX its result (ghost 20). -/
def postR : Cut2 := mid 72 0 [(.rax, .var 20)]

/-- After the call of `malloc`: RAX its result (ghost 20). -/
def postM : Cut2 := mid 85 0 [(.rax, .var 20)]

sym_walk wEntry := run code (jumpTable code) [82] entry.i entry.S

sym_walk wMal := run code (jumpTable code) [] mal.i mal.S

sym_walk wPostR := run code (jumpTable code) [] postR.i postR.S

sym_walk wPostM := run code (jumpTable code) [] postM.i postM.S

/-- The code jumps through no value, so its copies' walks follow its own (`run_relabel`). -/
theorem noJmpVal_code : noJmpVal code = true := by heavy_decide

/-! ## The leaves' conditions -/

/-- The bound `2^63 - align` the size is tested against (RCX at the test). -/
def lim8 : Sym := .bin .sub .W64 (.lit 9223372036854775808) (.var 8)

/-- No overflow: the multiplication does not overflow and the size is at most `2^63 - align`. -/
def cOk : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 lim8 (.ite (.and (.not (.cmp .ult .W64 nbytes lim8))
    (.not (.cmp .eq .W64 nbytes lim8))) (.lit 1) (.lit 0)))
    (.bin .merge .W8 nbytes (.ite (.cmp .mulC .W64 (.var 9) (.var 2)) (.lit 1) (.lit 0)))) (.lit 0)

/-- The alignment is at most the size: `malloc` or `realloc`, not `posix_memalign`. -/
def cLe : SBool := .or (.cmp .ult .W64 (.var 8) nbytes) (.cmp .eq .W64 (.var 8) nbytes)

/-- `x` is zero (`test x, x`). -/
def cZero (x : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)

end


/-- **The size test passed**: the size `size · new_cap` does not overflow and is at most
`2^63 - align`, for an alignment (ghost 8) of at most `2^63`. -/
theorem cOk_spec [Kraken.Labels] {env : Env} (h8 : (env.vars 8).toNat ≤ 9223372036854775808)
    (h : cOk.eval env = true) :
    (env.vars 9).toNat * (env.vars 2).toNat + (env.vars 8).toNat ≤ 2 ^ 63 ∧
      (nbytes.eval env).toNat = (env.vars 9).toNat * (env.vars 2).toNat := by
  simp only [cOk, lim8, nbytes, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext,
    Width.bits, BitVec.setWidth_eq, setWidth_replaceLow] at h ⊢
  generalize env.vars 9 = x at *
  generalize env.vars 2 = y at *
  generalize env.vars 8 = a at *
  generalize hL : 9223372036854775808#64 - a = L at *
  have hl : L.toNat = 9223372036854775808 - a.toNat := by
    rw [← hL, BitVec.toNat_sub]
    have : (9223372036854775808#64).toNat = 9223372036854775808 := rfl
    rw [this]
    omega
  by_cases h1 : (!BitVec.ult (x * y) L && !x * y == L) = true
  · simp only [h1, ite_true] at h
    revert h
    by_cases h2 : (BitVec.unsigned (x * y) != x.unsigned * y.unsigned) = true <;> simp [h2]
  by_cases h2 : (BitVec.unsigned (x * y) != x.unsigned * y.unsigned) = true
  · simp only [h2, ite_true] at h
    revert h
    simp
  have h1' : (x * y).toNat ≤ L.toNat := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
      not_and, Bool.not_eq_false, beq_iff_eq] at h1
    by_cases hc : (x * y).toNat < L.toNat
    · omega
    · exact Nat.le_of_eq (congrArg BitVec.toNat (h1 (by simpa using hc)))
  simp [BitVec.unsigned] at h2
  rw [← Int.natCast_mul] at h2
  have hm := BitVec.toNat_mul x y
  generalize x.toNat * y.toNat = P at *
  have hP : P < 2 ^ 64 := by omega
  exact ⟨by omega, by omega⟩

/-- **The size test passes** when the size `size · new_cap` and the alignment (ghost 8) fit in
`2^63` bytes. -/
theorem cOk_of_le [Kraken.Labels] {env : Env}
    (h : (env.vars 9).toNat * (env.vars 2).toNat + (env.vars 8).toNat ≤ 2 ^ 63) :
    cOk.eval env = true := by
  simp only [cOk, lim8, nbytes, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext,
    Width.bits, BitVec.setWidth_eq, setWidth_replaceLow]
  generalize env.vars 9 = x at *
  generalize env.vars 2 = y at *
  generalize env.vars 8 = a at *
  generalize hL : 9223372036854775808#64 - a = L
  have hl : L.toNat = 9223372036854775808 - a.toNat := by
    rw [← hL, BitVec.toNat_sub]
    have : (9223372036854775808#64).toNat = 9223372036854775808 := rfl
    rw [this]
    omega
  have hm := BitVec.toNat_mul x y
  generalize hP : x.toNat * y.toNat = P at *
  have hxy : (x * y).toNat = P := by rw [hm]; exact Nat.mod_eq_of_lt (by omega)
  have h1 : (!BitVec.ult (x * y) L && !x * y == L) = false := by
    by_cases he : x * y = L
    · simp [he]
    · have hne : (x * y).toNat ≠ L.toNat := fun h => he (BitVec.eq_of_toNat_eq h)
      have hlt : BitVec.ult (x * y) L = true := by
        simp only [BitVec.ult, decide_eq_true_eq]
        omega
      simp [hlt]
  have h2 : (BitVec.unsigned (x * y) != x.unsigned * y.unsigned) = false := by
    simp [BitVec.unsigned, hxy, ← Int.natCast_mul, hP]
  simp [h1, h2]

theorem cLe_spec [Kraken.Labels] {env : Env} {b : Bool}
    (h : cLe.eval env = b) : b = decide ((env.vars 8).toNat ≤ (nbytes.eval env).toNat) := by
  subst h
  simp only [cLe, SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  generalize nbytes.eval env = x
  generalize env.vars 8 = a
  by_cases hx : a.toNat ≤ x.toNat
  · simp only [hx, decide_true]
    by_cases hax : a.toNat = x.toNat
    · have : a = x := BitVec.eq_of_toNat_eq hax
      simp [this]
    · simp [BitVec.ult, show a.toNat < x.toNat by omega]
  · simp only [hx, decide_false]
    have : ¬a = x := fun h => hx (by simp [← h])
    simp [BitVec.ult, this, show ¬ a.toNat < x.toNat by omega]

theorem cZero_spec [Kraken.Labels] {env : Env} {x : Sym} {b : Bool} (h : (cZero x).eval env = b) :
    b = decide (x.eval env = 0#64) := by
  subst h
  simp [cZero, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rfl

/-! ## The contract -/

open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

/-- `finish_grow`'s symbol. -/
def fgSym : Label :=
  "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsfRVUItdVKpH_23lean_vm_core_x86v3clmul"

/-- The `RawVecInner` `finish_grow` regrows: its capacity (RSI) and pointer (RDX). -/
def hdr (m : MachineData) : VecHdr := ⟨reg m .rsi, reg m .rdx⟩

/-- The old block: `size · cap` bytes, none for capacity `0`. -/
def old (size : Nat) (m : MachineData) : List Region := (hdr m).block size

/-- The new block's byte count, `size · new_cap`. -/
def nbOf (size : Nat) (m : MachineData) : Nat := size * (reg m .rcx).toNat

/-- `finish_grow`'s precondition, for elements of `size` bytes, the runtime at `σ` and `S` bytes of
stack: DF clear; an alignment (R8) positive and at most `8`, the size (R9), a new block of at least
`8` bytes; the old block live; `out`'s 24 bytes data memory, not wrapping, apart from the stack,
not the runtime's and apart from its GOT slots; the old block apart from the stack and `out`. The
GOT slots of `malloc` and `realloc` are `RtPre`'s (`GotSlots`, `GotOffStack`). -/
def FgPre [Kraken.Labels] (rt : Runtime) (S size : Nat) (σ : RtState) (m : MachineData) : Prop :=
  let out := reg m .rdi
  m.df = false ∧ RtPre rt S σ m ∧ (0 < (reg m .r8).toNat ∧ (reg m .r8).toNat ≤ 8) ∧
    (reg m .r9).toNat = size ∧
    8 ≤ nbOf size m ∧ BlocksLive σ m.dmem (old size m) ∧ Mapped m.dmem out 24 ∧ NoWrap out 24 ∧
    Apart out 24 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
    (∀ i < 24, ¬σ.own (out + BitVec.ofNat 64 i)) ∧
    (∀ r ∈ old size m, Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧ Apart r.1 r.2 out 24) ∧
    GotApart out 24

/-- `finish_grow`'s postcondition, for the alignment `al`: DF clear; the runtime at some `σ'`,
memory changed only in `out`, the old block and the runtime's memory (`RtPost`), the runtime owning
only what it owned, what was not data memory and the old block; either `out` holds the error `1`
with the live blocks unchanged (a failed grow frees and allocates nothing), and when
`n + al ≤ 2^63` (the layout is valid) the error is `AllocError`: the error's first word, the
layout's alignment, is not `0` (`0` is `CapacityOverflow`, which `handle_error` tests); or `out`
holds `0` and a new block of `n = size · new_cap` bytes with `n + al ≤ 2^63`, aligned as
`malloc`'s (`MallocAligned n`), handed out, holding the old block's first bytes, which replaces
the old block among the live blocks. In both cases the hole is left alone (`HoleKept`). -/
def FgPostAl [Kraken.Labels] (al : Nat) (rt : Runtime) (S size : Nat) (σ : RtState)
    (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let n := nbOf size m; let q := word m'.dmem (out + 8#64)
  m'.df = false ∧ ∃ σ', RtPost rt S σ σ' (fun a ↦ InRange out 24 a ∨ InRegions (old size m) a) m m' ∧
    (∀ a, σ'.own a → σ.own a ∨ (m.dmem.get? a).isNone ∨ InRegions (old size m) a) ∧
    ((word m'.dmem out = 1#64 ∧ σ'.live = σ.live ∧ (n + al ≤ 2 ^ 63 → q ≠ 0) ∧ HoleKept m m') ∨
      (word m'.dmem out = 0#64 ∧ n + al ≤ 2 ^ 63 ∧ q ≠ 0 ∧ MallocAligned n q ∧
        Handed S σ σ' (InRegions (old size m)) m m' q n ∧
        BytesAt m'.dmem q (bytesOf m.dmem (hdr m).ptr (min (size * (hdr m).cap.toNat) n)) ∧
        σ'.live = (q, n) :: (old size m).foldl List.erase σ.live ∧ HoleKept m m'))

/-- **`finish_grow`'s contract**, at the copy `sym`, for every runtime state: `FgPostAl` for the
alignment in R8 at the entry. -/
def FgSpec [Host] (sym : Label) (rt : Runtime) (S size : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! sym) (FgPre rt S size σ) fun m ↦ FgPostAl (reg m .r8).toNat rt S size σ m

/-- `finish_grow`'s precondition for every alignment its code serves: as `FgPre`, with an
alignment (R8) positive, at most `8` and at most the new block's size (so `malloc` or `realloc`,
not `posix_memalign`, and no dangling block). -/
def FgPreAl [Kraken.Labels] (rt : Runtime) (S size : Nat) (σ : RtState) (m : MachineData) :
    Prop :=
  let out := reg m .rdi
  m.df = false ∧ RtPre rt S σ m ∧ (0 < (reg m .r8).toNat ∧ (reg m .r8).toNat ≤ 8) ∧
    (reg m .r9).toNat = size ∧
    (reg m .r8).toNat ≤ nbOf size m ∧ BlocksLive σ m.dmem (old size m) ∧ Mapped m.dmem out 24 ∧
    NoWrap out 24 ∧ Apart out 24 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
    (∀ i < 24, ¬σ.own (out + BitVec.ofNat 64 i)) ∧
    (∀ r ∈ old size m, Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧ Apart r.1 r.2 out 24) ∧
    GotApart out 24

/-- **`finish_grow`'s contract for every alignment its code serves**, at the copy `sym`:
`FgPostAl` for the alignment in R8 at the entry. -/
def FgSpecAl [Host] (sym : Label) (rt : Runtime) (S size : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! sym) (FgPreAl rt S size σ) fun m ↦ FgPostAl (reg m .r8).toNat rt S size σ m

/-- `finish_grow`'s precondition as `do_reserve_and_handle` calls it, for the alignment `al` it
passes: as `FgPre`, with R8 the alignment `al` (positive, of any size) and the new capacity (RCX)
at least the old one (RSI), so that the old block fits in the new one. -/
def FgPreQ [Kraken.Labels] (al : Nat) (rt : Runtime) (S size : Nat) (σ : RtState)
    (m : MachineData) : Prop :=
  let out := reg m .rdi
  m.df = false ∧ RtPre rt S σ m ∧ (0 < al ∧ (reg m .r8).toNat = al) ∧ (reg m .r9).toNat = size ∧
    (8 ≤ nbOf size m ∧ (hdr m).cap.toNat ≤ (reg m .rcx).toNat) ∧ BlocksLive σ m.dmem (old size m) ∧
    Mapped m.dmem out 24 ∧ NoWrap out 24 ∧ Apart out 24 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
    (∀ i < 24, ¬σ.own (out + BitVec.ofNat 64 i)) ∧
    (∀ r ∈ old size m, Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧ Apart r.1 r.2 out 24) ∧
    GotApart out 24

/-- `finish_grow`'s postcondition for the alignment `al`: `FgPostAl al`, and a new block (the
tag `0`) aligned to `al`. -/
def FgPostQ [Kraken.Labels] (al : Nat) (rt : Runtime) (S size : Nat) (σ : RtState)
    (m m' : MachineData) : Prop :=
  FgPostAl al rt S size σ m m' ∧
    (word m'.dmem (reg m .rdi) = 0#64 → (word m'.dmem (reg m .rdi + 8#64)).toNat % al = 0)

/-- **`finish_grow`'s contract for the alignment `al`**, at the copy `sym`, for every runtime
state: the one `do_reserve_and_handle`'s proof calls it under (`Reserve.entry_stepR`). -/
def FgSpecQ [Host] (sym : Label) (rt : Runtime) (S size al : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! sym) (FgPreQ al rt S size σ) (FgPostQ al rt S size σ)

end

/-- `FgPre` is `FgPreAl` for a new block of at least `8` bytes. -/
theorem FgPre.al [Kraken.Labels] {rt : Runtime} {S size : Nat} {σ : RtState} {m : MachineData}
    (h : FgPre rt S size σ m) : FgPreAl rt S size σ m := by
  obtain ⟨hdf, hrt, ha, h9, h8, hrest⟩ := h
  exact ⟨hdf, hrt, ha, h9, by omega, hrest⟩

/-- **`FgSpec` from `FgSpecAl`.** -/
theorem fgSpec_of_al [Host] {sym : Label} {rt : Runtime} {S size : Nat}
    (h : FgSpecAl sym rt S size) : FgSpec sym rt S size := fun σ m hpre => h σ m hpre.al

/-- `FgPreQ al` is `FgPre` for an alignment of at most `8`. -/
theorem FgPreQ.fgPre [Kraken.Labels] {al : Nat} {rt : Runtime} {S size : Nat} {σ : RtState}
    {m : MachineData} (h : FgPreQ al rt S size σ m) (h8 : al ≤ 8) : FgPre rt S size σ m := by
  obtain ⟨hdf, hrt, ⟨h0, hr8⟩, h9, ⟨hnb, -⟩, hrest⟩ := h
  exact ⟨hdf, hrt, ⟨by omega, by omega⟩, h9, hnb, hrest⟩

/-- **`FgSpecQ` from `FgSpec`** for an alignment dividing `8`: a new block of at least `8` bytes
is aligned as `malloc`'s, so to `8`. -/
theorem fgSpecQ_of_fgSpec [Host] {sym : Label} {rt : Runtime} {S size al : Nat}
    (h : FgSpec sym rt S size) (hal : al ∣ 8) : FgSpecQ sym rt S size al := fun σ m hpre => by
  have h8 : 8 ≤ nbOf size m := hpre.2.2.2.2.1.1
  have hr8 : (reg m .r8).toNat = al := hpre.2.2.1.2
  refine (h σ m (hpre.fgPre (Nat.le_of_dvd (by decide) hal))).mono fun st hst => ?_
  obtain ⟨hpc, hrsp, hq⟩ := hst
  refine ⟨hpc, hrsp, by rwa [hr8] at hq, fun hw => ?_⟩
  obtain ⟨-, σ', -, -, ⟨hw1, -⟩ | ⟨-, -, -, hma, -⟩⟩ := hq
  · exact absurd (hw.symm.trans hw1) (by decide)
  · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hal (Nat.dvd_of_mod_eq_zero (hma 3 (by decide) h8)))

/-! ## Arithmetic -/

theorem rsp_sub {x : BitVec 64} {n : Nat} (h : n ≤ x.toNat) :
    (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have : n < 2 ^ 64 := by have := x.isLt; omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
  omega

theorem add_ofNat_sub (b : BitVec 64) (i : Nat) :
    (b + BitVec.ofNat 64 i - b).toNat = i % 2 ^ 64 := by
  rw [show b + BitVec.ofNat 64 i - b = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]

/-- An address in a range that does not wrap. -/
theorem inRange_nat {b a : BitVec 64} {n : Nat} (hb : NoWrap b n) :
    InRange b n a ↔ b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n := inRange_iff hb

/-- Byte `i` of a range that does not wrap. -/
theorem toNat_off {b : BitVec 64} {n i : Nat} (hb : NoWrap b n) (hi : i < n) :
    (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
  unfold NoWrap at hb
  exact toNat_add_ofNat b i (by omega)

/-- What is not data memory later was not at the entry. -/
theorem unm_of_kept {m0 : MachineData} {d : DataMem} (hk : Kept m0.dmem d) {a : BitVec 64}
    (h : (d.get? a).isNone) : Unm m0 a := by
  unfold Unm
  cases h0 : m0.dmem.get? a with
  | none => rfl
  | some _ =>
    have := hk a (by rw [h0]; rfl)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- Regions that do not wrap, are data memory and are pairwise apart are well formed. -/
theorem wfro_of {env : Env} (hn : ∀ x ∈ env.regions, NoWrap x.1 x.2)
    (hm : ∀ x ∈ env.regions, Mapped env.mem0 x.1 x.2)
    (hp : env.regions.Pairwise fun x y => Apart x.1 x.2 y.1 y.2) : env.WFRo where
  noWrap r b n h := hn _ (List.mem_of_getElem? h)
  mapped r b n h := hm _ (List.mem_of_getElem? h)
  disjointOf r r' b b' n n' _ hne h h' := by
    obtain ⟨hr, hx⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨hr', hx'⟩ := List.getElem?_eq_some_iff.mp h'
    rw [List.pairwise_iff_getElem] at hp
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hp r r' hr hr' hlt
      rw [hx, hx'] at this
      exact this
    · have := hp r' r hr' hr hlt
      rw [hx, hx'] at this
      unfold Apart at this
      simp only at this
      omega

/-- The word whose bytes are `x`'s is `x`. -/
theorem word_of_bytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : word d a = x := by
  unfold word
  rw [loadInt_of_get? d a 8 (byteOf x) h]
  have := ofBytes_byteOf x 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  simp only [Option.getD_some, this]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt x.isLt]

/-- A word a leaf wrote. -/
theorem word_at [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r : Nat} {b : BitVec 64} {n off : Nat} {v : Sym} (hb : env.regions[r]? = some (b, n))
    (hoff : off + 8 ≤ n) (hw : ∀ t < 8, findWrite r (off + t) S.mem = some (v, t)) :
    word m.dmem (b + BitVec.ofNat 64 off) = v.eval env := by
  apply word_of_bytes
  intro t ht
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb (off + t) (by omega)]
  unfold memByte
  rw [hw t ht]

/-! ## The function's memory -/

section
variable [Host] {k : Nat} {rt : Runtime} {F S Sr size : Nat} {σ0 : RtState} {m0 : MachineData}
  {ρ : Label → Label}

/-! The lemmas but the steps serve every copy whose frame is `F` bytes: RSP is `F` bytes below the
entry's at its calls, the cuts' region 0 the frame and the return address (`frameRs`). -/

/-- The function's outer memory: the runtime's at the entry, the stack below the frame, the old
block. -/
def Out (F : Nat) (σ0 : RtState) (S size : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - F) a ∨ InRegions (old size m0) a

/-- A byte the function owns at the entry: data memory, not outer memory. -/
def Ent (F : Nat) (σ0 : RtState) (S size : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬Out F σ0 S size m0 a

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The regions of every cut: the frame, `out`, the GOT slots of `malloc` and `realloc`. -/
def frameRs (F : Nat) (m0 : MachineData) : List Region :=
  [(rspOf m0 - BitVec.ofNat 64 F, F + 8), (reg m0 .rdi, 24), (gotAddr "malloc", 8),
    (gotAddr "realloc", 8)]

/-- The old block does not wrap. -/
theorem old_noWrap (hpre : FgPreAl rt S size σ0 m0) {r : Region} (hr : r ∈ old size m0) :
    NoWrap r.1 r.2 := (hpre.2.2.2.2.2.1 r hr).2.2

omit [Host] in
/-- `malloc` and `realloc` are runtime functions. -/
theorem fgGot_sub : ["malloc", "realloc"].Sublist runtimeSyms := by decide

/-- **The GOT slots of `malloc` and `realloc`** (`RtPre.gotAt`): they hold their functions, do not
wrap, are apart from each other, from the stack and from `out`, and are not the runtime's; the old
block, a live one, holds no byte of a runtime's slot. -/
theorem got (hpre : FgPreAl rt S size σ0 m0) :
    (GotAt m0 S [(reg m0 .rdi, 24)] ["malloc", "realloc"] ∧
      ∀ l ∈ ["malloc", "realloc"], ∀ i < 8, ¬σ0.own (gotAddr l + BitVec.ofNat 64 i)) ∧
    ∀ l ∈ runtimeSyms, ∀ i < 8, ∀ r ∈ old size m0, ¬InRange r.1 r.2 (gotAddr l + BitVec.ofNat 64 i) :=
  ⟨hpre.2.1.gotAt fgGot_sub fun x hx => by
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨hpre.2.2.2.2.2.2.2.1, Nat.succ_pos 23, hpre.2.2.2.2.2.2.2.2.2.2.2⟩,
    fun l hl i hi r hr => hpre.2.1.2.2.2.2.1.2.1 r (hpre.2.2.2.2.2.1 r hr).1 l hl i hi⟩

/-- **A byte is the function's** when it is data memory, not the runtime's, not in the stack
below the frame and not in the old block. -/
theorem ent_of (hpre : FgPreAl rt S size σ0 m0) {a : BitVec 64} (hmap : (m0.dmem.get? a).isSome)
    (hown : ¬σ0.own a)
    (hst : ¬((rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - F))
    (hold : ∀ r ∈ old size m0, ¬(r.1.toNat ≤ a.toNat ∧ a.toNat < r.1.toNat + r.2)) :
    Ent F σ0 S size m0 a := by
  have hS0 := hpre.2.1.1.1
  refine ⟨hmap, fun h => h.elim hown fun h => h.elim (fun hb => hst ?_) fun ⟨r, hr, hin⟩ => ?_⟩
  · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hb
    omega
  · exact hold r hr ((inRange_nat (old_noWrap hpre hr)).mp hin)

/-- An address of the stack and the return address is apart from the old block. -/
theorem stack_not_old (hpre : FgPreAl rt S size σ0 m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    ∀ r ∈ old size m0, ¬(r.1.toNat ≤ a.toNat ∧ a.toNat < r.1.toNat + r.2) := by
  intro r hr ha
  have hap := (hpre.2.2.2.2.2.2.2.2.2.2.1 r hr).1
  unfold Apart at hap
  rw [rsp_sub hpre.2.1.1.1] at hap
  omega

/-- The stack's bytes, the return address's included, are data memory and not the runtime's. -/
theorem stack_ok (hpre : FgPreAl rt S size σ0 m0) {a : BitVec 64}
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

/-- **The regions of the cuts are the function's**, do not wrap and are pairwise apart. -/
theorem frame_facts (hpre : FgPreAl rt S size σ0 m0) (hS : F ≤ S) :
    (∀ x ∈ frameRs F m0, NoWrap x.1 x.2 ∧ ∀ i < x.2, Ent F σ0 S size m0 (x.1 + BitVec.ofNat 64 i)) ∧
      (frameRs F m0).Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -⟩, -, -, -, -, hmo, hnwo, hapo, hono, -⟩ := id hpre
  obtain ⟨⟨hgot, hgown⟩, hgold⟩ := got hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hloF := rsp_sub (x := rspOf m0) (n := F) (by omega)
  obtain ⟨hbm, hnwm, hapm, harm⟩ := hgot.1 "malloc" (by simp)
  obtain ⟨hbr, hnwr, hapr, harr⟩ := hgot.1 "realloc" (by simp)
  have hmr := hgot.2
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, List.Pairwise.nil, and_true] at hmr
  have hom := harm (reg m0 .rdi, 24) (by simp)
  have hor := harr (reg m0 .rdi, 24) (by simp)
  unfold Apart at hapo hapm hapr hom hor hmr
  unfold NoWrap at hnwo hnwm hnwr
  rw [hlo] at hapo hapm hapr
  simp only at hom hor
  -- each region's bytes
  have hslot : ∀ l ∈ ["malloc", "realloc"], ∀ i < 8,
      Ent F σ0 S size m0 (gotAddr l + BitVec.ofNat 64 i) := by
    intro l hl i hi
    obtain ⟨-, hnw, hap, -⟩ := hgot.1 l hl
    have ht := toNat_off hnw hi
    unfold Apart at hap
    rw [hlo] at hap
    refine ent_of hpre (GotAt.mapped hgot hl i hi) (hgown l hl i hi) (by omega) fun r hr hin =>
      hgold l (fgGot_sub.subset hl) i hi r hr ((inRange_nat (old_noWrap hpre hr)).mpr hin)
  refine ⟨?_, ?_⟩
  · simp only [frameRs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by unfold NoWrap; rw [hloF]; omega, fun i hi => ?_⟩, ⟨hnwo, fun i hi => ?_⟩,
      ⟨hnwm, hslot "malloc" (by simp)⟩, ⟨hnwr, hslot "realloc" (by simp)⟩⟩
    · have ht : (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - F + i := by
        rw [toNat_add_ofNat _ _ (by omega), hloF]
      obtain ⟨hm, ho⟩ := stack_ok hpre (a := rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i)
        (by omega) (by omega)
      exact ent_of hpre hm ho (by omega) (stack_not_old hpre (by omega) (by omega))
    · have ht := toNat_off hnwo hi
      refine ent_of hpre (hmo i hi) (hono i hi) (by omega) fun r hr hin => ?_
      have := (hpre.2.2.2.2.2.2.2.2.2.2.1 r hr).2
      unfold Apart at this
      omega
  · simp only [frameRs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Apart, List.Pairwise.nil, and_true, false_implies,
      implies_true]
    rw [hloF]
    have := Nat.sub_add_cancel hS0
    have := Nat.sub_add_cancel (show F ≤ (rspOf m0).toNat by omega)
    omega

/-! ## The cuts' regions -/

/-- The entry's ghosts. -/
abbrev g0 (F : Nat) (m0 : MachineData) : Nat → BitVec 64 :=
  entryG m0 F (gotLabs ["malloc", "realloc"])

/-- The entry's regions are `frameRs`. -/
theorem entry_regions (F ret : Nat) (m0 : MachineData) :
    (fgEntry F ret).regions (g0 F m0) = frameRs F m0 := by
  show [(g0 F m0 17, F + 8), (g0 F m0 5, 24), (g0 F m0 18, 8), (g0 F m0 19, 8)] = _
  have h18 : g0 F m0 18 = gotAddr "malloc" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  have h19 : g0 F m0 19 = gotAddr "realloc" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  rw [h18, h19, g0, entryG_low (by decide), entryG_low (by decide)]
  show [(fixedG m0 F 17, F + 8), (fixedG m0 F Reg64.rdi.idx, 24), _, _] = _
  rw [fixedG_reg]
  rfl

/-- **The regions of a cut inside the function** are `frameRs`: the frame and `out` at the ghosts
the entry fixed, the slots at their labels. -/
theorem mid_regions {regs : List (Reg64 × Sym)} {words : List Write} {i ret : Nat}
    {rax : List (Reg64 × Sym)} {O : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F O H (fgMid F regs words i ret rax) P g st) :
    (fgMid F regs words i ret rax).regions g = frameRs F m0 := by
  have h18 := hA.m.labels (gotLabel "malloc") 2 rfl
  have h19 := hA.m.labels (gotLabel "realloc") 3 rfl
  have hb2 : ((fgMid F regs words i ret rax).envAt k g st.data).base 2 = g 18 :=
    Env.base_eq (env := (fgMid F regs words i ret rax).envAt k g st.data) (b := g 18) (n := 8) rfl
  have hb3 : ((fgMid F regs words i ret rax).envAt k g st.data).base 3 = g 19 :=
    Env.base_eq (env := (fgMid F regs words i ret rax).envAt k g st.data) (b := g 19) (n := 8) rfl
  rw [hb2] at h18
  rw [hb3] at h19
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 F := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  show [(g 17, F + 8), (g 5, 24), (g 18, 8), (g 19, 8)] = _
  rw [h17, h18, h19, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
  rfl

/-- The regions of an environment that are `frameRs` are the function's bytes. -/
theorem regions_ent (hpre : FgPreAl rt S size σ0 m0) (hS : F ≤ S) {rs : List Region}
    (he : rs = frameRs F m0) {r : Nat} {b : BitVec 64} {n : Nat} (h : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, Ent F σ0 S size m0 (b + BitVec.ofNat 64 i) := by
  rw [he] at h
  exact (frame_facts hpre hS).1 _ (List.mem_of_getElem? h)

/-- The entry is well formed. -/
theorem entry_wf (hpre : FgPreAl rt S size σ0 m0) (hS : F ≤ S) (ret : Nat) :
    ((fgEntry F ret).envAt k (g0 F m0) m0).WFRo := by
  have he : ((fgEntry F ret).envAt k (g0 F m0) m0).regions = frameRs F m0 := entry_regions F ret m0
  obtain ⟨h1, h2⟩ := frame_facts hpre hS
  exact wfro_of (by rw [he]; exact fun x hx => (h1 x hx).1)
    (by rw [he]; exact fun x hx i hi => ((h1 x hx).2 i hi).1) (by rw [he]; exact h2)

/-- **The entry.** -/
theorem entry_at (hpre : FgPreAl rt S size σ0 m0) (hS : F ≤ S) (ret : Nat) :
    At2 k m0 F (Out F σ0 S size m0) NoH (fgEntry F ret) (fun _ d => d.df = false) (g0 F m0)
      ⟨m0, Host.addrOf k⟩ :=
  At2.entry2 (rest := [(5, 24)]) (labs := gotLabs ["malloc", "realloc"])
    (lw := gotWords 1 ["malloc", "realloc"]) (ret := ret) (ro := gotRo 1 2) (entry_wf hpre hS ret)
    (entryGot_words (rest := [(5, 24)]) (syms := ["malloc", "realloc"]) (ret := ret) (k := k)
      (fun _ hl _ hi => (got hpre).1.1.byte hl hi))
    (fun _ _ _ hr i hi => (regions_ent hpre hS (entry_regions F ret m0) hr).2 i hi |>.2) hpre.1

/-! ## Facts across the cuts -/

/-- The ghosts of the arguments. -/
theorem ghosts {g : Nat → BitVec 64} (hpre : FgPreAl rt S size σ0 m0) (hf : Fixed m0 F g) :
    (0 < (g 8).toNat ∧ (g 8).toNat ≤ 8 ∧ (g 8).toNat ≤ nbOf size m0) ∧
      (g 9).toNat * (g 2).toNat = nbOf size m0 ∧
      g 4 = reg m0 .rsi ∧ g 3 = reg m0 .rdx ∧ g 5 = reg m0 .rdi := by
  refine ⟨?_, ?_, hf.regs .rsi, hf.regs .rdx, hf.regs .rdi⟩
  · rw [show g 8 = reg m0 .r8 from hf.regs .r8]
    exact ⟨hpre.2.2.1.1, hpre.2.2.1.2, hpre.2.2.2.2.1⟩
  · rw [show g 9 = reg m0 .r9 from hf.regs .r9, show g 2 = reg m0 .rcx from hf.regs .rcx,
      hpre.2.2.2.1]
    rfl

/-- The runtime at `σ1` in `d`: its invariant, its live blocks apart from its memory and mapped,
its GOT slots, its memory what it owned at the entry, was not data memory then or is the old
block. -/
def RtAt (rt : Runtime) (σ0 : RtState) (size : Nat) (m0 : MachineData) (σ1 : RtState)
    (d : MachineData) : Prop :=
  rt.Inv σ1 d.dmem ∧ LiveApart σ1 d.dmem ∧ GotSlots σ1 d.dmem ∧
    ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a ∨ InRegions (old size m0) a

/-- Before `malloc`: the capacity is `0`, the size passed its test, the runtime's memory and GOT
slots as at the entry, the hole as at the entry. -/
def MalP (rt : Runtime) (σ0 : RtState) (size : Nat) (m0 : MachineData)
    (_g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ reg m0 .rsi = 0 ∧ nbOf size m0 + (reg m0 .r8).toNat ≤ 2 ^ 63 ∧ rt.Inv σ0 d.dmem ∧
    GotSlots σ0 d.dmem ∧ HoleKept m0 d

/-- After the allocator: the hole as at the entry; RAX (ghost 20) null and the live blocks
unchanged, or the new block. -/
def PostP (rt : Runtime) (σ0 : RtState) (S size : Nat) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ nbOf size m0 + (reg m0 .r8).toNat ≤ 2 ^ 63 ∧ HoleKept m0 d ∧
    ∃ σ1, RtAt rt σ0 size m0 σ1 d ∧
    ((g 20 = 0 ∧ σ1.live = σ0.live) ∨ (g 20 ≠ 0 ∧ MallocAligned (nbOf size m0) (g 20) ∧
      Handed S σ0 σ1 (InRegions (old size m0)) m0 d (g 20) (nbOf size m0) ∧
      BytesAt d.dmem (g 20)
        (bytesOf m0.dmem (hdr m0).ptr (min (size * (hdr m0).cap.toNat) (nbOf size m0))) ∧
      σ1.live = (g 20, nbOf size m0) :: (old size m0).foldl List.erase σ0.live))

/-- A byte the runtime owned, that was not data memory or that is the old block is not on the
stack. -/
theorem not_stack (hpre : FgPreAl rt S size σ0 m0) {a : BitVec 64}
    (h : σ0.own a ∨ Unm m0 a ∨ InRegions (old size m0) a)
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : False := by
  obtain ⟨hm, ho⟩ := stack_ok hpre h1 h2
  rcases h with h | h | ⟨r, hr, hin⟩
  · exact ho h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · exact stack_not_old hpre h1 h2 r hr ((inRange_nat (old_noWrap hpre hr)).mp hin)

omit [Host] in
/-- **Writes to the function's bytes leave the hole alone**: they are data memory at the entry. -/
theorem holeKept_ent {d d' : MachineData} {W : BitVec 64 → Prop} (h : HoleKept m0 d)
    (hso : SameOutside d.dmem d'.dmem W) (hW : ∀ a, W a → Ent F σ0 S size m0 a) : HoleKept m0 d' :=
  fun p hp hn => by
    rw [hso p fun hw => by
      have := (hW p hw).1
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this]
    exact h p hp hn

omit [Host] in
/-- Such a byte is not the function's. -/
theorem not_ent {a : BitVec 64} (h : σ0.own a ∨ Unm m0 a ∨ InRegions (old size m0) a)
    (he : Ent F σ0 S size m0 a) : False := by
  rcases h with h | h | h
  · exact he.2 (.inl h)
  · have := he.1; unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
  · exact he.2 (.inr (.inr h))

/-- **A callee's stack**: entered with RSP F bytes below the entry's, its `Sr` bytes and return
address are the function's outer stack and frame. -/
theorem rtpre_callee (hpre : FgPreAl rt S size σ0 m0) (hS : Sr + F ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F) (hk : Kept m0.dmem d.dmem)
    (hinv : rt.Inv σ0 d.dmem) (hgs : GotSlots σ0 d.dmem) : RtPre rt Sr σ0 d := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, hla, -, -, hoff⟩ := hpre.2.1
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hF := rsp_sub (x := rspOf m0) (n := F) (by omega)
  have hin : ∀ a, scratchRet d Sr a → scratchRet m0 S a := fun a ha => by
    unfold scratchRet at ha ⊢
    rw [hd] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 F - BitVec.ofNat 64 Sr).toNat =
        (rspOf m0).toNat - F - Sr := by rw [rsp_sub (by omega), hF]
    rw [inRange_iff (by omega), h3] at ha
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  refine ⟨⟨by rw [hd, hF]; omega, by rw [hd, hF]; omega, fun i hi => ?_⟩, hinv,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun a ha ho => ?_, hgs, fun l hl i hi h => hoff l hl i hi (hin _ h)⟩
  · have := hk _ (hmap (S - F - Sr + i) (by omega))
    have he : rspOf m0 - BitVec.ofNat 64 F - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i =
        rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - F - Sr + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), hF]; omega), rsp_sub (by omega), hF,
        toNat_add_ofNat _ _ (by omega), hlo]
      omega
    rw [hd, he]
    exact this
  · unfold scratchRet at ha
    rw [hd] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 F - BitVec.ofNat 64 Sr).toNat =
        (rspOf m0).toNat - F - Sr := by rw [rsp_sub (by omega), hF]
    rw [inRange_iff (by omega), h3] at ha
    exact (stack_ok hpre (a := a) (by omega) (by omega)).2 ho

/-- **The old block is off a callee's stack**: entered with RSP `F` bytes below the entry's, the
callee's `Sr` bytes and return address are in the function's stack, which the old block is apart
from. -/
theorem old_not_scratch (hpre : FgPreAl rt S size σ0 m0) (hS : Sr + F ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F) {r : Region} (hr : r ∈ old size m0) :
    ∀ i < r.2, ¬ scratchRet d Sr (r.1 + BitVec.ofNat 64 i) := by
  intro i hi ha
  have hS0 := hpre.2.1.1.1
  have hS1 := hpre.2.1.1.2.1
  have hF := rsp_sub (x := rspOf m0) (n := F) (by omega)
  unfold scratchRet at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 F - BitVec.ofNat 64 Sr).toNat =
      (rspOf m0).toNat - F - Sr := by rw [rsp_sub (by omega), hF]
  rw [inRange_iff (by omega), h3] at ha
  have hoff := toNat_off (old_noWrap hpre hr) hi
  exact stack_not_old hpre (a := r.1 + BitVec.ofNat 64 i) (by omega) (by omega) r hr
    (by rw [hoff]; omega)

/-- A callee's scratch stack is the function's outer memory. -/
theorem scratch_out (hpre : FgPreAl rt S size σ0 m0) (hS : Sr + F ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F) {a : BitVec 64} (ha : scratch d Sr a) :
    Out F σ0 S size m0 a := by
  have hS0 := hpre.2.1.1.1
  have hF := rsp_sub (x := rspOf m0) (n := F) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 F - BitVec.ofNat 64 Sr).toNat =
      (rspOf m0).toNat - F - Sr := by rw [rsp_sub (by omega), hF]
  rw [inRange_iff (by omega), h3] at ha
  refine .inr (.inl ?_)
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **A block an allocator handed out** to a callee entered F bytes below is one handed out to
the function. -/
theorem handed_up (hpre : FgPreAl rt S size σ0 m0) {G : BitVec 64 → Prop}
    (hG : ∀ a, G a → InRegions (old size m0) a) {σ1 : RtState} {d1 d2 : MachineData}
    (hk1 : Kept m0.dmem d1.dmem) {q : BitVec 64} {n : Nat} (h : Handed Sr σ0 σ1 G d1 d2 q n) :
    Handed S σ0 σ1 (InRegions (old size m0)) m0 d2 q n := by
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨h1, h2, -⟩ := h.2.2 i hi
  have h1' : σ0.own (q + BitVec.ofNat 64 i) ∨ Unm m0 (q + BitVec.ofNat 64 i) ∨
      InRegions (old size m0) (q + BitVec.ofNat 64 i) :=
    h1.elim .inl fun h => h.elim (fun h => .inr (.inl (unm_of_kept hk1 h))) fun h => .inr (.inr (hG _ h))
  refine ⟨h1'.elim .inl fun h => h.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr h)), h2,
    fun hs => ?_⟩
  have hS0 := hpre.2.1.1.1
  have hS1 := hpre.2.1.1.2.1
  unfold scratchRet at hs
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hs
  exact not_stack hpre h1' (by omega) (by omega)

/-- `RtPost` with a larger gift. -/
theorem rtpost_mono {rt : Runtime} {S : Nat} {σ σ' : RtState} {G G' : BitVec 64 → Prop}
    {m m' : MachineData} (h : RtPost rt S σ σ' G m m') (hG : ∀ a, G a → G' a) :
    RtPost rt S σ σ' G' m m' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.mono fun a h => h.imp_right (Or.imp_right (Or.imp_left (hG a))),
    fun a ha => (h.2.2.2.2.1 a ha).imp_right (Or.imp_right (hG a)), h.2.2.2.2.2⟩

/-- The ranges a cut's walk may write: in the frame and the return address, or in `out`. -/
def okq (F : Nat) (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ F + 8)) || (q.1 == 1 && decide (q.2.2 ≤ 24))

/-- A byte a walk wrote is the function's. -/
theorem inLim_ent (hpre : FgPreAl rt S size σ0 m0) (hS : F ≤ S) {env : Env}
    (he : env.regions = frameRs F m0) {L : List (Nat × Nat × Nat)} (hL : L.all (okq F) = true)
    {a : BitVec 64} (h : InLim env L a) : Ent F σ0 S size m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  have hsz : q.2.2 ≤ sz := by
    rw [he] at hb
    rcases q with ⟨_ | _ | r, lo, hi⟩ <;> dsimp only at hq' ⊢ <;> simp [okq] at hq' <;>
      simp [frameRs] at hb <;> omega
  obtain ⟨hnw, hent⟩ := regions_ent hpre hS he hb
  unfold NoWrap at hnw
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  exact hent i hi

/-- A byte the walk wrote, in the frame's first F bytes or in `out`, is on the scratch stack or
in `out`. -/
theorem inLim_out (hS0 : S ≤ (rspOf m0).toNat) (hS : F ≤ S) (hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    (hnwo : NoWrap (reg m0 .rdi) 24) {env : Env} (he : env.regions = frameRs F m0)
    {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q => (q.1 == 0 && decide (q.2.2 ≤ F)) || (q.1 == 1 && decide (q.2.2 ≤ 24))) = true)
    {a : BitVec 64} (h : InLim env L a) : scratch m0 S a ∨ InRange (reg m0 .rdi) 24 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  have hF := rsp_sub (x := rspOf m0) (n := F) (by omega)
  rw [he] at hb
  rcases q with ⟨_ | _ | r, lo, hi⟩ <;> simp at hq' <;> simp [frameRs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inl ?_
    unfold scratch
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    simp only at h1 h2
    rw [hF] at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inr ?_
    rw [inRange_nat hnwo]
    simp only at h1 h2
    omega

/-- A byte the walk wrote, in the frame or in `out`, is on the stack, the return address
included, or in `out`. -/
theorem inLim_ret (hS0 : S ≤ (rspOf m0).toNat) (hS : F ≤ S) (hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64)
    (hnwo : NoWrap (reg m0 .rdi) 24) {env : Env} (he : env.regions = frameRs F m0)
    {L : List (Nat × Nat × Nat)} (hL : L.all (okq F) = true) {a : BitVec 64} (h : InLim env L a) :
    scratchRet m0 S a ∨ InRange (reg m0 .rdi) 24 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  have hF := rsp_sub (x := rspOf m0) (n := F) (by omega)
  rw [he] at hb
  rcases q with ⟨_ | _ | r, lo, hi⟩ <;> simp [okq] at hq' <;> simp [frameRs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inl ?_
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    simp only at h1 h2
    rw [hF] at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inr ?_
    rw [inRange_nat hnwo]
    simp only at h1 h2
    omega

/-- A byte a walk wrote is no byte of the runtime's GOT slots: the stack and `out` hold none. -/
theorem inLim_not_got (hpre : FgPreAl rt S size σ0 m0) (hS : F ≤ S) {env : Env}
    (he : env.regions = frameRs F m0) {L : List (Nat × Nat × Nat)} (hL : L.all (okq F) = true) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim env L (gotAddr l + BitVec.ofNat 64 i) := by
  intro l hl i hi h
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -, -, -, -, hoff⟩, -, -, -, -, -, hnwo, -, -, -, hga⟩ := id hpre
  rcases inLim_ret hS0 hS hS1 hnwo he hL h with h | h
  · exact hoff l hl i hi h
  · exact hga l hl i hi h

/-- The runtime's GOT slots across a walk's writes. -/
theorem gotSlots_write (hpre : FgPreAl rt S size σ0 m0) (hS : F ≤ S) {env : Env}
    (he : env.regions = frameRs F m0) {L : List (Nat × Nat × Nat)} (hL : L.all (okq F) = true)
    {σ : RtState} {d d' : DataMem} (hg : GotSlots σ d) (hso : SameOutside d d' (InLim env L)) :
    GotSlots σ d' :=
  ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hg hso (inLim_not_got hpre hS he hL)

/-- `RtAt` across writes to the function's bytes, none of the runtime's GOT slots. -/
theorem RtAt.frame {σ1 : RtState} {d d' : MachineData} (hrt : RtAt rt σ0 size m0 σ1 d)
    {W : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hW : ∀ a, W a → Ent F σ0 S size m0 a)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬W (gotAddr l + BitVec.ofNat 64 i)) :
    RtAt rt σ0 size m0 σ1 d' :=
  ⟨rt.inv_frame σ1 _ _ hrt.1 fun a ha => hso a fun hw => not_ent (hrt.2.2.2 a ha) (hW a hw),
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk, ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2.1 hso hgot, hrt.2.2.2⟩

/-- The function's return, its contract's. -/
@[expose] def Done (rt : Runtime) (S size : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) :
    Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    FgPostAl (reg m0 .r8).toNat rt S size σ0 m0 st.data

/-- **A `ret` leaf**: the return, DF clear, the runtime at `σ1`, the frame as `RtPost` says; the
leaf wrote only the function's bytes. -/
theorem exit_rt (hpre : FgPreAl rt S size σ0 m0) (hS : F ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {S' : SState} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 F (Out F σ0 S size m0) NoH c P g st) (hreg : c.regions g = frameRs F m0)
    (hm : Match (c.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk F c.toCut S' (.var 16) lim = true)
    (hL : (c.dirty ++ lim).all
      (fun q => (q.1 == 0 && decide (q.2.2 ≤ F)) || (q.1 == 1 && decide (q.2.2 ≤ 24))) = true)
    (hdf : st.data.df = false) {σ1 : RtState} (hrt : RtAt rt σ0 size m0 σ1 st.data) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ st'.data.df = false ∧
      RtAt rt σ0 size m0 σ1 st'.data ∧
      RtPost rt S σ0 σ1 (fun a ↦ InRange (reg m0 .rdi) 24 a ∨ InRegions (old size m0) a) m0
        st'.data ∧
      SameOutside st.data.dmem st'.data.dmem (Ent F σ0 S size m0) ∧ Kept st.data.dmem st'.data.dmem := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  have hokq : (c.dirty ++ lim).all (okq F) = true := by
    rw [List.all_eq_true] at hL ⊢
    intro q hq
    have := hL q hq
    simp only [okq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢
    omega
  have hwl : writesWithin S' lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hso := hm.sameOutside_within hA.wf hwl
  have hlimq : lim.all (okq F) = true := by
    rw [List.all_eq_true] at hokq ⊢
    exact fun q hq => hokq q (List.mem_append_right _ hq)
  have hW : ∀ a, InLim (c.envAt k g st.data) lim a → Ent F σ0 S size m0 a :=
    fun a h => inLim_ent hpre hS hreg hlimq h
  have hrt' := hrt.frame hso (hm.kept_ro hA.wf) hW (inLim_not_got hpre hS hreg hlimq)
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -⟩, -, -, -, -, -, hnwo, -⟩ := id hpre
  refine ⟨h1, h2, hm.df.trans hdf, hrt', ⟨h3, hrt'.1, hrt'.2.1, h4.mono fun a h => ?_,
    fun a ha => ?_, hrt'.2.2.1⟩, hso.mono hW, hm.kept_ro hA.wf⟩
  · rcases h with h | h | h | h
    · rcases inLim_out hS0 hS hS1 hnwo hreg hL h with h | h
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

omit [Host] in
/-- The old block when the capacity is not `0`. -/
theorem old_of_ne (h : reg m0 .rsi ≠ 0) :
    old size m0 = [(reg m0 .rdx, size * (reg m0 .rsi).toNat)] := by
  unfold old VecHdr.block hdr
  simp only [h, ite_false]

omit [Host] in
/-- No old block when the capacity is `0`. -/
theorem old_of_eq (h : reg m0 .rsi = 0) : old size m0 = [] := by
  unfold old VecHdr.block hdr
  simp only [h, ite_true]

/-- **After the allocator**: its contract's result, for a call from a cut with the frame, is the
cut `PostP` after it. -/
theorem post_of_alloc (hpre : FgPreAl rt S size σ0 m0) {G : BitVec 64 → Prop}
    (hG : ∀ a, G a → InRegions (old size m0) a) {d1 d2 : MachineData} {σ1 : RtState}
    (hk1 : Kept m0.dmem d1.dmem) (hpost : RtPost rt Sr σ0 σ1 G d1 d2) (hdf2 : d2.df = false)
    (hb : nbOf size m0 + (reg m0 .r8).toNat ≤ 2 ^ 63) (hh : HoleKept m0 d2) {g : Nat → BitVec 64}
    (hres : (g 20 = 0 ∧ σ1.live = σ0.live) ∨
      (g 20 ≠ 0 ∧ Handed Sr σ0 σ1 G d1 d2 (g 20) (nbOf size m0) ∧
      MallocAligned (nbOf size m0) (g 20) ∧
      BytesAt d2.dmem (g 20)
        (bytesOf m0.dmem (hdr m0).ptr (min (size * (hdr m0).cap.toNat) (nbOf size m0))) ∧
      σ1.live = (g 20, nbOf size m0) :: (old size m0).foldl List.erase σ0.live)) :
    PostP rt σ0 S size m0 g d2 := by
  refine ⟨hdf2, hb, hh, σ1, ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2, fun a ha => ?_⟩, ?_⟩
  · rcases hpost.2.2.2.2.1 a ha with h | h | h
    · exact .inl h
    · exact .inr (.inl (unm_of_kept hk1 h))
    · exact .inr (.inr (hG a h))
  · rcases hres with h | ⟨h0, hH, hal, hby, hl⟩
    · exact .inl h
    · exact .inr ⟨h0, hal, handed_up hpre hG hk1 hH, hby, hl⟩

/-- The size test passed: the size does not overflow and is at most `2^63 - align`. -/
theorem size_ok {env : Env} {g : Nat → BitVec 64} (hv : env.vars = g)
    (hpre : FgPreAl rt S size σ0 m0) (hf : Fixed m0 F g) (h : cOk.eval env = true) :
    nbOf size m0 + (reg m0 .r8).toNat ≤ 2 ^ 63 ∧ (nbytes.eval env).toNat = nbOf size m0 := by
  subst hv
  obtain ⟨⟨-, ha8, -⟩, hg92, -⟩ := ghosts hpre hf
  obtain ⟨h1, h2⟩ := cOk_spec (by omega) h
  rw [hg92, show env.vars 8 = reg m0 .r8 from hf.regs .r8] at h1
  rw [hg92] at h2
  exact ⟨h1, h2⟩

/-- The size, once tested. -/
theorem nbytes_toNat {env : Env} {g : Nat → BitVec 64} (hv : env.vars = g)
    (hpre : FgPreAl rt S size σ0 m0) (hf : Fixed m0 F g)
    (hb : nbOf size m0 + (reg m0 .r8).toNat ≤ 2 ^ 63) :
    (nbytes.eval env).toNat = nbOf size m0 := by
  subst hv
  obtain ⟨-, hg92, -⟩ := ghosts hpre hf
  simp only [nbytes, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
    BitVec.toNat_mul]
  rw [hg92]
  exact Nat.mod_eq_of_lt (by omega)

omit [Host] in
theorem bytesOf_congr {d d' : DataMem} {p : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    NativeRustcX64.bytesOf d' p n = NativeRustcX64.bytesOf d p n := by
  unfold NativeRustcX64.bytesOf
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.mp hi)]

omit [Host] in
/-- The old block's bytes, unchanged by writes to the function's bytes. -/
theorem old_bytes {d : DataMem} {W : BitVec 64 → Prop} (hso : SameOutside m0.dmem d W)
    (hW : ∀ a, W a → Ent F σ0 S size m0 a) (hcap : reg m0 .rsi ≠ 0) {n : Nat}
    (hn : n ≤ size * (reg m0 .rsi).toNat) :
    NativeRustcX64.bytesOf d (reg m0 .rdx) n = NativeRustcX64.bytesOf m0.dmem (reg m0 .rdx) n := by
  refine bytesOf_congr fun i hi => hso _ fun hw => (hW _ hw).2
    (.inr (.inr ⟨(reg m0 .rdx, size * (reg m0 .rsi).toNat), ?_, ?_⟩))
  · rw [old_of_ne hcap]; exact List.mem_singleton_self _
  · show InRange (reg m0 .rdx) (size * (reg m0 .rsi).toNat) _
    unfold InRange
    rw [add_ofNat_sub]
    omega

/-! ## The leaves of a copy

Every copy's walks have `lean_vm_core`'s leaves, at its own directives: each leaf's lemma below
takes the walk's checks (`decide`) on the leaf's state, at the copy's cuts `fgEntry F ret` and
`fgMid F regs words`. -/

/-- The capacity's test: RSI at the entry is `0`. -/
theorem cap_spec (hpre : FgPreAl rt S size σ0 m0) {g : Nat → BitVec 64} (hf : Fixed m0 F g)
    {env : Env} (hv : env.vars = g) {b : Bool} (h : (cZero (.var 4)).eval env = b) :
    b = decide (reg m0 .rsi = 0) := by
  subst hv
  rw [cZero_spec h, ← (ghosts hpre hf).2.2.1]
  rfl

/-- **No dangling block**: a size that passed its test is at least `8`, not `0`. -/
theorem no_dangling (hpre : FgPreAl rt S size σ0 m0) {g : Nat → BitVec 64} (hf : Fixed m0 F g)
    {env : Env} (hv : env.vars = g) (hz : (cZero nbytes).eval env = true)
    (hok : cOk.eval env = true) : False := by
  obtain ⟨-, hn⟩ := size_ok hv hpre hf hok
  have h8n := hpre.2.2.2.2.1
  have ha0 := hpre.2.2.1.1
  rw [of_decide_eq_true (cZero_spec hz).symm] at hn
  simp at hn
  omega

/-- **No `posix_memalign`**: the alignment is at most a size that passed its test. -/
theorem no_posix (hpre : FgPreAl rt S size σ0 m0) {g : Nat → BitVec 64} (hf : Fixed m0 F g)
    {env : Env} (hv : env.vars = g) (hle : cLe.eval env = false) (hok : cOk.eval env = true) :
    False := by
  obtain ⟨-, hn⟩ := size_ok hv hpre hf hok
  have h8 : (env.vars 8).toNat ≤ nbOf size m0 := by rw [hv]; exact (ghosts hpre hf).1.2.2
  have := cLe_spec hle
  rw [hn] at this
  simp at this
  omega

/-- **The entry's edge to the call of `malloc`**, capacity `0`. -/
theorem entry_mal {ret i r : Nat} {regs : List (Reg64 × Sym)} {words : List Write}
    (hpre : FgPreAl rt S size σ0 m0) (hS : F ≤ S)
    (hA : At2 k m0 F (Out F σ0 S size m0) NoH (fgEntry F ret) (fun _ d => d.df = false) (g0 F m0)
      ⟨m0, Host.addrOf k⟩)
    {S' : SState} {st' : MachineState}
    (hm : Match ((fgEntry F ret).envAt k (g0 F m0) m0) S' st'.data)
    (hpc : st'.pc = Host.addrOf (k + i))
    (hcap : (cZero (.var 4)).eval ((fgEntry F ret).envAt k (g0 F m0) m0) = true)
    (hok : cOk.eval ((fgEntry F ret).envAt k (g0 F m0) m0) = true)
    (hwl : writesWithin S' [(0, 0, F)] = true)
    (hedge : edgeOk2 [] (fgEntry F ret) (fgMid F regs words i r []) 4 S' [(0, 0, F)] = true)
    (hcov : ((fgEntry F ret).dirty ++ [(0, 0, F)]).all
      (covered [] [] (fgEntry F ret) (fgMid F regs words i r [])) = true) :
    At2 k m0 F (Out F σ0 S size m0) NoH (fgMid F regs words i r []) (MalP rt σ0 size m0)
      (gOf [] ((fgEntry F ret).envAt k (g0 F m0) m0)) st' := by
  have hreg : ((fgEntry F ret).envAt k (g0 F m0) m0).regions = frameRs F m0 :=
    entry_regions F ret m0
  have hq : [(0, 0, F)].all (okq F) = true := by simp [okq]
  obtain ⟨hb, -⟩ := size_ok rfl hpre hA.fixed hok
  have hc0 : reg m0 .rsi = 0 := of_decide_eq_true (cap_spec hpre hA.fixed rfl hcap).symm
  have hso := hm.sameOutside_within hA.wf hwl
  have hinv : rt.Inv σ0 st'.data.dmem := rt.inv_frame σ0 _ _ hpre.2.1.2.1 fun a ha =>
    hso a fun h => (inLim_ent hpre hS hreg hq h).2 (.inl ha)
  exact hA.next (B := fgMid F regs words i r []) hm hpc (σ := []) (p := 4) (lim := [(0, 0, F)])
    hedge (fresh2_none (Nat.le_refl 4)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => .inl (covered_all (ex := []) (l := (fgEntry F ret).dirty ++ [(0, 0, F)])
      (fun _ _ => rfl) hcov (h.elim id False.elim)))
    ⟨hm.df.trans hA.p, hc0, hb, hinv, gotSlots_write hpre hS hreg hq hpre.2.1.2.2.2.2.1 hso,
      holeKept_ent (.refl m0) hso fun a h => inLim_ent hpre hS hreg hq h⟩

/-- **The entry's call of `realloc`**, capacity not `0`: the old block regrown, at `postR`. -/
theorem entry_realloc {ret : Nat} {regs : List (Reg64 × Sym)} {words : List Write}
    (hre : ReallocSpec rt Sr) (hS : Sr + F ≤ S) (hpre : FgPreAl rt S size σ0 m0)
    (hA : At2 k m0 F (Out F σ0 S size m0) NoH (fgEntry F ret) (fun _ d => d.df = false) (g0 F m0)
      ⟨m0, Host.addrOf k⟩)
    {S' : SState} {st1 : MachineState}
    (hm : Match ((fgEntry F ret).envAt k (g0 F m0) m0) S' st1.data)
    (hpc : Stop.Ok ((fgEntry F ret).envAt k (g0 F m0) m0) k st1 (.call "realloc" ret))
    (hcap : (cZero (.var 4)).eval ((fgEntry F ret).envAt k (g0 F m0) m0) = false)
    (hok : cOk.eval ((fgEntry F ret).envAt k (g0 F m0) m0) = true)
    (hrsp : S'.reg .rsp = some (.ptr 0 0)) (hrdi : S'.reg .rdi = some (.var 3))
    (hrsi : S'.reg .rsi = some nbytes) (hwl : writesWithin S' [(0, 0, F)] = true)
    (hcall : callOk2 [] [(.rax, 20)] [] (fgEntry F ret) (fgMid F regs words ret 0 [(.rax, .var 20)])
      4 S' [(0, 0, F)] [] [] = true)
    (hcov : ((fgEntry F ret).dirty ++ [(0, 0, F)] ++ []).all (covered [] (exOf [(.rax, 20)] [])
      (fgEntry F ret) (fgMid F regs words ret 0 [(.rax, .var 20)])) = true) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 F (Out F σ0 S size m0) NoH
      (fgMid F regs words ret 0 [(.rax, .var 20)]) (PostP rt σ0 S size m0) g' st2) st1 := by
  have hSF : F ≤ S := by omega
  have hreg : ((fgEntry F ret).envAt k (g0 F m0) m0).regions = frameRs F m0 :=
    entry_regions F ret m0
  have hq : [(0, 0, F)].all (okq F) = true := by simp [okq]
  obtain ⟨hb, hn⟩ := size_ok rfl hpre hA.fixed hok
  have hc0 : reg m0 .rsi ≠ 0 := of_decide_eq_false (cap_spec hpre hA.fixed rfl hcap).symm
  have hold := old_of_ne (size := size) hc0
  have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 F := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show ((fgEntry F ret).envAt k (g0 F m0) m0).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := (fgEntry F ret).envAt k (g0 F m0) m0)
      (b := rspOf m0 - BitVec.ofNat 64 F) (n := F + 8) (by rw [hreg]; rfl)]
    exact BitVec.add_zero _
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf hwl
  have hW1 : ∀ a, InLim ((fgEntry F ret).envAt k (g0 F m0) m0) [(0, 0, F)] a →
      Ent F σ0 S size m0 a := fun a h => inLim_ent hpre hSF hreg hq h
  have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hpre.2.1.2.1 fun a ha =>
    hso1 a fun h => (hW1 a h).2 (.inl ha)
  have hPc := rtpre_callee hpre hS hrsp1 hk1 hinv
    (gotSlots_write hpre hSF hreg hq hpre.2.1.2.2.2.2.1 hso1)
  have hrdi1 : reg st1.data .rdi = reg m0 .rdx :=
    (hm.regs .rdi (.var 3) hrdi).trans (ghosts hpre hA.fixed).2.2.2.1
  have hrsi1 : (reg st1.data .rsi).toNat = nbOf size m0 := by
    show (st1.data.regs.get64 .rsi).toNat = _
    rw [hm.regs .rsi nbytes hrsi]; exact hn
  have hl := hpre.2.2.2.2.2.1 (reg m0 .rdx, size * (reg m0 .rsi).toNat) (by rw [hold]; simp)
  have hG : ∀ a, InRange (reg st1.data .rdi) (size * (reg m0 .rsi).toNat) a →
      InRegions (old size m0) a := fun a h =>
    ⟨_, by rw [hold]; exact List.mem_singleton_self _, by rw [← hrdi1]; exact h⟩
  refine Eventually.mono (At2.call hA hm hpc (hre σ0 (size * (reg m0 .rsi).toNat))
    ⟨hPc, by rw [hrdi1]; exact hl.1, by rw [hrdi1]; exact fun i hi => hk1 _ (hl.2.1 i hi),
      by rw [hrdi1]; exact hl.2.2,
      by rw [hrdi1]; exact old_not_scratch hpre hS hrsp1 (r := (reg m0 .rdx, _)) (by rw [hold]; simp),
      by rw [hrsi1]; have := hpre.2.2.2.2.1; have := hpre.2.2.1.1; omega,
      hm.df.trans hA.p⟩ rfl (σ := [])
    (res := [(.rax, 20)]) (resM := []) (p := 4) (lim := [(0, 0, F)]) (clim := []) (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨
      InRange (reg st1.data .rdi) (size * (reg m0 .rsi).toNat) a ∨
      (st1.data.dmem.get? a).isNone)
    hcall ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ1, hcase, hhk⟩, hdf2⟩
  have hpost : RtPost rt Sr σ0 σ1 (InRange (reg st1.data .rdi) (size * (reg m0 .rsi).toNat))
      st1.data st2.data := by
    rcases hcase with ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact rtpost_mono h fun _ h => h.elim
    · exact h
  refine ⟨CallEff.of_rtpost hpost hk1 (fun a h => .inl (.inl h))
      (fun a h => .inl (scratch_out hpre hS hrsp1 h)) (fun a h => .inl (.inr (.inr (hG a h))))
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
    (fun c hc => by cases hc), fresh2_none (Nat.le_refl 4),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => .inl (covered_all (ex := exOf [(.rax, 20)] []) (gC_gok _ _ _ _ _) hcov
      (h.elim id False.elim)), ?_⟩
  · have he := (regions_ent hpre hSF hreg hr).2 i hi
    exact h.elim (fun h => he.2 (.inl h)) fun h => h.elim
      (fun h => he.2 (scratch_out hpre hS hrsp1 h)) fun h => he.2 (.inr (.inr (hG _ h)))
  · refine post_of_alloc hpre hG hk1 hpost hdf2 hb ((holeKept_ent (.refl m0) hso1 hW1).trans hhk) ?_
    show (reg st2.data .rax = 0 ∧ _) ∨ _
    rcases hcase with ⟨h0, -, hlv⟩ | ⟨h0, -, hH, hal, hby, hlv⟩
    · exact .inl ⟨h0, hlv⟩
    · rw [hrsi1] at hH hal hby hlv
      refine .inr ⟨h0, hH, hal, ?_, ?_⟩
      · rw [hrdi1, old_bytes hso1 hW1 hc0 (Nat.min_le_left _ _)] at hby
        exact hby
      · rw [hlv, hrdi1, hold]
        rfl

/-- **The call of `malloc`**, capacity `0`: a new block, at `postM`. -/
theorem mal_call {i r : Nat} {regs : List (Reg64 × Sym)} {words : List Write}
    (hmal : MallocSpec rt Sr) (hS : Sr + F ≤ S) (hpre : FgPreAl rt S size σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out F σ0 S size m0) NoH (fgMid F regs words i r []) (MalP rt σ0 size m0) g st)
    {S' : SState} {st1 : MachineState}
    (hm : Match ((fgMid F regs words i r []).envAt k g st.data) S' st1.data)
    (hpc : Stop.Ok ((fgMid F regs words i r []).envAt k g st.data) k st1 (.call "malloc" r))
    (hrsp : S'.reg .rsp = some (.ptr 0 0)) (hrdi : S'.reg .rdi = some nbytes)
    (hwl : writesWithin S' [(0, 0, F)] = true)
    (hcall : callOk2 [] [(.rax, 20)] [] (fgMid F regs words i r [])
      (fgMid F regs words r 0 [(.rax, .var 20)]) 4 S' [(0, 0, F)] [] [] = true)
    (hcov : ((fgMid F regs words i r []).dirty ++ [(0, 0, F)] ++ []).all
      (covered [] (exOf [(.rax, 20)] []) (fgMid F regs words i r [])
        (fgMid F regs words r 0 [(.rax, .var 20)])) = true) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 F (Out F σ0 S size m0) NoH
      (fgMid F regs words r 0 [(.rax, .var 20)]) (PostP rt σ0 S size m0) g' st2) st1 := by
  have hSF : F ≤ S := by omega
  have hreg : ((fgMid F regs words i r []).envAt k g st.data).regions = frameRs F m0 :=
    mid_regions hA
  have hq : [(0, 0, F)].all (okq F) = true := by simp [okq]
  obtain ⟨hdf, hc0, hb, hinv0, hgs0, hh0⟩ := hA.p
  have hold := old_of_eq (size := size) hc0
  have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 F := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show ((fgMid F regs words i r []).envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := (fgMid F regs words i r []).envAt k g st.data)
      (b := rspOf m0 - BitVec.ofNat 64 F) (n := F + 8) (by rw [hreg]; rfl)]
    exact BitVec.add_zero _
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hso1 := hm.sameOutside_within hA.wf hwl
  have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hinv0 fun a ha =>
    hso1 a fun h => (inLim_ent hpre hSF hreg hq h).2 (.inl ha)
  have hPc := rtpre_callee hpre hS hrsp1 hk1 hinv (gotSlots_write hpre hSF hreg hq hgs0 hso1)
  have hrdi1 : (reg st1.data .rdi).toNat = nbOf size m0 := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hm.regs .rdi nbytes hrdi]
    exact nbytes_toNat rfl hpre hA.fixed hb
  refine Eventually.mono (At2.call hA hm hpc (hmal σ0) ⟨hPc, by
      rw [hrdi1]; have := hpre.2.2.2.2.1; have := hpre.2.2.1.1; omega, hm.df.trans hdf⟩ rfl (σ := [])
    (res := [(.rax, 20)]) (resM := []) (p := 4) (lim := [(0, 0, F)]) (clim := []) (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    hcall ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
  have hpost := hal.1
  have hh2 : HoleKept m0 st2.data :=
    (holeKept_ent hh0 hso1 fun a h => inLim_ent hpre hSF hreg hq h).trans hal.2.2
  refine ⟨CallEff.of_rtpost hpost hk1 (fun a h => .inl (.inl h))
      (fun a h => .inl (scratch_out hpre hS hrsp1 h)) (fun a h => h.elim)
      (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
      (fun r b n hr i hi h => ?_),
    (fun c hc => by cases hc), fresh2_none (Nat.le_refl 4),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => .inl (covered_all (ex := exOf [(.rax, 20)] []) (gC_gok _ _ _ _ _) hcov
      (h.elim id False.elim)), ?_⟩
  · have he := (regions_ent hpre hSF hreg hr).2 i hi
    exact h.elim (fun h => he.2 (.inl h)) fun h => h.elim
      (fun h => he.2 (scratch_out hpre hS hrsp1 h)) fun h => h.elim
  · refine post_of_alloc hpre (G := fun _ => False) (fun _ h => h.elim) hk1 hpost hdf2 hb hh2 ?_
    show (reg st2.data .rax = 0 ∧ _) ∨ _
    rcases hal.2.1 with ⟨h0, hlv⟩ | ⟨h0, hH, hal', hlv⟩
    · exact .inl ⟨h0, hlv⟩
    · rw [hrdi1] at hH hal' hlv
      refine .inr ⟨h0, hH, hal', fun i hi => ?_, ?_⟩
      · simp [hdr, hc0, NativeRustcX64.bytesOf] at hi
      · rw [hlv, hold]
        rfl

/-- **The entry's error**: a size that overflows writes `1` at `out` and returns. -/
theorem entry_err {ret : Nat} (hpre : FgPreAl rt S size σ0 m0) (hS : F ≤ S)
    (hA : At2 k m0 F (Out F σ0 S size m0) NoH (fgEntry F ret) (fun _ d => d.df = false) (g0 F m0)
      ⟨m0, Host.addrOf k⟩)
    {S' : SState} {st' : MachineState}
    (hm : Match ((fgEntry F ret).envAt k (g0 F m0) m0) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval ((fgEntry F ret).envAt k (g0 F m0) m0)))
    (hc : cOk.eval ((fgEntry F ret).envAt k (g0 F m0) m0) = false)
    (hok : exitOk F (fgEntry F ret).toCut S' (.var 16) [(0, 0, F), (1, 0, 24)] = true)
    (hL : ((fgEntry F ret).dirty ++ [(0, 0, F), (1, 0, 24)]).all
      (fun q => (q.1 == 0 && decide (q.2.2 ≤ F)) || (q.1 == 1 && decide (q.2.2 ≤ 24))) = true)
    (hw : ∀ t < 8, findWrite 1 (0 + t) S'.mem = some (.lit 1, t)) :
    Done rt S size σ0 m0 st' := by
  have hreg : ((fgEntry F ret).envAt k (g0 F m0) m0).regions = frameRs F m0 :=
    entry_regions F ret m0
  have hb1 : ((fgEntry F ret).envAt k (g0 F m0) m0).regions[1]? = some (reg m0 .rdi, 24) := by
    rw [hreg]; rfl
  obtain ⟨h1, h2, hdf', -, hpost, hso, -⟩ := exit_rt hpre hS hA hreg hm hpc hok hL hA.p
    (σ1 := σ0) ⟨hpre.2.1.2.1, hpre.2.1.2.2.1, hpre.2.1.2.2.2.2.1, fun a h => .inl h⟩
  have hw1 := word_at hm (r := 1) (off := 0) (v := .lit 1) hb1 (by decide) hw
  rw [BitVec.add_zero] at hw1
  refine ⟨h1, h2, hdf', σ0, hpost, fun a h => .inl h,
    .inl ⟨hw1, rfl, fun hle => ?_, holeKept_ent (.refl m0) hso fun _ h => h⟩⟩
  exfalso
  obtain ⟨-, hg92, -⟩ := ghosts hpre hA.fixed
  have hok' := cOk_of_le (env := (fgEntry F ret).envAt k (g0 F m0) m0) (by
    show (g0 F m0 9).toNat * (g0 F m0 2).toNat + (g0 F m0 8).toNat ≤ 2 ^ 63
    rw [hg92, show g0 F m0 8 = reg m0 .r8 from hA.fixed.regs .r8]
    exact hle)
  exact absurd (hok'.symm.trans hc) (by decide)

/-- **After the allocator, the return**: the error `1` when it failed, else `0` and the block. -/
theorem post_done (hpre : FgPreAl rt S size σ0 m0) (hS : F ≤ S) {regs : List (Reg64 × Sym)}
    {words : List Write} {i : Nat} {g : Nat → BitVec 64}
    {st st' : MachineState} {S' : SState} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 F (Out F σ0 S size m0) NoH (fgMid F regs words i 0 [(.rax, .var 20)])
      (PostP rt σ0 S size m0) g st)
    (hm : Match ((fgMid F regs words i 0 [(.rax, .var 20)]).envAt k g st.data) S' st'.data)
    (hpc : st'.pc =
      Int64.ofBitVec ((Sym.var 16).eval ((fgMid F regs words i 0 [(.rax, .var 20)]).envAt k g st.data)))
    (hok : exitOk F (fgMid F regs words i 0 [(.rax, .var 20)]).toCut S' (.var 16) lim = true)
    (hL : ((fgMid F regs words i 0 [(.rax, .var 20)]).dirty ++ lim).all
      (fun q => (q.1 == 0 && decide (q.2.2 ≤ F)) || (q.1 == 1 && decide (q.2.2 ≤ 24))) = true)
    (hw : (word st'.data.dmem (reg m0 .rdi) = 1#64 ∧ g 20 = 0 ∧
        word st'.data.dmem (reg m0 .rdi + 8#64) = g 8) ∨
      (word st'.data.dmem (reg m0 .rdi) = 0#64 ∧ g 20 ≠ 0 ∧
        word st'.data.dmem (reg m0 .rdi + 8#64) = g 20)) :
    Done rt S size σ0 m0 st' := by
  obtain ⟨hdf, hb, hh, σ1, hrt, hcase⟩ := hA.p
  obtain ⟨h1, h2, hdf', hrt', hpost, hso, hk⟩ :=
    exit_rt hpre hS hA (mid_regions hA) hm hpc hok hL hdf hrt
  have hh' : HoleKept m0 st'.data := holeKept_ent hh hso fun _ h => h
  refine ⟨h1, h2, hdf', σ1, hpost, fun a ha => ?_, ?_⟩
  · rcases hrt'.2.2.2 a ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  rcases hw with ⟨hw, h20, hw8⟩ | ⟨hw0, hq, hw8⟩
  · rcases hcase with ⟨-, hl⟩ | ⟨h0, -⟩
    · refine .inl ⟨hw, hl, fun _ h => ?_, hh'⟩
      rw [hw8, show g 8 = reg m0 .r8 from hA.fixed.regs .r8] at h
      have := hpre.2.2.1.1
      rw [h] at this
      exact absurd this (by decide)
    · exact absurd h20 h0
  rcases hcase with ⟨h0, -⟩ | ⟨-, hal, hH, hby, hl⟩
  · exact absurd h0 hq
  rw [hw8]
  have hbyte : ∀ j < nbOf size m0, ¬Ent F σ0 S size m0 (g 20 + BitVec.ofNat 64 j) := fun j hj he =>
    not_ent (hH.2.2 j hj).1 he
  refine .inr ⟨hw0, hb, hq, hal, ⟨fun j hj => hk _ (hH.1 j hj), hH.2.1, hH.2.2⟩,
    fun j hj => ?_, hl, hh'⟩
  have hj' : j < nbOf size m0 := by
    have := hj
    simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at this
    omega
  rw [hso _ (hbyte j hj')]
  exact hby j hj

/-- **After the allocator, its success**: `0` and the block at `out`. -/
theorem post_ok (hpre : FgPreAl rt S size σ0 m0) (hS : F ≤ S) {regs : List (Reg64 × Sym)}
    {words : List Write} {i : Nat} {g : Nat → BitVec 64} {st st' : MachineState} {S' : SState}
    (hA : At2 k m0 F (Out F σ0 S size m0) NoH (fgMid F regs words i 0 [(.rax, .var 20)])
      (PostP rt σ0 S size m0) g st)
    (hm : Match ((fgMid F regs words i 0 [(.rax, .var 20)]).envAt k g st.data) S' st'.data)
    (hpc : st'.pc =
      Int64.ofBitVec ((Sym.var 16).eval ((fgMid F regs words i 0 [(.rax, .var 20)]).envAt k g st.data)))
    (hz : (SBool.not (cZero (.var 20))).eval
      ((fgMid F regs words i 0 [(.rax, .var 20)]).envAt k g st.data) = true)
    (hok : exitOk F (fgMid F regs words i 0 [(.rax, .var 20)]).toCut S' (.var 16) [(1, 0, 24)] = true)
    (hw0 : ∀ t < 8, findWrite 1 (0 + t) S'.mem = some (.lit 0, t))
    (hw8 : ∀ t < 8, findWrite 1 (8 + t) S'.mem = some (.var 20, t)) :
    Done rt S size σ0 m0 st' := by
  have hreg : ((fgMid F regs words i 0 [(.rax, .var 20)]).envAt k g st.data).regions = frameRs F m0 :=
    mid_regions hA
  have hb1 : ((fgMid F regs words i 0 [(.rax, .var 20)]).envAt k g st.data).regions[1]? =
      some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  simp only [SBool.eval, Bool.not_eq_true'] at hz
  have h20 : g 20 ≠ 0 := of_decide_eq_false (cZero_spec hz).symm
  have h0 := word_at hm (r := 1) (off := 0) (v := .lit 0) hb1 (by decide) hw0
  have h8 := word_at hm (r := 1) (off := 8) (v := .var 20) hb1 (by decide) hw8
  rw [BitVec.add_zero] at h0
  exact post_done hpre hS hA hm hpc hok (by simp [fgMid]) (.inr ⟨h0, h20, h8⟩)

/-- **After the allocator, its failure**: the error `1` at `out`. -/
theorem post_err (hpre : FgPreAl rt S size σ0 m0) (hS : F ≤ S) {regs : List (Reg64 × Sym)}
    {words : List Write} {i : Nat} {g : Nat → BitVec 64} {st st' : MachineState} {S' : SState}
    (hA : At2 k m0 F (Out F σ0 S size m0) NoH (fgMid F regs words i 0 [(.rax, .var 20)])
      (PostP rt σ0 S size m0) g st)
    (hm : Match ((fgMid F regs words i 0 [(.rax, .var 20)]).envAt k g st.data) S' st'.data)
    (hpc : st'.pc =
      Int64.ofBitVec ((Sym.var 16).eval ((fgMid F regs words i 0 [(.rax, .var 20)]).envAt k g st.data)))
    (hz : (SBool.not (cZero (.var 20))).eval
      ((fgMid F regs words i 0 [(.rax, .var 20)]).envAt k g st.data) = false)
    (hok : exitOk F (fgMid F regs words i 0 [(.rax, .var 20)]).toCut S' (.var 16) [(1, 0, 24)] = true)
    (hw0 : ∀ t < 8, findWrite 1 (0 + t) S'.mem = some (.lit 1, t))
    (hw8 : ∀ t < 8, findWrite 1 (8 + t) S'.mem = some (.var 8, t)) :
    Done rt S size σ0 m0 st' := by
  have hreg : ((fgMid F regs words i 0 [(.rax, .var 20)]).envAt k g st.data).regions = frameRs F m0 :=
    mid_regions hA
  have hb1 : ((fgMid F regs words i 0 [(.rax, .var 20)]).envAt k g st.data).regions[1]? =
      some (reg m0 .rdi, 24) := by rw [hreg]; rfl
  simp only [SBool.eval, Bool.not_eq_false'] at hz
  have h0 := word_at hm (r := 1) (off := 0) (v := .lit 1) hb1 (by decide) hw0
  have h8 := word_at hm (r := 1) (off := 8) (v := .var 8) hb1 (by decide) hw8
  rw [BitVec.add_zero] at h0
  exact post_done hpre hS hA hm hpc hok (by simp [fgMid])
    (.inl ⟨h0, of_decide_eq_true (cZero_spec hz).symm, h8⟩)

/-! ## `lean_vm_core`'s steps -/

/-- **The entry's walk**: an overflowing size returns the error; capacity `0` goes to `mal`; else
the call of `realloc`. The `posix_memalign` paths and the dangling block need a size below `8`. -/
theorem entry_step (hp : Placed (code.map (relabel ρ)) k) (hre : ReallocSpec rt Sr)
    (hS : Sr + 80 ≤ S) (hpre : FgPreAl rt S size σ0 m0) :
    Eventually (step1 Host.exe) (fun st' => Done rt S size σ0 m0 st' ∨
      (∃ g', At2 k m0 80 (Out 80 σ0 S size m0) NoH mal (MalP rt σ0 size m0) g' st') ∨
      (∃ g', At2 k m0 80 (Out 80 σ0 S size m0) NoH postR (PostP rt σ0 S size m0) g' st'))
      ⟨m0, Host.addrOf k⟩ := by
  have hS80 : 80 ≤ S := by omega
  have hA := entry_at (k := k) hpre hS80 72
  refine At2.walk hp hA (cuts := [82]) (jt := jumpTable code)
    (run_relabel (jtDirect_jumpTable code noJmpVal_code) wEntry rfl)
    ⟨trivial, trivial, trivial, rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro _ ⟨_, hc, _⟩
    exact (no_dangling hpre hA.fixed rfl hc.1 hc.2.2.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (.inr (.inl ⟨_, entry_mal (regs := midRegs) (words := frameWords) hpre hS80 hA hm
      hpc hc.2.2.1 hc.2.2.2.1 (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩))
  · intro _ ⟨_, hc, _⟩
    exact (no_posix hpre hA.fixed rfl hc.1 hc.2.2.2.1).elim
  · intro st1 ⟨hm, hc, hpc⟩
    exact (entry_realloc (regs := midRegs) (words := frameWords) hre hS hpre hA hm hpc hc.2.1
      hc.2.2.1 rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)).mono
      fun _ h => .inr (.inr h)
  · intro _ ⟨_, hc, _⟩
    exact (no_posix hpre hA.fixed rfl hc.1 hc.2.2.1).elim
  · intro _ ⟨hm, hc, hpc⟩
    exact .done _ (.inl (entry_err hpre hS80 hA hm hpc hc.1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel)))

/-- **The call of `malloc`**, capacity `0`. -/
theorem mal_step (hp : Placed (code.map (relabel ρ)) k) (hmal : MallocSpec rt Sr)
    (hS : Sr + 80 ≤ S) (hpre : FgPreAl rt S size σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH mal (MalP rt σ0 size m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 80 (Out 80 σ0 S size m0) NoH postM (PostP rt σ0 S size m0) g' st')
      st := by
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code)
    (run_relabel (jtDirect_jumpTable code noJmpVal_code) wMal rfl) ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => mal_call hmal hS hpre hA hm hpc rfl rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel), trivial⟩

/-- **After `realloc`.** -/
theorem postR_step (hp : Placed (code.map (relabel ρ)) k) (hS : 80 ≤ S)
    (hpre : FgPreAl rt S size σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH postR (PostP rt σ0 S size m0) g st) :
    Eventually (step1 Host.exe) (Done rt S size σ0 m0) st := by
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code)
    (run_relabel (jtDirect_jumpTable code noJmpVal_code) wPostR rfl) ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (post_ok hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)),
    fun st' ⟨hm, hc, hpc⟩ => .done _ (post_err hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)), trivial⟩

/-- **After `malloc`.** -/
theorem postM_step (hp : Placed (code.map (relabel ρ)) k) (hS : 80 ≤ S)
    (hpre : FgPreAl rt S size σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 σ0 S size m0) NoH postM (PostP rt σ0 S size m0) g st) :
    Eventually (step1 Host.exe) (Done rt S size σ0 m0) st := by
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code)
    (run_relabel (jtDirect_jumpTable code noJmpVal_code) wPostM rfl) ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (post_ok hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)),
    fun st' ⟨hm, hc, hpc⟩ => .done _ (post_err hpre hS hA hm hpc hc.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)), trivial⟩

end

/-- **Every copy of `finish_grow` meets its contract for every alignment its code serves**, given
the allocator's: a copy is `lean_vm_core`'s code with its labels renamed by `ρ`, at the symbol
`ρ fgSym`. -/
theorem fg_specAl_relabel [Host] (ρ : Label → Label) {k : Nat}
    (hp : Placed (code.map (relabel ρ)) k) {rt : Runtime} {S Sr size : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) :
    FgSpecAl (ρ fgSym) rt S size := by
  intro σ0 m0 hpre
  rw [show Kraken.label! (ρ fgSym) = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bind (entry_step hp hre hS hpre) fun st h => ?_
  rcases h with h | ⟨g, h⟩ | ⟨g, h⟩
  · exact .done _ h
  · exact Eventually.bind (mal_step hp hmal hS hpre h) fun _ ⟨_, h'⟩ =>
      postM_step hp (by omega) hpre h'
  · exact postR_step hp (by omega) hpre h

/-- **Every copy of `finish_grow` meets its contract**, given the allocator's. -/
theorem fg_spec_relabel [Host] (ρ : Label → Label) {k : Nat} (hp : Placed (code.map (relabel ρ)) k)
    {rt : Runtime} {S Sr size : Nat} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr)
    (hS : Sr + 80 ≤ S) : FgSpec (ρ fgSym) rt S size :=
  fgSpec_of_al (fg_specAl_relabel ρ hp hmal hre hS)

/-- **`finish_grow` of `lean_vm_core` meets its contract**, given the allocator's. -/
theorem fg_spec [Host] {k : Nat} (hp : Placed code k) {rt : Runtime} {S Sr size : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) :
    FgSpec fgSym rt S size :=
  fg_spec_relabel id (by rwa [map_relabel_id]) hmal hre hS

/-! ## The verifier's copy -/

/-- `finish_grow`'s symbol in the verifier. -/
@[expose] def verifierFgSym : Label :=
  "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs2L9M1WNSt1a_8verifier"

/-- **The verifier's `finish_grow` is `lean_vm_core`'s**, its labels renamed. -/
theorem verifier_copy :
    ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code =
        code.map (relabel (relabelOf code ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code)) ∧
      relabelOf code ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code fgSym = verifierFgSym := by
  heavy_decide

/-- **`finish_grow` of the verifier meets its contract**, given the allocator's. -/
theorem fg_spec_verifier [Host] {k : Nat}
    (hp : Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code k) {rt : Runtime}
    {S Sr size : Nat} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) :
    FgSpec verifierFgSym rt S size := by
  rw [← verifier_copy.2]
  exact fg_spec_relabel _ (verifier_copy.1 ▸ hp) hmal hre hS

/-! ## `isa`'s copy -/

/-- `finish_grow`'s symbol in `isa`. -/
def isaFgSym : Label :=
  "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsd8h9mZOP97a_3isa"

/-- **`isa`'s `finish_grow` is `lean_vm_core`'s**, its labels renamed. -/
theorem isa_copy :
    ProverX64V3Clmul.Runtime.FinishGrowIsa.code =
        code.map (relabel (relabelOf code ProverX64V3Clmul.Runtime.FinishGrowIsa.code)) ∧
      relabelOf code ProverX64V3Clmul.Runtime.FinishGrowIsa.code fgSym = isaFgSym := by
  heavy_decide

/-- **`finish_grow` of `isa` meets its contract**, given the allocator's. -/
theorem fg_spec_isa [Host] {k : Nat}
    (hp : Placed ProverX64V3Clmul.Runtime.FinishGrowIsa.code k) {rt : Runtime}
    {S Sr size : Nat} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) :
    FgSpec isaFgSym rt S size := by
  rw [← isa_copy.2]
  exact fg_spec_relabel _ (isa_copy.1 ▸ hp) hmal hre hS

end

end ProverAsm.Runtime.X64.FinishGrow
