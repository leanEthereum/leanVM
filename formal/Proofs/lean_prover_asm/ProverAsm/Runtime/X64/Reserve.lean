module

public import ProverAsm.Runtime.RtTail
public import ProverAsm.Runtime.X64.FinishGrow
public import ProverAsm.Runtime.X64.CallR
public import ProverAsm.Runtime.Bytes
public meta import ProverAsm.Runtime.X64.FinishGrow
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveCore
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveCore
import Elf.X64.Sym.Cfg.RtPost

/-!
# `do_reserve_and_handle` of `lean_vm_core`, by its cuts

`RawVecInner::reserve::do_reserve_and_handle(&mut vec.buf, len, additional, align, size)` (RDI,
RSI, RDX, RCX, R8) of the `lean_vm_core` crate (`RawVec.coreReserveSym`): if `len + additional`
overflows it calls `handle_error`; else it computes the new capacity, the largest of
`len + additional`, twice the old capacity and 4 (8 for elements of one byte) (`ncapS`), calls
`finish_grow` (`FinishGrow.lean`) with its result in its frame, and on success stores the new
capacity and block in the `RawVecInner`; on an error it calls `handle_error`. Every stop of the
function is at `handle_error` (`AtHandleError`), an allocation failure's entry: the overflow of
`len + additional` and `finish_grow`'s error alike.

The cuts: the entry (the frame of 48 bytes, the `RawVecInner`), `ovf` before the first
`handle_error`, `post` after `finish_grow` (the new capacity, the result's tag and pointer as
ghosts). The proof takes `finish_grow`'s contract for the alignment it passes (`FgSpecQ`), so it
serves every alignment a copy of `finish_grow` serves (`reserve_specQ_relabel`). `reserve_spec`
proves `RawVec.ReserveSpecFor coreReserveSym size align true` for every positive size and every
alignment that divides `8` from `finish_grow`'s contract (`fgSpecQ_of_fgSpec`),
`reserve_core_spec` from the allocator's: `layout_of`'s instance is `size = 32`, `gkr::coarsen`'s
`size = 16`, both aligned to `8`; a `Vec<u32>`'s is `size = 4`, aligned to `4`.

The proof serves every copy of the function whose code is `lean_vm_core`'s with its labels and its
call of `finish_grow` renamed (`reserve_specQ_relabel`, `reserve_spec_relabel`): its walks are the
original's with the calls' targets renamed (`run_relabel_calls`). `pcs`'s, on `Vec<Line>` (64 bytes aligned
to 64), is `ReservePcs.lean`.

The steps hold under any step relation with its bytes (`Conf`, `CallR.lean`), for a call whose bytes are within
them (`CallIn`). `entry_walkR` reaches the call of `finish_grow` with what its return gives (`CallAt`), for a
proof whose segments end inside `finish_grow`; `reserve_heR` is the whole function, from `finish_grow`'s
contract under the relation. Under `step1` it is `reserve_he_relabel`.
-/

namespace ProverAsm.Runtime.X64.Reserve

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Runtime.ReserveCore ProverAsm.Runtime.X64.FinishGrow

set_option Elab.async false

public section

@[expose] public section

/-- The entry: the frame (two pushes, 24 bytes, the callee's return slot: 48 bytes), region 1
the `RawVecInner` (RDI, 16 bytes); the call of `finish_grow` returns to directive 24. -/
def entry : Cut2 := Cut2.entry 48 [(5, 16)] [] [] 24

/-- The frame's words: the return address and the two pushed registers. -/
def frameWords : List Write := [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 14⟩, ⟨0, 32, 8, .var 1⟩]

/-- `len + additional` overflows: the call of `handle_error` returns to 36. -/
def ovf : Cut2 where
  i := 33
  rs := [(17, 56), (5, 16)]
  regs := [(.rsp, .ptr 0 8)]
  words := frameWords
  dirty := [(0, 0, 48)]
  ret := 36

/-- After `finish_grow`: R14 the new capacity (ghost 20), the result's tag (ghost 21) and pointer
(ghost 22); the call of `handle_error` returns to 40. -/
def post : Cut2 where
  i := 24
  rs := [(17, 56), (5, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 20), (.rbp, .var 7), (.r12, .var 12),
    (.r13, .var 13), (.r15, .var 15)]
  words := frameWords ++ [⟨0, 8, 8, .var 21⟩, ⟨0, 16, 8, .var 22⟩]
  dirty := [(0, 0, 48)]
  ret := 40

sym_walk wEntry := run code (jumpTable code) [33] entry.i entry.S

sym_walk wOvf := run code (jumpTable code) [] ovf.i ovf.S

sym_walk wPost := run code (jumpTable code) [] post.i post.S

/-- The code jumps through no value, so its copies' walks follow its own (`run_relabel_calls`). -/
theorem noJmpVal_reserve : noJmpVal code = true := by decide +kernel

/-- `raw_vec::handle_error`, which every copy calls. -/
def handleErrorSym : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"

/-- The machine is at `raw_vec::handle_error`, a stop entry (`stopEntries`). It is an allocation
failure only on its `AllocError` arm, RDI (the layout's alignment) not zero; with RDI zero it is
the `CapacityOverflow` arm, an internal panic. -/
def AtHandleError [Kraken.Labels] (st : MachineState) : Prop := st.pc = Kraken.label! handleErrorSym

/-- The capacity `do_reserve_and_handle` asks `finish_grow` for: the largest of `len + additional`,
twice the capacity and the least capacity (8 for elements of one byte, else 4). The machine computes
it modulo `2^64` (`ncapS`), so at most this (`ncap_le`). -/
def newCap (len add cap size : Nat) : Nat :=
  max (len + add) (max (2 * cap) (if size = 1 then 8 else 4))

/-- **Where `do_reserve_and_handle` stops**, for elements of `size` bytes aligned to `align`, from
`m0` with the `RawVecInner` `h`: at `handle_error`, with RDI `0` (`CapacityOverflow`) after
`len + additional` overflowed; else with RDI not `0` (an `AllocError`) whenever the layout of
`newCap` elements is valid. -/
def ResStop [Kraken.Labels] (size align : Nat) (h : ProverAsm.Statement.TranscriptTier.VecHdr)
    (m0 : MachineData) (st : MachineState) :
    Prop :=
  AtHandleError st ∧
    ((2 ^ 64 ≤ (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ∧ reg st.data .rdi = 0) ∨
      ((reg m0 .rsi).toNat + (reg m0 .rdx).toNat < 2 ^ 64 ∧
        (size * newCap (reg m0 .rsi).toNat (reg m0 .rdx).toNat h.cap.toNat size + align ≤ 2 ^ 63 →
          reg st.data .rdi ≠ 0)))

/-- A walk of a copy: the original's leaves, the direct calls' targets renamed (`callName`). -/
theorem walk_copy {ρ : Label → Label} {cuts : List Nat} {i : Nat} {S : SState} {lv : List Leaf}
    (h : run code (jumpTable code) cuts i S = some lv) (hno : noOut lv = true := by rfl) :
    run (code.map (relabel ρ)) (jumpTable code) cuts i S =
      some (lv.map (Leaf.relabelCall (callName ρ code))) :=
  run_relabel_calls (jtDirect_jumpTable code noJmpVal_reserve) h hno

/-- `handle_error` is a stop entry. -/
theorem AtHandleError.atStop [Kraken.Labels] {st : MachineState} (h : AtHandleError st) :
    AtStop st :=
  ⟨_, by simp [stopEntries, handleErrorSym], h⟩

/-- A copy's call of `handle_error`, which it does not rename, lands at `handle_error`. -/
theorem atHandleError_of_call [Kraken.Labels] {ρ : Label → Label} {i : Nat}
    (hhe : ρ handleErrorSym = handleErrorSym) {st : MachineState}
    (h : st.pc = Kraken.label! (callName ρ code i handleErrorSym)) : AtHandleError st := by
  rw [callName_fix hhe] at h
  exact h

/-! ## The new capacity -/

/-- `len + additional`. -/
def sumS : Sym := .bin .add .W64 (.var 3) (.var 4)

/-- Twice the capacity. -/
def dblS : Sym := .bin .add .W64 (.load 1 0 8) (.load 1 0 8)

/-- The larger of the two. -/
def m1S : Sym :=
  .ite (.and (.not (.cmp .ult .W64 sumS dblS)) (.not (.cmp .eq .W64 sumS dblS))) sumS dblS

/-- The least capacity: 8 elements of one byte, else 4. -/
def minS : Sym :=
  .bin .add .W64 (.bin .mul .W64 (.bin .merge .W8 (.lit 0)
    (.ite (.cmp .eq .W64 (.var 8) (.lit 1)) (.lit 1) (.lit 0))) (.lit 4)) (.lit 4)

/-- The new capacity (R14, RCX at the call of `finish_grow`). -/
def ncapS : Sym := .ite (.or (.cmp .ult .W64 m1S minS) (.cmp .eq .W64 m1S minS)) minS m1S

/-- `len + additional` overflows (`add rsi, rdx; jb`). -/
def cOvf : SBool := .cmp .addC .W64 (.var 3) (.var 4)

end

theorem ult_eq (s d : BitVec 64) : s.ult d = decide (s.toNat < d.toNat) := rfl

theorem beq_eq (s d : BitVec 64) : (s == d) = decide (s.toNat = d.toNat) := by
  by_cases h : s = d
  · subst h; simp
  · have hn : s.toNat ≠ d.toNat := fun h' => h (BitVec.eq_of_toNat_eq h')
    rw [show (s == d) = false from beq_eq_false_iff_ne.mpr h]
    exact (decide_eq_false hn).symm

theorem max_ite (s d : BitVec 64) :
    s.toNat ≤ (if (!s.ult d && !s == d) = true then s else d).toNat ∧
      d.toNat ≤ (if (!s.ult d && !s == d) = true then s else d).toNat := by
  rw [ult_eq, beq_eq]
  by_cases h1 : s.toNat < d.toNat <;> by_cases h2 : s.toNat = d.toNat <;> simp [h1, h2] <;> omega

theorem max_ite' (m c : BitVec 64) :
    m.toNat ≤ (if (m.ult c || m == c) = true then c else m).toNat ∧
      c.toNat ≤ (if (m.ult c || m == c) = true then c else m).toNat := by
  rw [ult_eq, beq_eq]
  by_cases h1 : m.toNat < c.toNat <;> by_cases h2 : m.toNat = c.toNat <;> simp [h1, h2] <;> omega

/-- `len + additional` overflowed (`add rsi, rdx; jb` taken). -/
theorem cOvf_carry [Kraken.Labels] {env : Env} (h : cOvf.eval env = true) :
    2 ^ 64 ≤ (env.vars 3).toNat + (env.vars 4).toNat := by
  simp only [cOvf, SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
    bne_iff_ne, ne_eq, BitVec.unsigned] at h
  have := BitVec.toNat_add (env.vars 3) (env.vars 4)
  omega

/-- The least capacity: 8 for elements of one byte (ghost 8 the size), else 4. -/
theorem minS_toNat [Kraken.Labels] {env : Env} :
    (minS.eval env).toNat = if env.vars 8 = 1#64 then 8 else 4 := by
  simp only [minS, Sym.eval, BinOp.apply, SBool.eval, CmpOp.apply, low, ext, Width.bits,
    BitVec.setWidth_eq]
  by_cases h8 : env.vars 8 = 1#64
  · simp only [h8, beq_self_eq_true, ite_true]; decide
  · have : (env.vars 8 == 1#64) = false := by simpa using h8
    simp only [this, h8, Bool.false_eq_true, ite_false]; decide

/-- **The new capacity is at most `newCap`'s** (the word at region 1 the capacity): it is one of
`len + additional`, twice the capacity and the least capacity, each modulo `2^64`. -/
theorem ncap_le [Kraken.Labels] {env : Env} :
    (ncapS.eval env).toNat ≤ max ((env.vars 3).toNat + (env.vars 4).toNat)
      (max (2 * (env.load 1 0 8).toNat) (if env.vars 8 = 1#64 then 8 else 4)) := by
  have e1 : m1S.eval env = if (!(sumS.eval env).ult (dblS.eval env) &&
      !(sumS.eval env) == (dblS.eval env)) = true then sumS.eval env else dblS.eval env := by
    simp only [m1S, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  have e2 : ncapS.eval env = if ((m1S.eval env).ult (minS.eval env) ||
      (m1S.eval env) == (minS.eval env)) = true then minS.eval env else m1S.eval env := by
    simp only [ncapS, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  have hs : (sumS.eval env).toNat ≤ (env.vars 3).toNat + (env.vars 4).toNat := by
    simp only [sumS, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
      BitVec.toNat_add]
    exact Nat.mod_le _ _
  have hd : (dblS.eval env).toNat ≤ 2 * (env.load 1 0 8).toNat := by
    simp only [dblS, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
      BitVec.toNat_add]
    have := Nat.mod_le ((env.load 1 0 8).toNat + (env.load 1 0 8).toNat) (2 ^ 64)
    omega
  have hm := minS_toNat (env := env)
  have hcases : ncapS.eval env = minS.eval env ∨ ncapS.eval env = sumS.eval env ∨
      ncapS.eval env = dblS.eval env := by
    rw [e2]
    split
    · exact .inl rfl
    · rw [e1]
      split
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
  rcases hcases with h | h | h <;> rw [h]
  · rw [hm]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  · exact Nat.le_trans hs (Nat.le_max_left _ _)
  · exact Nat.le_trans hd (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

/-- **The new capacity is the largest** of `len + additional`, twice the capacity and the least
capacity, as the machine computes them. -/
theorem ncap_max [Kraken.Labels] {env : Env} :
    (sumS.eval env).toNat ≤ (ncapS.eval env).toNat ∧ (dblS.eval env).toNat ≤ (ncapS.eval env).toNat ∧
      (minS.eval env).toNat ≤ (ncapS.eval env).toNat := by
  have e1 : m1S.eval env = if (!(sumS.eval env).ult (dblS.eval env) &&
      !(sumS.eval env) == (dblS.eval env)) = true then sumS.eval env else dblS.eval env := by
    simp only [m1S, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  have e2 : ncapS.eval env = if ((m1S.eval env).ult (minS.eval env) ||
      (m1S.eval env) == (minS.eval env)) = true then minS.eval env else m1S.eval env := by
    simp only [ncapS, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  have hm := max_ite (sumS.eval env) (dblS.eval env)
  have hn := max_ite' (m1S.eval env) (minS.eval env)
  rw [← e1] at hm
  rw [← e2] at hn
  exact ⟨by omega, by omega, hn.2⟩

/-- **The new capacity** is at least `len + additional` (which does not overflow), at least 4, and
at least 8 for elements of one byte. -/
theorem ncap_spec [Kraken.Labels] {env : Env} (hov : cOvf.eval env = false) :
    (env.vars 3).toNat + (env.vars 4).toNat ≤ (ncapS.eval env).toNat ∧
      4 ≤ (ncapS.eval env).toNat ∧ (env.vars 8 = 1#64 → 8 ≤ (ncapS.eval env).toNat) := by
  have hs : (sumS.eval env).toNat = (env.vars 3).toNat + (env.vars 4).toNat := by
    simp only [cOvf, SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
      bne_eq_false_iff_eq, BitVec.unsigned] at hov
    simp only [sumS, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    have := BitVec.toNat_add (env.vars 3) (env.vars 4)
    omega
  have hc := minS_toNat (env := env)
  obtain ⟨h1, -, h3⟩ := ncap_max (env := env)
  refine ⟨by omega, by split at hc <;> omega, fun h8 => by simp only [h8, ite_true] at hc; omega⟩

/-- **The new capacity is at least the old one** (the word at region 1, `c`), for an old capacity
below `2^63`, so that twice it does not wrap. -/
theorem cap_le_ncap [Kraken.Labels] {env : Env} {c : Nat} (hc : (env.load 1 0 8).toNat = c)
    (hc63 : c < 2 ^ 63) : c ≤ (ncapS.eval env).toNat := by
  have hd : (dblS.eval env).toNat = 2 * c := by
    simp only [dblS, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
      BitVec.toNat_add, hc]
    omega
  have := (ncap_max (env := env)).2.1
  omega

/-! ## Words -/

theorem natOfBytes_range (f : Nat → UInt8) : ∀ n,
    Nat.ofBytes ((List.range n).map f) = ((List.range n).map fun i => (f i).toNat * 256 ^ i).sum
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton,
      natOfBytes_append_single, natOfBytes_range f n, List.sum_append, List.length_map,
      List.length_range]
    simp [Nat.mul_comm]

/-- **A word the environment loads** is the `WordAt` at its address. -/
theorem load_wordAt {env : Env} {r o v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 8 v) :
    env.load r o 8 = BitVec.ofNat 64 v := by
  unfold Env.load
  rw [ofBytes_natCast, BitVec.ofInt_natCast, natOfBytes_range, ← h.2]
  unfold ProverAsm.Runtime.wordOf
  congr 2
  apply List.map_congr_left
  intro i _
  rw [addr_add]

/-- A word written byte by byte. -/
theorem wordAt_of_bytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : WordAt d a 8 x.toNat :=
  ProverAsm.Runtime.wordAt_of_digits x.isLt fun i hi => by
    rw [h i hi]
    unfold byteOf
    rw [Nat.pow_mul]

/-! ## The contract's parts -/

open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf size align : Nat} {la : Bool} {σ0 : RtState}
  {ρ : Label → Label} {gs : List Label}
  {h : VecHdr} {m0 : MachineData} {C : Conf}

/-- The function's outer memory: the runtime's at the entry, the stack below the frame, the old
block. -/
@[expose] def OutR (σ0 : RtState) (S size : Nat) (h : VecHdr) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) a ∨ InRegions (h.block size) a

/-- What the function's calls may release: the runtime's memory at the entry, the old block. -/
@[expose] def RlsR (σ0 : RtState) (size : Nat) (h : VecHdr) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRegions (h.block size) a

/-- A byte the function owns at the entry. -/
@[expose] def EntR (σ0 : RtState) (S size : Nat) (h : VecHdr) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬OutR σ0 S size h m0 a

/-- The regions of the cuts: the frame and the `RawVecInner`. -/
@[expose] def frameR (m0 : MachineData) : List Region :=
  [(rspOf m0 - BitVec.ofNat 64 48, 56), (reg m0 .rdi, 16)]

/-- The precondition's parts. -/
theorem pre_parts (hpre : ReservePreFor size align la rt S σ0 h m0) :
    (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧ S ≤ (rspOf m0).toNat ∧ NoWrap (reg m0 .rdi) 16 ∧
      Apart (reg m0 .rdi) 16 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      (∀ r ∈ h.block size, NoWrap r.1 r.2 ∧ Apart (reg m0 .rdi) 16 r.1 r.2 ∧
        Apart (rspOf m0 - BitVec.ofNat 64 S) (S + 8) r.1 r.2) ∧
      (la = true → (reg m0 .rcx).toNat = align ∧ (reg m0 .r8).toNat = size) := by
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -⟩, -, -, hlive, hargs, ⟨hnw, hpw⟩, -⟩ := hpre
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hpw
  obtain ⟨⟨hst, hold⟩, hold2, -⟩ := hpw
  refine ⟨hS1, hS0, hnw (reg m0 .rdi, 16) (by simp), hst, fun r hr => ⟨(hlive r hr).2.2, hold r hr, hold2 r hr⟩,
    hargs⟩

/-- An address of the stack, the return address included, is data memory, not the runtime's and
not the old block. -/
theorem stack_okR (hpre : ReservePreFor size align la rt S σ0 h m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬InRegions (h.block size) a := by
  obtain ⟨-, ⟨⟨hS0, hS1, hmap⟩, -, -, hscr, -⟩, -⟩ := id hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  obtain ⟨-, -, -, -, hold, -⟩ := pre_parts hpre
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  refine ⟨hmap i hi, hscr _ ?_, fun ⟨r, hr, hin⟩ => ?_⟩
  · unfold scratchRet InRange
    rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
    exact hi
  · obtain ⟨hnw, -, hap⟩ := hold r hr
    rw [inRange_nat hnw] at hin
    unfold Apart at hap
    rw [hlo] at hap
    omega

/-- **The regions of the cuts are the function's**, do not wrap and are apart. -/
theorem frame_factsR (hpre : ReservePreFor size align la rt S σ0 h m0) (hS : 48 ≤ S) :
    (∀ x ∈ frameR m0, NoWrap x.1 x.2 ∧ ∀ i < x.2, EntR σ0 S size h m0 (x.1 + BitVec.ofNat 64 i)) ∧
      (frameR m0).Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨hS1, hS0, hnwa, hapa, hold, -⟩ := pre_parts hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have hraw := hpre.2.2.1
  have hno := hpre.2.2.2.2.2.2.2.1
  unfold Apart at hapa
  unfold NoWrap at hnwa
  rw [hlo] at hapa
  have hent : ∀ a : BitVec 64, (m0.dmem.get? a).isSome → ¬σ0.own a →
      ¬((rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 48) →
      ¬InRegions (h.block size) a → EntR σ0 S size h m0 a := by
    intro a hm ho hb hr
    refine ⟨hm, fun hc => hc.elim ho fun hc => hc.elim (fun hc => hb ?_) hr⟩
    rw [inRange_iff (by rw [hlo]; omega), hlo] at hc
    omega
  refine ⟨?_, ?_⟩
  · simp only [frameR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by unfold NoWrap; rw [h48]; omega, fun i hi => ?_⟩, ⟨hnwa, fun i hi => ?_⟩⟩
    · have ht : (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i).toNat =
          (rspOf m0).toNat - 48 + i := by rw [toNat_add_ofNat _ _ (by omega), h48]
      obtain ⟨hm, ho, hr⟩ := stack_okR hpre (a := rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i)
        (by omega) (by omega)
      exact hent _ hm ho (by omega) hr
    · have ht : (reg m0 .rdi + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + i :=
        toNat_add_ofNat _ _ (by omega)
      have hm : (m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i)).isSome := by
        by_cases hi8 : i < 8
        · exact hraw.1.1 i hi8
        · have := hraw.2.1 (i - 8) (by omega)
          rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
      have hin0 : InRange (reg m0 .rdi) 16 (reg m0 .rdi + BitVec.ofNat 64 i) := by
        rw [inRange_nat (by unfold NoWrap; omega)]; omega
      refine hent _ hm (hno _ ⟨_, List.mem_singleton_self _, hin0⟩) (by omega) fun ⟨r, hr, hin⟩ => ?_
      obtain ⟨hnw, hap, -⟩ := hold r hr
      rw [inRange_nat hnw] at hin
      unfold Apart at hap
      omega
  · simp only [frameR, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, Apart, List.Pairwise.nil, and_true, false_implies, implies_true]
    rw [h48]
    have := Nat.sub_add_cancel hS0
    have := Nat.sub_add_cancel (show 48 ≤ (rspOf m0).toNat by omega)
    omega

omit [Host] in
/-- The regions of a cut with the frame and the `RawVecInner` at the ghosts the entry fixed. -/
theorem cut_regionsR {c : Cut2} (hrs : c.rs = [(17, 56), (5, 16)]) {g : Nat → BitVec 64}
    (hf : Fixed m0 48 g) : c.regions g = frameR m0 := by
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := by rw [← hf.base]; bv_omega
  unfold Cut.regions
  rw [hrs]
  show [(g 17, 56), (g 5, 16)] = _
  rw [h17, show g 5 = reg m0 .rdi from hf.regs .rdi]
  rfl

/-- The regions are the function's bytes. -/
theorem regions_entR (hpre : ReservePreFor size align la rt S σ0 h m0) (hS : 48 ≤ S)
    {rs : List Region} (he : rs = frameR m0) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, EntR σ0 S size h m0 (b + BitVec.ofNat 64 i) := by
  rw [he] at hr
  exact (frame_factsR hpre hS).1 _ (List.mem_of_getElem? hr)

/-- The ranges a cut's walk may write. -/
@[expose] def okq (q : Nat × Nat × Nat) : Bool := (q.1 == 0 && decide (q.2.2 ≤ 56)) || (q.1 == 1 && decide (q.2.2 ≤ 16))

/-- A byte a walk wrote is the function's. -/
theorem inLim_entR (hpre : ReservePreFor size align la rt S σ0 h m0) (hS : 48 ≤ S) {env : Env}
    (he : env.regions = frameR m0) {L : List (Nat × Nat × Nat)} (hL : L.all okq = true)
    {a : BitVec 64} (hin : InLim env L a) : EntR σ0 S size h m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
  have hq' := List.all_eq_true.mp hL q hq
  have hsz : q.2.2 ≤ sz := by
    rw [he] at hb
    rcases q with ⟨_ | _ | r, lo, hi⟩ <;> dsimp only at hq' ⊢ <;> simp [okq] at hq' <;>
      simp [frameR] at hb <;> omega
  obtain ⟨hnw, hent⟩ := regions_entR hpre hS he hb
  unfold NoWrap at hnw
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  exact hent i hi

omit [Host] in
/-- A byte the runtime owned, that was not data memory, or of the old block is not the function's. -/
theorem not_entR {a : BitVec 64} (hb : σ0.own a ∨ Unm m0 a ∨ InRegions (h.block size) a)
    (he : EntR σ0 S size h m0 a) : False := by
  rcases hb with hb | hb | hb
  · exact he.2 (.inl hb)
  · have := he.1; unfold Unm at hb; rw [Option.isNone_iff_eq_none.mp hb] at this; cases this
  · exact he.2 (.inr (.inr hb))

/-- The runtime at `σ1`: its invariant, its live blocks apart from its memory and mapped, its GOT
slots, its memory what it owned at the entry, was not data memory then or is the old block. -/
@[expose] def RtAtR (rt : Runtime) (σ0 : RtState) (size : Nat) (h : VecHdr) (m0 : MachineData) (σ1 : RtState)
    (d : MachineData) : Prop :=
  rt.Inv σ1 d.dmem ∧ LiveApart σ1 d.dmem ∧ RtTail σ0 σ1 m0.dmem d.dmem ∧
    ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a ∨ InRegions (h.block size) a

/-- After `finish_grow`: the new capacity (ghost 20); the tag (ghost 21) is `1`, or `0` and the
pointer (ghost 22) the new block, aligned to `al`. -/
@[expose] def PostQ (al : Nat) (rt : Runtime) (σ0 : RtState) (S size : Nat) (h : VecHdr)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ≤ (g 20).toNat ∧ 4 ≤ (g 20).toNat ∧
    (g 21 = 1#64 ∨ (g 21 = 0#64 ∧ ∃ σ1, RtAtR rt σ0 size h m0 σ1 d ∧ HoleKept m0 d ∧
      size * (g 20).toNat < 2 ^ 63 ∧ g 22 ≠ 0 ∧ (g 22).toNat % al = 0 ∧
      Handed S σ0 σ1 (InRegions (h.block size)) m0 d (g 22) (size * (g 20).toNat) ∧
      BytesAt d.dmem (g 22) (NativeRustcX64.bytesOf m0.dmem h.ptr (size * (reg m0 .rsi).toNat)) ∧
      σ1.live = (g 22, size * (g 20).toNat) :: (h.block size).foldl List.erase σ0.live))

/-- `PostQ` with what the stop at `handle_error` needs: the new capacity (ghost 20) at most
`newCap`'s, and on `finish_grow`'s error (the tag `1`) its first word (ghost 22, RDI at
`handle_error`) not zero when the layout of the new capacity is valid. -/
@[expose] def PostQX (al : Nat) (rt : Runtime) (σ0 : RtState) (S size : Nat) (h : VecHdr)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PostQ al rt σ0 S size h m0 g d ∧
    (g 20).toNat ≤ newCap (reg m0 .rsi).toNat (reg m0 .rdx).toNat h.cap.toNat size ∧
    (g 21 = 1#64 → size * (g 20).toNat + al ≤ 2 ^ 63 → g 22 ≠ 0)

omit [Host] in
/-- A prefix of the bytes. -/
theorem bytesAt_prefix {d d0 : DataMem} {q p : BitVec 64} {K K' : Nat} (hK : K' ≤ K)
    (hb : BytesAt d q (NativeRustcX64.bytesOf d0 p K)) : BytesAt d q (NativeRustcX64.bytesOf d0 p K') := by
  intro i hi
  have hi' : i < (NativeRustcX64.bytesOf d0 p K).length := by
    simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi ⊢; omega
  rw [hb i hi']
  simp [NativeRustcX64.bytesOf]

omit [Host] in
/-- Two ranges whose bytes no address shares are apart. -/
theorem apart_of {b c : BitVec 64} {n l : Nat} (hn : 0 < n) (hl : 0 < l)
    {P Q : BitVec 64 → Prop} (hb : ∀ i < n, P (b + BitVec.ofNat 64 i))
    (hc : ∀ j < l, Q (c + BitVec.ofNat 64 j)) (hPQ : ∀ x, P x → Q x → False) : Apart b n c l := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hl hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  exact hPQ _ (hb i hi) (hj' ▸ hc j hj)

/-- A word a leaf wrote, as `WordAt`. -/
theorem wordAt_at {env : Env} {S' : SState} {m : MachineData} (hm : Match env S' m)
    {r : Nat} {b : BitVec 64} {n off : Nat} {v : Sym} (hb : env.regions[r]? = some (b, n))
    (hoff : off + 8 ≤ n) (hw : ∀ t < 8, findWrite r (off + t) S'.mem = some (v, t)) :
    WordAt m.dmem (b + BitVec.ofNat 64 off) 8 (v.eval env).toNat := by
  apply wordAt_of_bytes
  intro t ht
  rw [addr_add, hm.mem r b n hb (off + t) (by omega)]
  unfold memByte
  rw [hw t ht]

/-- The ghosts of the arguments: the length, the additional count, the alignment, the size. -/
theorem ghostsR {g : Nat → BitVec 64} (hpre : ReservePreFor size align true rt S σ0 h m0)
    (hf : Fixed m0 48 g) :
    g 4 = reg m0 .rsi ∧ g 3 = reg m0 .rdx ∧ (g 2).toNat = align ∧ (g 8).toNat = size ∧
      g 5 = reg m0 .rdi := by
  obtain ⟨h2, h8⟩ := (pre_parts hpre).2.2.2.2.2 rfl
  refine ⟨hf.regs .rsi, hf.regs .rdx, ?_, ?_, hf.regs .rdi⟩
  · rw [show g 2 = reg m0 .rcx from hf.regs .rcx]; exact h2
  · rw [show g 8 = reg m0 .r8 from hf.regs .r8]; exact h8

/-- The entry's ghosts. -/
abbrev g0R (m0 : MachineData) : Nat → BitVec 64 := entryG m0 48 []

/-- **The entry.** -/
theorem entry_atR (hpre : ReservePreFor size align la rt S σ0 h m0) (hS : 48 ≤ S) {ret : Nat} :
    At2 k m0 48 (OutR σ0 S size h m0) NoH (Cut2.entry 48 [(5, 16)] [] [] ret)
      (fun _ d => d.df = false) (g0R m0) ⟨m0, Host.addrOf k⟩ := by
  have hreg : (Cut2.entry 48 [(5, 16)] [] [] ret).regions (g0R m0) = frameR m0 := by
    show [(g0R m0 17, 56), (g0R m0 5, 16)] = _
    rw [g0R, entryG_low (by decide), entryG_low (by decide)]
    show [(fixedG m0 48 17, 56), (fixedG m0 48 Reg64.rdi.idx, 16)] = _
    rw [fixedG_reg]
    rfl
  obtain ⟨h1, h2⟩ := frame_factsR hpre hS
  have he : ((Cut2.entry 48 [(5, 16)] [] [] ret).envAt k (entryG m0 48 []) m0).regions =
      frameR m0 := hreg
  exact At2.entry2 (rest := [(5, 16)]) (labs := []) (lw := []) (ret := ret) (ro := [])
    (wfro_of (by rw [he]; exact fun x hx => (h1 x hx).1)
      (by rw [he]; exact fun x hx i hi => ((h1 x hx).2 i hi).1) (by rw [he]; exact h2))
    (fun w hw => by cases hw)
    (fun _ _ _ hr i hi => (regions_entR hpre hS hreg hr).2 i hi |>.2) hpre.1

omit [Host] in
/-- A byte of the frame's first 48 bytes. -/
theorem inLim_frame (hS0 : 48 ≤ (rspOf m0).toNat) {env : Env} (he : env.regions = frameR m0)
    {a : BitVec 64} (hin : InLim env [(0, 0, 48)] a) :
    (rspOf m0).toNat - 48 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
  simp only [List.mem_singleton] at hq
  subst hq
  rw [he] at hb
  simp only [frameR, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have := rsp_sub (x := rspOf m0) (n := 48) hS0
  simp only at h1 h2
  omega

/-- A byte of the stack, the return address included, is no byte of the runtime's GOT slots. -/
theorem not_got_stackR (hpre : ReservePreFor size align la rt S σ0 h m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i := by
  intro l hl i hi ha
  obtain ⟨-, ⟨⟨hS0, hS1, -⟩, -, -, -, -, hoff⟩, -⟩ := id hpre
  refine hoff l hl i hi ?_
  rw [← ha]
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A write to the frame's first 48 bytes is no byte of the runtime's GOT slots. -/
theorem frame_not_got (hpre : ReservePreFor size align la rt S σ0 h m0) (hS : 48 ≤ S) {env : Env}
    (he : env.regions = frameR m0) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim env [(0, 0, 48)] (gotAddr l + BitVec.ofNat 64 i) :=
  fun l hl i hi hin => by
    have hS0 := (pre_parts hpre).2.1
    have := inLim_frame (by omega) he hin
    exact not_got_stackR hpre (by omega) (by omega) l hl i hi rfl

/-- A write to the `RawVecInner` (region 1) is no byte of the runtime's GOT slots. -/
theorem raw_not_got (hpre : ReservePreFor size align la rt S σ0 h m0) {env : Env}
    (hb1 : env.regions[1]? = some (reg m0 .rdi, 16)) :
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬InLim env [(1, 0, 16)] (gotAddr l + BitVec.ofNat 64 i) := by
  intro l hl i hi hin
  obtain ⟨q, hq, b, sz, hbq, hq1, hq2⟩ := hin
  simp only [List.mem_singleton] at hq
  subst hq
  rw [hb1, Option.some.injEq, Prod.mk.injEq] at hbq
  obtain ⟨rfl, rfl⟩ := hbq
  refine hpre.2.2.2.2.2.2.2.2 l hl i hi ?_
  rw [inRange_nat (pre_parts hpre).2.2.1]
  simp only at hq1 hq2
  omega

/-- **A callee's stack**: entered with RSP 48 bytes below the entry's. -/
theorem rtpre_calleeR (hpre : ReservePreFor size align la rt S σ0 h m0) (hS : Sf + 48 ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 48) (hk : Kept m0.dmem d.dmem)
    (hinv : rt.Inv σ0 d.dmem) (hgs : GotSlots σ0 d.dmem) : RtPre rt Sf σ0 d := by
  obtain ⟨-, ⟨⟨hS0, hS1, hmap⟩, -, hla, -⟩, -⟩ := id hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have hin : ∀ a, scratchRet d Sf a →
      (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := fun a ha => by
    unfold scratchRet at ha
    rw [hd] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf).toNat =
        (rspOf m0).toNat - 48 - Sf := by rw [rsp_sub (by omega), h48]
    rw [inRange_iff (by omega), h3] at ha
    omega
  refine ⟨⟨by rw [hd, h48]; omega, by rw [hd, h48]; omega, fun i hi => ?_⟩, hinv,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun a ha ho => ?_, hgs,
    fun l hl i hi ha => not_got_stackR hpre (hin _ ha).1 (hin _ ha).2 l hl i hi rfl⟩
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
    exact (stack_okR hpre (a := a) (by omega) (by omega)).2.1 ho

/-- The blocks of a call of `do_reserve_and_handle`: the `RawVecInner` and the old block. -/
@[expose] def resBlocks (size : Nat) (h : VecHdr) (m0 : MachineData) : List Region :=
  (reg m0 .rdi, 16) :: h.block size

/-- **A walk's bytes are the call's**: the frame, the return address, the `RawVecInner`. -/
theorem cut_in (hpre : ReservePreFor size align la rt S σ0 h m0) (hS : 48 ≤ S)
    (hin : CallIn C gs σ0 S (resBlocks size h m0) m0) {c : Cut} {g : Nat → BitVec 64}
    (he : c.regions g = frameR m0) : c.In C.Rd C.Wr g := by
  obtain ⟨hS1, hS0, -⟩ := pre_parts hpre
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  intro r b n hb i hi
  rw [he] at hb
  rcases r with _ | _ | r
  · obtain ⟨rfl, rfl⟩ : rspOf m0 - BitVec.ofNat 64 48 = b ∧ 56 = n := by simpa [frameR] using hb
    refine (hin.1 _ (.inr (.inl ?_))).imp_right fun h _ => h
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), h48]
    omega
  · obtain ⟨rfl, rfl⟩ : reg m0 .rdi = b ∧ 16 = n := by simpa [frameR] using hb
    exact (hin.1 _ (.inr (.inr ⟨_, List.mem_cons_self .., inRange_base_add hi⟩))).imp_right
      fun h _ => h
  · simp [frameR] at hb

/-- **`finish_grow`'s bytes are the call's**: entered 48 bytes below with the old block and its result's 24
bytes on the stack. -/
theorem fg_in (hpre : ReservePreFor size align la rt S σ0 h m0) (hS : Sf + 48 ≤ S)
    (hin : CallIn C gs σ0 S (resBlocks size h m0) m0) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 48) (hk : Kept m0.dmem d.dmem)
    (hout : (reg d .rdi).toNat = (rspOf m0).toNat - 40) (hold : FinishGrow.old size d = h.block size) :
    CallIn C gs σ0 Sf ((reg d .rdi, 24) :: FinishGrow.old size d) d := by
  obtain ⟨hS1, hS0, -⟩ := pre_parts hpre
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf).toNat =
      (rspOf m0).toNat - 48 - Sf := by rw [rsp_sub (by omega), h48]
  have hst : ∀ q : BitVec 64, (rspOf m0).toNat - S ≤ q.toNat → q.toNat < (rspOf m0).toNat + 8 →
      scratchRet m0 S q := fun q h1 h2 => by
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  refine ⟨fun q hq => hin.1 q ?_, hin.2⟩
  rcases hq with hq | hq | ⟨r, hr, hq⟩
  · exact .inl ((C.back (B := fun _ => False) (Kept.off hk) (fun _ h => .inl h) q hq).resolve_right id)
  · unfold scratchRet at hq
    rw [hd, inRange_iff (by omega), h3] at hq
    exact .inr (.inl (hst q (by omega) (by omega)))
  · rcases List.mem_cons.mp hr with rfl | hr
    · change InRange (reg d .rdi) 24 q at hq
      rw [inRange_nat (by unfold NoWrap; omega), hout] at hq
      exact .inr (.inl (hst q (by omega) (by omega)))
    · exact .inr (.inr ⟨r, List.mem_cons_of_mem _ (hold ▸ hr), hq⟩)

/-- **The entry's walk**: `len + additional` overflows (`ovf`), or the call of `finish_grow` for the
alignment `align` the caller passes, from whose return the function is at `post`. -/
theorem entry_walkR (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k)
    (hin : CallIn C gs σ0 S (resBlocks size h m0) m0)
    (hS : Sf + 48 ≤ S) (hsize : 0 < size) (h0 : 0 < align)
    (hpre : ReservePreFor size align true rt S σ0 h m0) :
    Eventually C.tr (fun st' =>
      (2 ^ 64 ≤ (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ∧
        ∃ g', At2 k m0 48 (OutR σ0 S size h m0) NoH ovf (fun _ _ => True) g' st') ∨
      CallAt (callName ρ code 24 FinishGrow.fgSym)
        (fun m => FgPreQ align rt Sf size σ0 m ∧
          CallIn C gs σ0 Sf ((reg m .rdi, 24) :: FinishGrow.old size m) m)
        (FgPostQ align rt Sf size σ0)
        (fun st2 => ∃ g', At2 k m0 48 (OutR σ0 S size h m0) NoH post (PostQX align rt σ0 S size h m0) g' st2 (rtRel (RlsR σ0 size h)))
        st')
      ⟨m0, Host.addrOf k⟩ := by
  have hS48 : 48 ≤ S := by omega
  have hA : At2 k m0 48 (OutR σ0 S size h m0) NoH entry (fun _ d => d.df = false) (g0R m0)
      ⟨m0, Host.addrOf k⟩ := entry_atR (k := k) hpre hS48
  obtain ⟨hS1, hS0, hnwa, hapa, holdp, -⟩ := pre_parts hpre
  obtain ⟨hg4, hg3, hg2, hg8, -⟩ := ghostsR hpre hA.fixed
  have hreg : (entry.envAt k (g0R m0) m0).regions = frameR m0 :=
    cut_regionsR (c := entry) rfl hA.fixed
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have hw := walk_copy (ρ := ρ) wEntry
  simp only [List.map_cons, List.map_nil, Leaf.relabelCall, Stop.relabelCall] at hw
  refine At2.walkR C.lift hp hA (cut_in hpre hS48 hin hreg)
    (cuts := [33]) (jt := jumpTable code) hw ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have hcarry := cOvf_carry hc.1
    rw [show (entry.envAt k (g0R m0) m0).vars 3 = reg m0 .rdx from hg3,
      show (entry.envAt k (g0R m0) m0).vars 4 = reg m0 .rsi from hg4] at hcarry
    exact .done _ (.inl ⟨by omega, _, hA.next (B := ovf) hm hpc (σ := []) (p := 2) (lim := [(0, 0, 48)])
      (by (try dsimp only); decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (l := entry.dirty ++ [(0, 0, 48)]) (fun _ _ => rfl)
        (by (try dsimp only); decide +kernel) (h.elim id False.elim))) trivial⟩)
  intro st1 ⟨hm, hc, hpc⟩
  have hov : cOvf.eval (entry.envAt k (g0R m0) m0) = false := hc.1
  obtain ⟨hn1, hn4, hn8⟩ := ncap_spec hov
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (entry.envAt k (g0R m0) m0).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := entry.envAt k (g0R m0) m0) (b := rspOf m0 - BitVec.ofNat 64 48)
      (n := 56) (by rw [hreg]; rfl)]
    exact BitVec.add_zero _
  have hb1 : (entry.envAt k (g0R m0) m0).base 1 = reg m0 .rdi :=
    Env.base_eq (env := entry.envAt k (g0R m0) m0) (n := 16) (by rw [hreg]; rfl)
  have hraw := hpre.2.2.1
  have hrsi1 : reg st1.data .rsi = h.cap := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi (.load 1 0 8) rfl]
    show (entry.envAt k (g0R m0) m0).load 1 0 8 = _
    rw [load_wordAt (by rw [hb1, BitVec.add_zero]; exact hraw.1), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hrdx1 : reg st1.data .rdx = h.ptr := by
    show st1.data.regs.get64 .rdx = _
    rw [hm.regs .rdx (.load 1 8 8) rfl]
    show (entry.envAt k (g0R m0) m0).load 1 8 8 = _
    rw [load_wordAt (by rw [hb1]; exact hraw.2), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrdi1 : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 8 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi (.ptr 0 8) rfl]
    show (entry.envAt k (g0R m0) m0).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq (env := entry.envAt k (g0R m0) m0) (b := rspOf m0 - BitVec.ofNat 64 48)
      (n := 56) (by rw [hreg]; rfl)]
    rfl
  have hout : (reg st1.data .rdi).toNat = (rspOf m0).toNat - 40 := by
    rw [hrdi1, toNat_add_ofNat _ _ (by rw [h48]; omega), h48]
    omega
  have hrcx1 : reg st1.data .rcx = ncapS.eval (entry.envAt k (g0R m0) m0) := hm.regs .rcx ncapS rfl
  have hr8 : (reg st1.data .r8).toNat = align := by
    rw [show reg st1.data .r8 = g0R m0 2 from hm.regs .r8 (.var 2) rfl]; exact hg2
  have hr9 : (reg st1.data .r9).toNat = size := by
    rw [show reg st1.data .r9 = g0R m0 8 from hm.regs .r9 (.var 8) rfl]; exact hg8
  have hhdr : FinishGrow.hdr st1.data = h := by
    cases h; simp only [FinishGrow.hdr, hrsi1, hrdx1]
  have hold1 : FinishGrow.old size st1.data = h.block size := by
    unfold FinishGrow.old; rw [hhdr]
  have hl : ((entry.envAt k (g0R m0) m0).load 1 0 8).toNat = h.cap.toNat := by
    rw [load_wordAt (by rw [hb1, BitVec.add_zero]; exact hraw.1), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h.cap.isLt
  -- the new capacity is at least the old one: a live block holds fewer than `2^63` bytes
  have hcap : (FinishGrow.hdr st1.data).cap.toNat ≤ (reg st1.data .rcx).toNat := by
    rw [hhdr, hrcx1]
    by_cases hc0 : h.cap = 0
    · rw [hc0]; exact Nat.zero_le _
    have hlv : (h.ptr, size * h.cap.toNat) ∈ σ0.live :=
      (hpre.2.2.2.2.1 _ (by
        unfold VecHdr.block
        split
        · exact absurd ‹_› hc0
        · exact List.mem_singleton_self _)).1
    have h63 : size * h.cap.toNat < 2 ^ 63 := (hpre.2.1.2.2.1.2.2 _ hlv).2.2.2.1
    exact cap_le_ncap hl (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hsize) h63)
  -- and at most `newCap`'s
  have hncap_le : (ncapS.eval (entry.envAt k (g0R m0) m0)).toNat ≤
      newCap (reg m0 .rsi).toNat (reg m0 .rdx).toNat h.cap.toNat size := by
    have h1 := ncap_le (env := entry.envAt k (g0R m0) m0)
    have e3 : ((entry.envAt k (g0R m0) m0).vars 3).toNat = (reg m0 .rdx).toNat := by
      rw [show (entry.envAt k (g0R m0) m0).vars 3 = reg m0 .rdx from hg3]
    have e4 : ((entry.envAt k (g0R m0) m0).vars 4).toNat = (reg m0 .rsi).toNat := by
      rw [show (entry.envAt k (g0R m0) m0).vars 4 = reg m0 .rsi from hg4]
    unfold newCap
    by_cases hv : (entry.envAt k (g0R m0) m0).vars 8 = 1#64
    · have hs : size = 1 := by rw [← hg8]; exact congrArg BitVec.toNat hv
      rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at h1
      rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
      omega
    · have hs : size ≠ 1 := fun hs => hv (BitVec.eq_of_toNat_eq (by
        show (g0R m0 8).toNat = (1#64).toNat
        rw [hg8, hs]; rfl))
      rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at h1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
      omega
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by (try dsimp only); decide +kernel)
  have hfr : ∀ a, InLim (entry.envAt k (g0R m0) m0) [(0, 0, 48)] a →
      (rspOf m0).toNat - 48 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat :=
    fun a hin => inLim_frame (by omega) hreg hin
  have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hpre.2.1.2.1 fun a ha =>
    hso1 a fun hin => (stack_okR hpre (by have := (hfr a hin).1; omega)
      (by have := (hfr a hin).2; omega)).2.1 ha
  have hPc := rtpre_calleeR hpre hS hrsp hk1 hinv
    (ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hpre.2.1.2.2.2.2.1 hso1
      (frame_not_got hpre hS48 hreg))
  -- the size of the new block
  have hnb : 8 ≤ FinishGrow.nbOf size st1.data := by
    unfold FinishGrow.nbOf
    rw [hrcx1]
    by_cases h1 : size = 1
    · subst h1
      have : g0R m0 8 = 1#64 := BitVec.eq_of_toNat_eq (by rw [hg8]; rfl)
      have := hn8 this
      omega
    · exact Nat.le_trans (by decide : 8 ≤ 2 * 4) (Nat.mul_le_mul (by omega) hn4)
  have hFg : FgPreQ align rt Sf size σ0 st1.data := by
    have hrsf : (rspOf st1.data - BitVec.ofNat 64 Sf).toNat = (rspOf m0).toNat - 48 - Sf := by
      rw [hrsp, rsp_sub (by rw [h48]; omega), h48]
    refine ⟨hm.df.trans hA.p, hPc, ⟨h0, hr8⟩, hr9, ⟨hnb, hcap⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hold1]
      exact fun b hb => ⟨(hpre.2.2.2.2.1 b hb).1, fun i hi => hk1 _ ((hpre.2.2.2.2.1 b hb).2.1 i hi),
        (hpre.2.2.2.2.1 b hb).2.2⟩
    · intro i hi
      exact hk1 _ (stack_okR hpre (a := reg st1.data .rdi + BitVec.ofNat 64 i)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)).1
    · unfold NoWrap; omega
    · unfold Apart; rw [hrsf, hout]; omega
    · intro i hi
      exact (stack_okR hpre (a := reg st1.data .rdi + BitVec.ofNat 64 i)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)).2.1
    · rw [hold1]
      intro r hr
      obtain ⟨hnw, -, hap⟩ := holdp r hr
      unfold Apart at hap ⊢
      rw [hlo] at hap
      rw [hrsf, hout]
      omega
    · intro l hl i hi hin
      rw [inRange_nat (by unfold NoWrap; omega), hout] at hin
      exact not_got_stackR hpre (by omega) (by omega) l hl i hi rfl
  have hb0 : (entry.envAt k (g0R m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    rw [hreg]; rfl
  have hbase0 : (entry.envAt k (g0R m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 48 :=
    Env.base_eq hb0
  have hnwo : NoWrap (reg st1.data .rdi) 24 := by unfold NoWrap; omega
  have hscr : ∀ a, scratch st1.data Sf a → InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) a := by
    intro a ha
    unfold scratch at ha
    rw [hrsp] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf).toNat =
        (rspOf m0).toNat - 48 - Sf := by rw [rsp_sub (by omega), h48]
    rw [inRange_iff (by omega), h3] at ha
    rw [inRange_iff (by rw [hlo]; omega), hlo]
    omega
  refine .done _ (.inr ((At2.callAt hA.toRel hm hpc
    ⟨hFg, fg_in hpre hS hin hrsp hk1 hout hold1⟩ rfl (σ := [(20, ncapS)]) (res := [])
    (resM := [(0, 8, 21), (0, 16, 22)]) (p := 2) (lim := [(0, 0, 48)]) (clim := [(0, 8, 32)])
    (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sf a ∨ InRegions (h.block size) a ∨
      (st1.data.dmem.get? a).isNone)
    (by (try dsimp only); decide +kernel) ?_).imp fun st2 h => ⟨_, h⟩))
  intro st2 ⟨⟨hdf2, σ1, hpost, hown1, hres⟩, halq⟩
  have hg20 : gC [(20, ncapS)] [] [(0, 8, 21), (0, 16, 22)] (entry.envAt k (g0R m0) m0) st2.data 20 =
      ncapS.eval (entry.envAt k (g0R m0) m0) := rfl
  have hg21 : gC [(20, ncapS)] [] [(0, 8, 21), (0, 16, 22)] (entry.envAt k (g0R m0) m0) st2.data 21 =
      word st2.data.dmem (reg st1.data .rdi) := by
    show word _ ((entry.envAt k (g0R m0) m0).base 0 + BitVec.ofNat 64 8) = _
    rw [hbase0, hrdi1]
  have hg22 : gC [(20, ncapS)] [] [(0, 8, 21), (0, 16, 22)] (entry.envAt k (g0R m0) m0) st2.data 22 =
      word st2.data.dmem (reg st1.data .rdi + 8#64) := by
    show word _ ((entry.envAt k (g0R m0) m0).base 0 + BitVec.ofNat 64 16) = _
    rw [hbase0, hrdi1, addr_add]
  have hentR : ∀ r b n, (entry.envAt k (g0R m0) m0).regions[r]? = some (b, n) →
      ∀ i < n, EntR σ0 S size h m0 (b + BitVec.ofNat 64 i) :=
    fun r b n hr i hi => (regions_entR hpre hS48 hreg hr).2 i hi
  refine ⟨⟨hpost.2.2.2.1.mono fun a ha => ?_, fun a ha => ?_, fun r b n hr i hi ha => ?_,
      hpost.keepGive.map_rt (f := fun R a => (σ0.own a ∨ scratch st1.data Sf a ∨ InRegions (h.block size) a ∨
        (st1.data.dmem.get? a).isNone) ∧ (R a ∨ Unm m0 a)) fun a ha => ha.elim (fun ho => ⟨.inl ho, .inl (.inl ho)⟩)
        fun ho => ⟨.inr (.inr (.inl (hold1 ▸ ho))), .inl (.inr (hold1 ▸ ho))⟩, hpost.regs⟩,
    (fun c hc => by cases hc), fresh2_none (by decide : post.rs.length ≤ 2),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a hh => .inl (covered_all (ex := exOf [] [(0, 8, 21), (0, 16, 22)]) (gC_gok _ _ _ _ _)
      (by (try dsimp only); decide +kernel) (hh.elim id False.elim)), ?_⟩
  · -- the callee's footprint
    rcases ha with ha | ha | ha | ha
    · exact .inr (.inl (.inl ha))
    · exact .inr (.inl (.inr (.inl ha)))
    · rcases ha with ha | ha
      · refine .inl ⟨(0, 8, 32), List.mem_singleton_self _, _, 56, hb0, ?_, ?_⟩ <;>
        · rw [inRange_nat hnwo, hout] at ha
          simp only
          rw [h48]
          omega
      · exact .inr (.inl (.inr (.inr (.inl (hold1 ▸ ha)))))
    · exact .inr (.inl (.inr (.inr (.inr ha))))
  · rcases ha with ha | ha | ha | ha
    · exact .inl (.inl ha)
    · exact .inl (.inr (.inl (hscr a ha)))
    · exact .inl (.inr (.inr ha))
    · exact .inr (unm_of_kept hk1 ha)
  · have he := hentR r b n hr i hi
    rcases ha with ha | ha | ha | ha
    · exact he.2 (.inl ha)
    · exact he.2 (.inr (.inl (hscr _ ha)))
    · exact he.2 (.inr (.inr ha))
    · have := hk1 _ he.1
      rw [Option.isNone_iff_eq_none.mp ha] at this
      cases this
  · -- `PostQX`
    have hn1' : (g0R m0 3).toNat + (g0R m0 4).toNat ≤
        (ncapS.eval (entry.envAt k (g0R m0) m0)).toNat := hn1
    rw [hg4, hg3] at hn1'
    have hnb' : FinishGrow.nbOf size st1.data = size * (ncapS.eval (entry.envAt k (g0R m0) m0)).toNat := by
      unfold FinishGrow.nbOf; rw [hrcx1]
    refine ⟨⟨hdf2, by rw [hg20]; omega, by rw [hg20]; exact hn4, ?_⟩, by rw [hg20]; exact hncap_le,
      fun h1 hB => ?_⟩
    rotate_left
    · -- `finish_grow`'s error on a valid layout is an `AllocError`: its first word is not zero
      rw [hg21] at h1
      rw [hg20] at hB
      rw [hg22]
      rcases hres with ⟨-, -, hq, -⟩ | ⟨hw0, -⟩
      · exact hq (by rw [hnb']; exact hB)
      · exact absurd (hw0.symm.trans h1) (by decide)
    rw [hg21, hg22, hg20]
    rcases hres with ⟨hw, -⟩ | ⟨hw0, hb, hq, hal, hH, hby, hlv, hhk⟩
    · exact .inl hw
    have hhk2 : HoleKept m0 st2.data :=
      (HoleKept.of_sameOutside hso1 fun a hin => (stack_okR hpre (by have := (hfr a hin).1; omega)
        (by have := (hfr a hin).2; omega)).1).trans hhk
    rw [hnb'] at hb hH hby hlv
    rw [hold1] at hH hlv
    rw [hhdr] at hby
    refine .inr ⟨hw0, σ1, ⟨hpost.2.1, hpost.2.2.1, hpost.tail, fun a ha => ?_⟩, hhk2,
      by omega, hq, halq hw0, ⟨hH.1, hH.2.1, fun i hi => ?_⟩, ?_, hlv⟩
    · rcases hown1 a ha with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl (unm_of_kept hk1 h1))
      · exact .inr (.inr (hold1 ▸ h1))
    · obtain ⟨h1, h2, -⟩ := hH.2.2 i hi
      have h1' : σ0.own (word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) ∨
          Unm m0 (word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) ∨
          InRegions (h.block size) (word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) :=
        h1.elim .inl fun h => h.elim (fun h => .inr (.inl (unm_of_kept hk1 h))) fun h => .inr (.inr h)
      refine ⟨h1'.elim .inl fun h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h), h2,
        fun hs => ?_⟩
      unfold scratchRet at hs
      rw [inRange_iff (by rw [hlo]; omega), hlo] at hs
      obtain ⟨hm0, ho0, hr0⟩ := stack_okR hpre
        (a := word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) (by omega) (by omega)
      rcases h1' with h1' | h1' | h1'
      · exact ho0 h1'
      · unfold Unm at h1'; rw [Option.isNone_iff_eq_none.mp h1'] at hm0; cases hm0
      · exact hr0 h1'
    · -- the old block's first bytes
      have hlen := hpre.2.2.2.1
      refine bytesAt_prefix (K := min (size * h.cap.toNat)
        (size * (ncapS.eval (entry.envAt k (g0R m0) m0)).toNat))
        (Nat.le_min.mpr ⟨Nat.mul_le_mul_left _ hlen, Nat.mul_le_mul_left _ (by omega)⟩) ?_
      rw [FinishGrow.bytesOf_congr (d := m0.dmem) (d' := st1.data.dmem) fun i hi => ?_] at hby
      · exact hby
      · have hcap : h.cap ≠ 0 := by
          intro h0; rw [h0] at hi; simp at hi
        refine hso1 _ fun hin => ?_
        have hfr' := hfr _ hin
        have hmem : (h.ptr, size * h.cap.toNat) ∈ h.block size := by
          unfold VecHdr.block
          split
          · exact absurd ‹_› hcap
          · exact List.mem_singleton_self _
        exact (stack_okR hpre (a := h.ptr + BitVec.ofNat 64 i) (by omega) (by omega)).2.2
          ⟨_, hmem, by unfold InRange; rw [add_ofNat_sub]; omega⟩

/-- **The entry to `post`** (`entry_walkR`), under `finish_grow`'s contract. -/
theorem entry_stepR (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k)
    (hin : CallIn C gs σ0 S (resBlocks size h m0) m0)
    (hfg : FgSpecR C gs (callName ρ code 24 FinishGrow.fgSym) rt Sf size align)
    (hS : Sf + 48 ≤ S) (hsize : 0 < size) (h0 : 0 < align)
    (hpre : ReservePreFor size align true rt S σ0 h m0) :
    Eventually C.tr (fun st' =>
      (2 ^ 64 ≤ (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ∧
        ∃ g', At2 k m0 48 (OutR σ0 S size h m0) NoH ovf (fun _ _ => True) g' st') ∨
      (∃ g', At2 k m0 48 (OutR σ0 S size h m0) NoH post (PostQX align rt σ0 S size h m0) g' st' (rtRel (RlsR σ0 size h))))
      ⟨m0, Host.addrOf k⟩ :=
  (entry_walkR hp hin hS hsize h0 hpre).bindR fun _ h =>
    h.elim (fun h => .done _ (.inl h)) fun h => (h.run (hfg σ0)).monoR fun _ h => .inr h

omit [Host] in
/-- A byte the walk wrote, in the frame's first 48 bytes or in the `RawVecInner`, is on the scratch
stack or in the `RawVecInner`. -/
theorem inLim_outR (hS0 : S ≤ (rspOf m0).toNat) (hS : 48 ≤ S)
    (hnwa : NoWrap (reg m0 .rdi) 16) {env : Env} (he : env.regions = frameR m0)
    {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q => (q.1 == 0 && decide (q.2.2 ≤ 48)) || (q.1 == 1 && decide (q.2.2 ≤ 16))) = true)
    {a : BitVec 64} (hin : InLim env L a) : scratch m0 S a ∨ InRange (reg m0 .rdi) 16 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
  have hq' := List.all_eq_true.mp hL q hq
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  rw [he] at hb
  rcases q with ⟨_ | _ | r, lo, hi⟩ <;> simp at hq' <;> simp [frameR] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inl ?_
    unfold scratch
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    simp only at h1 h2
    rw [h48] at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inr ?_
    rw [inRange_nat hnwa]
    simp only at h1 h2
    omega

omit [Host] in
/-- A `RawVecInner` grown, with a weaker fact of the new capacity. -/
theorem grown_mono [Kraken.Labels] {P P' : Nat → Prop} {n keep : Nat} {σ : RtState} {hh : VecHdr}
    {m m' : MachineData} (hP : ∀ c, P c → P' c) (h : GrownPost n align rt S σ hh P keep m m') :
    GrownPost n align rt S σ hh P' keep m m' := by
  obtain ⟨σ', h', h1, h2, h3, h4⟩ := h
  exact ⟨σ', h', h1, h2, hP _ h3, h4⟩

/-- **After `finish_grow`**: its error stops at `handle_error`; else the `RawVecInner` takes the
new capacity and block, and the function returns. `Q` is any fact of the new capacity (ghost 20). -/
theorem post_cap_stepR {Q : Nat → Prop} (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k)
    (hin : CallIn C gs σ0 S (resBlocks size h m0) m0)
    (hhe : ρ handleErrorSym = handleErrorSym)
    (hpre : ReservePreFor size align true rt S σ0 h m0)
    (hS48 : 48 ≤ S) (hsize : 0 < size) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutR σ0 S size h m0) NoH post (PostQX align rt σ0 S size h m0) g st (rtRel (RlsR σ0 size h)))
    (hQ : Q (g 20).toNat) :
    Eventually C.tr (fun st' => (st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧ GrownPost size align rt S σ0 h
        (fun c => (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ≤ c ∧ Q c) (reg m0 .rsi).toNat m0 st'.data) ∨
      (AtHandleError st' ∧ (size * (g 20).toNat + align ≤ 2 ^ 63 → reg st'.data .rdi ≠ 0))) st := by
  obtain ⟨hS1, hS0, hnwa, hapa, holdp, -⟩ := pre_parts hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hreg : (post.envAt k g st.data).regions = frameR m0 := cut_regionsR (c := post) rfl hA.fixed
  have hb1 : (post.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 16) := by rw [hreg]; rfl
  have hw := walk_copy (ρ := ρ) wPost
  simp only [List.map_cons, List.map_nil, Leaf.relabelCall, Stop.relabelCall] at hw
  refine At2.walkR C.lift hp hA (cut_in hpre hS48 hin hreg)
    (cuts := []) (jt := jumpTable code) hw ⟨rfl, trivial, trivial⟩ ?_
  obtain ⟨⟨hdf, hn1, hn4, htag⟩, -, hX⟩ := hA.p
  refine ⟨?_, ?_, trivial⟩
  · -- `finish_grow`'s error: `handle_error` with its first word (ghost 22) in RDI
    intro st' ⟨hm, hc, hpc⟩
    refine .done _ (.inr ⟨atHandleError_of_call hhe hpc.1, fun hB => ?_⟩)
    have h21 : g 21 = 1#64 := by
      rcases htag with h | ⟨h0, -⟩
      · exact h
      · exfalso
        have hc1 : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval
            (post.envAt k g st.data) = true := hc.1
        have hv : (post.envAt k g st.data).vars 21 = 0#64 := h0
        simp only [SBool.eval, Sym.eval, hv] at hc1
        revert hc1
        decide
    rw [show reg st'.data .rdi = g 22 from hm.regs .rdi (.var 22) rfl]
    exact hX h21 hB
  intro st' ⟨hm, hc, hpc⟩
  have h21 : g 21 ≠ 1#64 := fun h1 => by
    have hc1 : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval
        (post.envAt k g st.data) = false := hc.1
    have hv : (post.envAt k g st.data).vars 21 = 1#64 := h1
    simp only [SBool.eval, Sym.eval, hv] at hc1
    revert hc1
    decide
  obtain ⟨-, σ1, hrt, hhk, hb, hq, hal, hH, hby, hlv⟩ := htag.resolve_left h21
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := [(1, 0, 16)]) (by (try dsimp only); decide +kernel)
  have hso := hm.sameOutside_within hA.wf (lim := [(1, 0, 16)]) (by (try dsimp only); decide +kernel)
  have hW : ∀ a, InLim (post.envAt k g st.data) [(1, 0, 16)] a → EntR σ0 S size h m0 a :=
    fun a hin => inLim_entR hpre hS48 hreg (by decide) hin
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hrt' : RtAtR rt σ0 size h m0 σ1 st'.data :=
    ⟨rt.inv_frame σ1 _ _ hrt.1 fun a ha => hso a fun hin => not_entR (hrt.2.2.2 a ha) (hW a hin),
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
      RtTail.frame hrt.2.2.1 hso (raw_not_got hpre hb1),
      hrt.2.2.2⟩
  have hw0 := wordAt_at hm hb1 (off := 0) (v := .var 20) (by decide) (by (try dsimp only); decide +kernel)
  have hw8 := wordAt_at hm hb1 (off := 8) (v := .var 22) (by decide) (by (try dsimp only); decide +kernel)
  rw [BitVec.add_zero] at hw0
  have h20 : g 20 ≠ 0 := fun h0 => by rw [h0] at hn4; simp at hn4
  have hblk : (⟨g 20, g 22⟩ : VecHdr).block size = [(g 22, size * (g 20).toNat)] := by
    unfold VecHdr.block
    split
    · exact absurd ‹_› h20
    · rfl
  have hN : 0 < size * (g 20).toNat := Nat.mul_pos hsize (by omega)
  have hlen : size * (reg m0 .rsi).toNat ≤ size * (g 20).toNat :=
    Nat.mul_le_mul_left _ (by omega)
  have hbad : ∀ j < size * (g 20).toNat, σ0.own (g 22 + BitVec.ofNat 64 j) ∨
      Unm m0 (g 22 + BitVec.ofNat 64 j) ∨ InRegions (h.block size) (g 22 + BitVec.ofNat 64 j) :=
    fun j hj => (hH.2.2 j hj).1
  have hraw : ∀ i < 16, EntR σ0 S size h m0 (reg m0 .rdi + BitVec.ofNat 64 i) :=
    (frame_factsR hpre hS48).1 (reg m0 .rdi, 16) (by simp [frameR]) |>.2
  refine .done _ (.inl ⟨h1, h2, σ1, ⟨g 20, g 22⟩, ⟨saved_rt _ h3 fun _ h => h, hrt'.1, hrt'.2.1, h4.mono fun a ha => ?_,
    fun a ha => ?_, hrt'.2.2.1⟩, ⟨hw0, hw8⟩, ⟨by show _ ≤ (g 20).toNat; omega, hQ⟩,
    by show size * (g 20).toNat < 2 ^ 63; omega, hal, ?_, ?_, ?_, ?_, ?_, ?_,
    hhk.trans (HoleKept.of_sameOutside hso fun a hin =>
      hA.kept.getRt (fun hr => (hW a hin).2 (Or.elim hr .inl fun h => .inr (.inr h))) (hW a hin).1), hm.df.trans hdf⟩)
  · rcases ha with ha | ha | ha | ha
    · rcases inLim_outR hS0 hS48 hnwa hreg (by decide) ha with ha | ha
      · exact .inr (.inl ha)
      · exact .inr (.inr (.inl (.inl ha)))
    · exact ha.elim
    · rcases ha with ha | ha | ha
      · exact .inl ha
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [hlo]; omega), hlo] at ha ⊢
        omega
      · exact .inr (.inr (.inl (.inr ha)))
    · exact .inr (.inr (.inr ha))
  · rcases hrt'.2.2.2 a ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  · rw [hblk]
    intro b hb'
    rw [List.mem_singleton] at hb'
    subst hb'
    exact ⟨by rw [hlv]; exact List.mem_cons_self .., fun j hj => hk _ (hH.1 j hj), hH.2.1⟩
  · intro j hj
    have hj' : j < size * (g 20).toNat := by
      simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hj; omega
    rw [hso _ fun hin => not_entR (hbad j hj') (hW _ hin)]
    exact hby j hj
  · rw [hblk]; exact hlv
  · refine .inr fun b hb' => ?_
    rw [hblk, List.mem_singleton] at hb'
    subst hb'
    exact ⟨fun j hj => hk _ (hH.1 j hj), hH.2.1, hH.2.2⟩
  · rintro p ⟨r, hr, hin⟩ ho
    rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := reg m0 .rdi) (a := p) (n := 16)
      ((inRange_nat hnwa).mp hin).1 ((inRange_nat hnwa).mp hin).2
    exact not_entR (hrt'.2.2.2 _ ho) (hraw i hi)
  · rw [hblk]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        stackRegion]
      exact ⟨hnwa, by unfold NoWrap; rw [hlo]; omega, hH.2.1⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true,
        stackRegion]
      refine ⟨⟨hapa, apart_of (by omega) hN hraw hbad fun x he hb' => not_entR hb' he⟩,
        apart_of (by omega) hN (P := fun x => (m0.dmem.get? x).isSome ∧ ¬σ0.own x ∧
          ¬InRegions (h.block size) x)
          (Q := fun x => σ0.own x ∨ Unm m0 x ∨ InRegions (h.block size) x)
          (fun i hi => ?_) hbad fun x hx hb' => ?_⟩
      · have ht : (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i).toNat =
            (rspOf m0).toNat - S + i := by rw [toNat_add_ofNat _ _ (by omega), hlo]
        exact stack_okR hpre (by omega) (by omega)
      · rcases hb' with hb' | hb' | hb'
        · exact hx.2.1 hb'
        · have := hx.1; unfold Unm at hb'; rw [Option.isNone_iff_eq_none.mp hb'] at this; cases this
        · exact hx.2.2 hb'

/-- `post_cap_stepR` without the fact of the new capacity. -/
theorem post_stepR (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k)
    (hin : CallIn C gs σ0 S (resBlocks size h m0) m0)
    (hhe : ρ handleErrorSym = handleErrorSym)
    (hpre : ReservePreFor size align true rt S σ0 h m0)
    (hS48 : 48 ≤ S) (hsize : 0 < size) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutR σ0 S size h m0) NoH post (PostQX align rt σ0 S size h m0) g st (rtRel (RlsR σ0 size h))) :
    Eventually C.tr (fun st' => (st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧ ReservePostFor size align rt S σ0 h m0 st'.data) ∨
      (AtHandleError st' ∧ (size * (g 20).toNat + align ≤ 2 ^ 63 → reg st'.data .rdi ≠ 0))) st :=
  (post_cap_stepR (Q := fun _ => True) hp hin hhe hpre hS48 hsize hA trivial).monoR fun _ hs =>
    hs.imp_left fun ⟨h1, h2, h3⟩ => ⟨h1, h2, grown_mono (fun _ hc => hc.1) h3⟩

/-- `len + additional` overflowed: `handle_error`. -/
theorem ovf_step (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k)
    (hin : CallIn C gs σ0 S (resBlocks size h m0) m0)
    (hhe : ρ handleErrorSym = handleErrorSym) (hpre : ReservePreFor size align la rt S σ0 h m0)
    (hS48 : 48 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    {Q : MachineState → Prop}
    (hA : At2 k m0 48 (OutR σ0 S size h m0) NoH ovf (fun _ _ => True) g st) :
    Eventually C.tr (fun st' => Q st' ∨ (AtHandleError st' ∧ reg st'.data .rdi = 0))
      st := by
  have hw := walk_copy (ρ := ρ) wOvf
  simp only [List.map_cons, List.map_nil, Leaf.relabelCall, Stop.relabelCall] at hw
  refine At2.walkR C.lift hp hA (cut_in hpre hS48 hin (cut_regionsR (c := ovf) rfl hA.fixed))
    (cuts := []) (jt := jumpTable code) hw ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  intro st' ⟨hm, hc, hpc⟩
  -- `xorl %edi, %edi`: `CapacityOverflow`, RDI zero
  refine .done _ (.inr ⟨atHandleError_of_call hhe hpc.1, ?_⟩)
  rw [show reg st'.data .rdi = _ from hm.regs .rdi _ rfl]
  simp [Sym.eval]

end

/-- **`reserve_he_relabel` under any step relation with its bytes** (`Conf`), for a call whose bytes are within
them, given `finish_grow`'s contract under it (`FgSpecR`), **with the bound of the new capacity** (`newCap`). -/
theorem reserve_cap_heR [Host] (ρ : Label → Label) {k : Nat}
    (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k) {rt : Runtime} {S Sf size align : Nat}
    {gs : List Label} {C : Conf}
    (hfg : FgSpecR C gs (ρ FinishGrow.fgSym) rt Sf size align)
    (hhe : ρ handleErrorSym = handleErrorSym)
    (hS : Sf + 48 ≤ S) (hsize : 0 < size) (h0 : 0 < align) (σ0 : RtState) (h : VecHdr)
    (m0 : MachineData) (hpre : ReservePreFor size align true rt S σ0 h m0)
    (hin : CallIn C gs σ0 S (resBlocks size h m0) m0) :
    Eventually C.tr (fun st => (st.pc = retOf m0 ∧
      rspOf st.data = rspOf m0 + 8#64 ∧ GrownPost size align rt S σ0 h
        (fun c => (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ≤ c ∧
          c ≤ newCap (reg m0 .rsi).toNat (reg m0 .rdx).toNat h.cap.toNat size) (reg m0 .rsi).toNat m0 st.data) ∨
      ResStop size align h m0 st) ⟨m0, Kraken.label! (ρ coreReserveSym)⟩ := by
  rw [show Kraken.label! (ρ coreReserveSym) = Host.addrOf k from hp.label (j := 0) rfl]
  rw [← callName_direct (ρ := ρ) (code := code) (i := 24) (l := FinishGrow.fgSym) (by rfl)] at hfg
  refine Eventually.bindR (entry_stepR hp hin hfg hS hsize h0 hpre) fun st hst => ?_
  rcases hst with ⟨hov, g, hA⟩ | ⟨g, hA⟩
  · exact (ovf_step hp hin hhe hpre (by omega) hA).monoR fun _ hs => hs.imp_right fun ⟨he, hr⟩ => ⟨he, .inl ⟨hov, hr⟩⟩
  · obtain ⟨⟨-, hn1, -, -⟩, hle, -⟩ := hA.p
    exact (post_cap_stepR hp hin hhe hpre (by omega) hsize hA hle).monoR fun _ hs => hs.imp_right
      fun ⟨he, hr⟩ => ⟨he, .inr ⟨by have := (g 20).isLt; omega, fun hB =>
        hr (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _) hB)⟩⟩

/-- `reserve_cap_heR` without the bound of the new capacity. -/
theorem reserve_heR [Host] (ρ : Label → Label) {k : Nat}
    (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k) {rt : Runtime} {S Sf size align : Nat}
    {gs : List Label} {C : Conf}
    (hfg : FgSpecR C gs (ρ FinishGrow.fgSym) rt Sf size align)
    (hhe : ρ handleErrorSym = handleErrorSym)
    (hS : Sf + 48 ≤ S) (hsize : 0 < size) (h0 : 0 < align) (σ0 : RtState) (h : VecHdr)
    (m0 : MachineData) (hpre : ReservePreFor size align true rt S σ0 h m0)
    (hin : CallIn C gs σ0 S (resBlocks size h m0) m0) :
    Eventually C.tr (fun st => (st.pc = retOf m0 ∧
      rspOf st.data = rspOf m0 + 8#64 ∧ ReservePostFor size align rt S σ0 h m0 st.data) ∨
      ResStop size align h m0 st) ⟨m0, Kraken.label! (ρ coreReserveSym)⟩ :=
  (reserve_cap_heR ρ hp hfg hhe hS hsize h0 σ0 h m0 hpre hin).monoR fun _ hs =>
    hs.imp_left fun ⟨h1, h2, h3⟩ => ⟨h1, h2, grown_mono (fun _ hc => hc.1) h3⟩

/-- **A copy of `do_reserve_and_handle` returns grown or stops at `handle_error`**:
`lean_vm_core`'s code with its labels renamed by `ρ`, at the symbol `ρ coreReserveSym`, for
elements of any positive size and a positive alignment `align`, given the contract of
`finish_grow`'s copy `ρ fgSym` for that alignment (`FgSpecQ`) with 48 bytes less of stack; the copy
calls the same `handle_error`. Every stop is at `handle_error`, with RDI as `ResStop` says: zero
after `len + additional` overflowed, else not zero when the layout of `newCap` elements is valid. -/
theorem reserve_he_relabel [Host] (ρ : Label → Label) {k : Nat}
    (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k) {rt : Runtime} {S Sf size align : Nat}
    (hfg : FgSpecQ (ρ FinishGrow.fgSym) rt Sf size align) (hhe : ρ handleErrorSym = handleErrorSym)
    (hS : Sf + 48 ≤ S) (hsize : 0 < size) (h0 : 0 < align) (σ0 : RtState) (h : VecHdr)
    (m0 : MachineData) (hpre : ReservePreFor size align true rt S σ0 h m0) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m0 ∧
      rspOf st.data = rspOf m0 + 8#64 ∧ ReservePostFor size align rt S σ0 h m0 st.data) ∨
      ResStop size align h m0 st) ⟨m0, Kraken.label! (ρ coreReserveSym)⟩ :=
  reserve_heR (gs := []) (C := Conf.all) ρ hp hfg.toR hhe hS hsize h0 σ0 h m0 hpre .all

/-- **Under bounds that exclude both overflows, a copy of `do_reserve_and_handle` returns grown or
stops at an allocation failure**: `handle_error` with RDI not zero (its `AllocError` arm). The
caller's bounds: `len + additional` fits in 64 bits, and the layout of `newCap` elements (the
largest of `len + additional`, twice the capacity and the least capacity) is valid. -/
theorem reserve_alloc_relabel [Host] (ρ : Label → Label) {k : Nat}
    (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k) {rt : Runtime} {S Sf size align : Nat}
    (hfg : FgSpecQ (ρ FinishGrow.fgSym) rt Sf size align) (hhe : ρ handleErrorSym = handleErrorSym)
    (hS : Sf + 48 ≤ S) (hsize : 0 < size) (h0 : 0 < align) (σ0 : RtState) (h : VecHdr)
    (m0 : MachineData) (hpre : ReservePreFor size align true rt S σ0 h m0)
    (hB1 : (reg m0 .rsi).toNat + (reg m0 .rdx).toNat < 2 ^ 64)
    (hB2 : size * newCap (reg m0 .rsi).toNat (reg m0 .rdx).toNat h.cap.toNat size + align ≤
      2 ^ 63) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m0 ∧
      rspOf st.data = rspOf m0 + 8#64 ∧ ReservePostFor size align rt S σ0 h m0 st.data) ∨
      (AtHandleError st ∧ reg st.data .rdi ≠ 0)) ⟨m0, Kraken.label! (ρ coreReserveSym)⟩ :=
  (reserve_he_relabel ρ hp hfg hhe hS hsize h0 σ0 h m0 hpre).mono fun _ hs => hs.imp_right
    fun ⟨he, hr⟩ => ⟨he, hr.elim (fun ⟨hc, _⟩ => absurd hc (by omega)) fun ⟨_, hr⟩ => hr hB2⟩

/-- **`reserve_alloc_relabel` with the bound of the new capacity**: it is at most `newCap`'s. -/
theorem reserve_cap_relabel [Host] (ρ : Label → Label) {k : Nat}
    (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k) {rt : Runtime} {S Sf size align : Nat}
    (hfg : FgSpecQ (ρ FinishGrow.fgSym) rt Sf size align) (hhe : ρ handleErrorSym = handleErrorSym)
    (hS : Sf + 48 ≤ S) (hsize : 0 < size) (h0 : 0 < align) (σ0 : RtState) (h : VecHdr)
    (m0 : MachineData) (hpre : ReservePreFor size align true rt S σ0 h m0)
    (hB1 : (reg m0 .rsi).toNat + (reg m0 .rdx).toNat < 2 ^ 64)
    (hB2 : size * newCap (reg m0 .rsi).toNat (reg m0 .rdx).toNat h.cap.toNat size + align ≤
      2 ^ 63) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m0 ∧
      rspOf st.data = rspOf m0 + 8#64 ∧ GrownPost size align rt S σ0 h
        (fun c => (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ≤ c ∧
          c ≤ newCap (reg m0 .rsi).toNat (reg m0 .rdx).toNat h.cap.toNat size) (reg m0 .rsi).toNat m0 st.data) ∨
      (AtHandleError st ∧ reg st.data .rdi ≠ 0)) ⟨m0, Kraken.label! (ρ coreReserveSym)⟩ :=
  (reserve_cap_heR (gs := []) (C := Conf.all) ρ hp hfg.toR hhe hS hsize h0 σ0 h m0 hpre .all).mono fun _ hs =>
    hs.imp_right fun ⟨he, hr⟩ => ⟨he, hr.elim (fun ⟨hc, _⟩ => absurd hc (by omega)) fun ⟨_, hr⟩ => hr hB2⟩

/-- **After `len + additional` overflowed, a copy of `do_reserve_and_handle` stops at
`handle_error` with RDI zero** (`CapacityOverflow`, not an allocation failure). -/
theorem reserve_ovf_relabel [Host] (ρ : Label → Label) {k : Nat}
    (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k) {rt : Runtime} {S Sf size align : Nat}
    (hfg : FgSpecQ (ρ FinishGrow.fgSym) rt Sf size align) (hhe : ρ handleErrorSym = handleErrorSym)
    (hS : Sf + 48 ≤ S) (hsize : 0 < size) (h0 : 0 < align) (σ0 : RtState) (h : VecHdr)
    (m0 : MachineData) (hpre : ReservePreFor size align true rt S σ0 h m0)
    (hov : 2 ^ 64 ≤ (reg m0 .rsi).toNat + (reg m0 .rdx).toNat) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m0 ∧
      rspOf st.data = rspOf m0 + 8#64 ∧ ReservePostFor size align rt S σ0 h m0 st.data) ∨
      (AtHandleError st ∧ reg st.data .rdi = 0)) ⟨m0, Kraken.label! (ρ coreReserveSym)⟩ :=
  (reserve_he_relabel ρ hp hfg hhe hS hsize h0 σ0 h m0 hpre).mono fun _ hs => hs.imp_right
    fun ⟨he, hr⟩ => ⟨he, hr.elim (fun ⟨_, h0⟩ => h0) fun ⟨hc, _⟩ => absurd hc (by omega)⟩

/-- **A copy of `do_reserve_and_handle` meets `ReserveSpecFor`** for the alignment its
`finish_grow`'s contract serves (`FgSpecQ`): `reserve_he_relabel`, `handle_error` a stop entry. -/
theorem reserve_specQ_relabel [Host] (ρ : Label → Label) {k : Nat}
    (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k) {rt : Runtime} {S Sf size align : Nat}
    (hfg : FgSpecQ (ρ FinishGrow.fgSym) rt Sf size align) (hhe : ρ handleErrorSym = handleErrorSym)
    (hS : Sf + 48 ≤ S) (hsize : 0 < size) (h0 : 0 < align) :
    ReserveSpecFor (ρ coreReserveSym) size align true rt S := fun σ0 h m0 hpre =>
  (reserve_he_relabel ρ hp hfg hhe hS hsize h0 σ0 h m0 hpre).mono fun _ hst =>
    hst.imp_right fun hr => hr.1.atStop

/-- **A copy of `do_reserve_and_handle` meets `ReserveSpecFor`**: `lean_vm_core`'s code with its
labels renamed by `ρ`, at the symbol `ρ coreReserveSym`, for elements of any positive size aligned to
a divisor of `8`, given the contract of `finish_grow`'s copy `ρ fgSym` with 48 bytes less of stack;
the copy calls the same `handle_error`. -/
theorem reserve_spec_relabel [Host] (ρ : Label → Label) {k : Nat}
    (hp : NativeRustcX64.Placed (code.map (relabel ρ)) k) {rt : Runtime} {S Sf size align : Nat}
    (hfg : FgSpec (ρ FinishGrow.fgSym) rt Sf size) (hhe : ρ handleErrorSym = handleErrorSym)
    (hS : Sf + 48 ≤ S) (hsize : 0 < size) (hdvd : align ∣ 8) (h0 : 0 < align) :
    ReserveSpecFor (ρ coreReserveSym) size align true rt S :=
  reserve_specQ_relabel ρ hp (fgSpecQ_of_fgSpec hfg hdvd) hhe hS hsize h0

/-- **`do_reserve_and_handle` of `lean_vm_core` meets `ReserveSpecFor`** for elements of any
positive size aligned to a divisor of `8`, given `finish_grow`'s contract with 48 bytes less of
stack. -/
theorem reserve_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S Sf size align : Nat}
    (hfg : FgSpec FinishGrow.fgSym rt Sf size) (hS : Sf + 48 ≤ S) (hsize : 0 < size)
    (hdvd : align ∣ 8) (h0 : 0 < align) :
    ReserveSpecFor coreReserveSym size align true rt S :=
  reserve_spec_relabel id (by rwa [map_relabel_id]) hfg rfl hS hsize hdvd h0

/-- **`do_reserve_and_handle` of `lean_vm_core`**, from the allocator's contracts: `finish_grow`
takes 80 bytes of stack and the allocator `Sr`, `do_reserve_and_handle` 48 more. -/
theorem reserve_core_spec [Host] {k kf : Nat} (hp : NativeRustcX64.Placed code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) {rt : Runtime} {S Sr size : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) (hsize : 0 < size)
    {align : Nat} (hdvd : align ∣ 8) (h0 : 0 < align) :
    ReserveSpecFor coreReserveSym size align true rt S :=
  reserve_spec hp (fg_spec hpf hmal hre (S := Sr + 80) (Nat.le_refl _)) (by omega) hsize hdvd h0

end

end ProverAsm.Runtime.X64.Reserve
