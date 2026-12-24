module

public import ProverAsm.Layout.TableFill.FillDisp

/-!
# `Table::fill`: the words a cut knows at the dispatch kit's head

`wordAt_usize`: a `usize` word as a `WordAt` of its low bytes. At a cut `B` with the head's regions (`rsH`): a word
`B` states in its frame (`b_usize`), as a frame address (`b_ptr`) or a ghost (`b_var`). `frame_byte`: a frame byte from offset `32` is a byte of the kit's frame off the
slots of `DEREF`'s, `JUMP`'s and `Arith`'s sites. `frame_nw'`: the frame's ranges do not wrap around.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverX64V3Clmul.DispKit
open ProverAsm.Commit.X64 (InRange.exists)

@[expose] public section

/-- A `usize` below `256 ^ m` is the word of its low `m` bytes. -/
theorem wordAt_usize {d : DataMem} {a : BitVec 64} {v m : Nat} (h : UsizeAt d a v) (hm : m ≤ 8)
    (hv : v < 256 ^ m) : WordAt d a m v :=
  wordAt_of_digits hv fun i hi => by
    rw [ProverAsm.Bus.X64.bytes_of_usizeAt h i (by omega)]
    simp only [Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1, Nat.pow_mul]

section
variable [Host] {k : Nat} {O : Offs} {c : Call} {B : Cut2} (hB : B.rs = rsH O)
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
  (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) B P g st)
include hB hA

theorem b_base0 (d : MachineData) : (B.envAt k g d).base 0 = fb O c := by
  rw [rsH_base (B := B) hB g d (r := 0) (j := 17) (n := O.fsz + 8) rfl]
  exact eq_sub_of_add_eq hA.fixed.base

omit hB in
/-- **A word the cut knows** in region `r`. -/
theorem b_usizeR {r o : Nat} {v : Sym} (hw : (⟨r, o, 8, v⟩ : Write) ∈ B.words) :
    UsizeAt st.data.dmem ((B.envAt k g st.data).base r + BitVec.ofNat 64 o) (v.eval (B.envAt k g st.data)).toNat :=
  ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi => by
    rw [addr_add]
    exact hA.m.known _ hw i hi

/-- **A frame word the cut knows.** -/
theorem b_usize {o : Nat} {v : Sym} (hw : (⟨0, o, 8, v⟩ : Write) ∈ B.words) :
    UsizeAt st.data.dmem (fb O c + BitVec.ofNat 64 o) (v.eval (B.envAt k g st.data)).toNat := by
  have h := b_usizeR hA hw
  rwa [b_base0 hB hA] at h

/-- **A frame word the cut knows to be a frame address.** -/
theorem b_ptr {o x : Nat} {z : Int} (hw : (⟨0, o, 8, .ptr 0 z⟩ : Write) ∈ B.words)
    (hz : BitVec.ofInt 64 z = BitVec.ofNat 64 x) :
    WordAt st.data.dmem (fb O c + BitVec.ofNat 64 o) 8 (fb O c + BitVec.ofNat 64 x).toNat := by
  have h := b_usize hB hA hw
  rw [show (Sym.ptr 0 z).eval (B.envAt k g st.data) = (B.envAt k g st.data).base 0 + BitVec.ofInt 64 z from rfl,
    b_base0 hB hA, hz] at h
  exact wordAt_usize h le_rfl (BitVec.isLt _)

/-- **A frame word the cut knows to be a ghost.** -/
theorem b_var {o j : Nat} (hw : (⟨0, o, 8, .var j⟩ : Write) ∈ B.words) :
    UsizeAt st.data.dmem (fb O c + BitVec.ofNat 64 o) (g j).toNat :=
  b_usize hB hA hw

end

section
variable [Host] {O : Offs} {c : Call} (he : Entry c) (hS : O.fsz ≤ c.S)
include he hS

omit hS in
/-- A byte of the frame from offset `32`: a byte of the kit's frame from `40`, off the slots `DEREF`'s, `JUMP`'s and
`Arith`'s sites have (the lock's address at `32`, the poison flag at `24`). -/
theorem frame_byte (hO : FrameNums O c) {K : DispSite} (hKf : K.fsz = O.fsz + 16)
    (hsl : K.slots = [(32, 8, .lock), (24, 4, .zero)]) {x n : Nat} (hx : 32 ≤ x) (hxn : x + n ≤ O.fsz) {p : BitVec 64}
    (hp : InRange (fb O c + BitVec.ofNat 64 x) n p) :
    ∃ o, 16 ≤ o ∧ o < K.fsz ∧ OffSlots K (kctx O c 0) o ∧ p = (kctx O c 0).base + BitVec.ofNat 64 o := by
  obtain ⟨i, hi, rfl⟩ := InRange.exists hp
  have hf : FrameOk K (kctx O c 0) := kframeOk he hO hKf 0
  refine ⟨x + i + 8, by omega, by omega, fun s hs => ?_, ?_⟩
  · rw [hsl] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> dsimp only
    · exact offSlot_of hf (by omega) (by omega) (.inr (by omega))
    · exact offSlot_of hf (by omega) (by omega) (.inr (by omega))
  · show _ = fb O c - 8#64 + BitVec.ofNat 64 (x + i + 8)
    rw [fb_off, addr_add]

theorem frame_nw' {x n : Nat} (hxn : x + n ≤ O.fsz + 8) : NoWrap (fb O c + BitVec.ofNat 64 x) n := by
  have h := frame_nw he hS (O := O)
  unfold NoWrap at h ⊢
  by_cases hn : n = 0
  · subst hn; omega
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

end

end

end ProverAsm.Layout.TableFill
