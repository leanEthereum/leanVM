/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecStackClaims.Cut

  The cut predicates of `drop_glue::<Vec<(StackWeight, E)>>` (`GenF.Core.Ptr.DropGlueVecTStackWeightEE`, 102
  instructions): the fixed facts, the state between the parts, the loop's registers, and one claim's weight as the
  entry's memory holds it (`ElOk`), read off `StackWeightAtH` by `elOk_of`.

  The template: a prologue (labels 0 to 25) saving nine registers in an 80-byte frame, reading the length and the
  buffer `P`, and setting `s4 = 2^63`, `s6 = 1`, the cursor `s7` (the claim's address) and its end `s5`; a loop over
  the claims, whose body reads the weight's first word `t` (label 38) and tells the variants apart by its sign and
  `t xor 2^63` (labels 39 to 48: `Eq` at `t = 2^63`, `Ring` at `t = 2^63 + 1`, `PlacedRing` otherwise, its word the
  point's capacity), frees the weight's buffers (inline at labels 49 and 64, or at the shared site of label 26,
  entered with the buffer's offset in `a0` and its capacity in `a3`), then steps the cursor (label 36); the outer
  buffer's free (label 78); the epilogue (label 91).

  ## Main definitions

  * `Fx`, `St`, `Lp`, `ElOk`, `Slots`, `pro`

  ## Main results

  * `elOk_of`: a claim's weight in the entry's memory, from `StackWeightAtH`
  * `pro_keep`, `pro_slots`, `sh64`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecStackClaimsDefs
import Rv64mcFaithful.ProofF.Drop.DropGlueVecPairs
import Rv64mc.GenF.Tmpl.Core.Ptr.DropGlueVecTStackWeightEE

namespace Rv64mc.ProofF.Drop.StackClaims

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap LeanVM.Parameters
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Drop.VecVecForm (toNat_addc word_eq ne_of_toNat_ne)
open Rv64mc.ProofF.Drop.VecPairs (VecOk vecOk_of)
open Rv64mc.ProofF.Shared (Wr StackWeightAtH RingWeightOwnsH)
open Rv64mc.GenF.Core.Ptr.DropGlueVecTStackWeightEE (Link tmpl)

/-- The drop's fixed facts: the template, its links, `deallocate`'s contract, the image's allocator, the stack. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needD : Nat) (top : Word)
    (m0 : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  hD : DeallocSpecTC env p L.deallocate.idx needD
  hae : env.alloc = AllocEnv.image
  room : env.stackLimit.toNat + 80 + needD ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0

/-- The state between the parts: `sp`, the buffer `PW` in `s0`, the vector's address in `s1`, the allocator's static
in `s3`, the other callee-saved registers as at the entry, the frame's words as after the prologue (`M1`), the memory
outside the write set as at the entry, the static data, the code. -/
def St (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (regs : Reg → Word) (PW : Word)
    (r : Reg → Word) (M : MachineState) : Prop :=
  (r .x2 = top + 0xffffffffffffffb0#64 ∧ r .x8 = PW ∧ r .x9 = regs .x10 ∧ r .x19 = 0xa0002008#64 ∧
    r .x24 = regs .x24 ∧ r .x25 = regs .x25 ∧ r .x26 = regs .x26 ∧ r .x27 = regs .x27) ∧
    (∀ w : Word, top.toNat - 80 ≤ w.toNat → w.toNat < top.toNat → M.getMem w = M1.getMem w) ∧
    FrameW (Wr env top live own) m0 M ∧ env.Static M ∧ M.code = m0.code

/-- The loop's registers at claim `k` of `len`, the buffer at `P`: `deallocate`'s `self` in `s2`, `2^63` in `s4`,
`1` in `s6`, the cursor `s7` (the claim) and its end `s5`. -/
def Lp (P len k : Nat) (r : Reg → Word) : Prop :=
  r .x18 = 0xa0002010#64 ∧ r .x20 = 0x8000000000000000#64 ∧ r .x22 = 1#64 ∧ (r .x23).toNat = P + 80 * k ∧
    (r .x21).toNat = P + 80 * len

/-- **A claim's weight at `e`**, as the entry's memory holds it, owning `bs`: `Eq` (first word `2^63`, its point's
`Vec<E>` at `e + 8`), `Ring` (first word `2^63 + 1`, its `RingWeight`'s two `Vec<E>` at `e + 8` and `e + 32`), or
`PlacedRing` (any other first word, its `RingWeight`'s two `Vec<E>` at `e` and `e + 24`). -/
def ElOk (m0 : MachineState) (e : Nat) (bs : List Hole) : Prop :=
  (m0.getMem (BitVec.ofNat 64 e) = 0x8000000000000000#64 ∧ VecOk m0 (e + 8) bs) ∨
    (m0.getMem (BitVec.ofNat 64 e) = 0x8000000000000001#64 ∧
      ∃ bp bc, bs = bp ++ bc ∧ VecOk m0 (e + 8) bp ∧ VecOk m0 (e + 32) bc) ∨
    (m0.getMem (BitVec.ofNat 64 e) ≠ 0x8000000000000000#64 ∧ m0.getMem (BitVec.ofNat 64 e) ≠ 0x8000000000000001#64 ∧
      ∃ bp bc, bs = bp ++ bc ∧ VecOk m0 e bp ∧ VecOk m0 (e + 24) bc)

/-- A `RingWeight`'s two `Vec<E>` at `e + o` and `e + o + 24`, from `RingWeightOwnsH`. -/
theorem ring_ok {M : MachineState} {a : Word} {w : Model.RingWeightRust} {bs : List Hole} {e : Nat}
    (h : RingWeightOwnsH M a w bs) (ha : a.toNat = e) (he : e + 56 < 2 ^ 64) :
    ∃ bp bc, bs = bp ++ bc ∧ VecOk M e bp ∧ VecOk M (e + 24) bc := by
  obtain ⟨bp, bc, rfl, hp, hc⟩ := h
  exact ⟨bp, bc, rfl, vecOk_of hp (toNat_addc ha (o := 0) (by omega)) (by omega),
    vecOk_of hc (toNat_addc ha (o := 24) (by omega)) (by omega)⟩

/-- **A claim's weight as `StackWeightAtH` gives it**, at the address `e` it is at. -/
theorem elOk_of {M : MachineState} {a : Word} {sw : Model.StackWeightRust} {eb : List Hole} {e : Nat}
    (h : StackWeightAtH M a sw eb) (ha : a.toNat = e) (he : e + 80 < 2 ^ 64) : ElOk M e eb := by
  have h0 : a + BitVec.ofNat 64 0 = BitVec.ofNat 64 e := word_eq (toNat_addc ha (by omega))
  cases sw with
  | eq pt =>
    obtain ⟨ht, hv⟩ := h
    exact .inl ⟨by rw [← h0]; exact ht, vecOk_of hv (toNat_addc ha (o := 8) (by omega)) (by omega)⟩
  | ring w =>
    obtain ⟨ht, hw⟩ := h
    exact .inr (.inl ⟨by rw [← h0]; exact ht, by
      simpa only [Nat.add_assoc] using ring_ok hw (toNat_addc ha (o := 8) (by omega)) (by omega)⟩)
  | placedRing pl w =>
    obtain ⟨hn, -, hw⟩ := h
    rw [h0] at hn
    refine .inr (.inr ⟨fun ht => ?_, fun ht => ?_, ring_ok hw (toNat_addc ha (o := 0) (by omega)) (by omega)⟩)
    · rw [ht] at hn; exact absurd hn (by decide)
    · rw [ht] at hn; exact absurd hn (by decide)

/-- An outer capacity's byte size, `cap << 6 + cap << 4`, below `2^64`. -/
theorem sh64 {w : Word} {n : Nat} (hw : w.toNat = n) (h : 80 * n < 2 ^ 64) :
    (w <<< 6 + w <<< 4).toNat = 80 * n := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, hw]
  omega

/-- The frame's words after the prologue: the return address and the eight saved registers. -/
def Slots (top ret : Word) (regs : Reg → Word) (M1 : MachineState) : Prop :=
  M1.getMem (top + 0xfffffffffffffff8#64) = ret ∧ M1.getMem (top + 0xfffffffffffffff0#64) = regs .x8 ∧
    M1.getMem (top + 0xffffffffffffffe8#64) = regs .x9 ∧ M1.getMem (top + 0xffffffffffffffe0#64) = regs .x18 ∧
    M1.getMem (top + 0xffffffffffffffd8#64) = regs .x19 ∧ M1.getMem (top + 0xffffffffffffffd0#64) = regs .x20 ∧
    M1.getMem (top + 0xffffffffffffffc8#64) = regs .x21 ∧ M1.getMem (top + 0xffffffffffffffc0#64) = regs .x22 ∧
    M1.getMem (top + 0xffffffffffffffb8#64) = regs .x23

/-- The memory after the prologue: the nine saved registers. -/
def pro (m : MachineState) (top : Word) (regs : Reg → Word) : MachineState :=
  ((((((((m.setMem (top + 18446744073709551608#64) (regs .x1)).setMem (top + 18446744073709551600#64)
    (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
    (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64)
    (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).setMem (top + 18446744073709551552#64)
    (regs .x22)).setMem (top + 18446744073709551544#64) (regs .x23)

/-- **The prologue's stores lie in the frame**: a word at or above `top`, or below `top - 80`, is kept. -/
theorem pro_keep {m : MachineState} {top : Word} {regs : Reg → Word} (ht : 80 ≤ top.toNat) {w : Word}
    (hw : top.toNat ≤ w.toNat ∨ w.toNat < top.toNat - 80) : (pro m top regs).getMem w = m.getMem w := by
  unfold pro
  simp (disch := (apply ne_of_toNat_ne; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only
    [MachineState.getMem_setMem_ne]

theorem pro_slots {m : MachineState} {top : Word} {regs : Reg → Word} :
    Slots top (regs .x1) regs (pro m top regs) := by
  unfold pro Slots
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp (disch := (apply ne_of_toNat_ne; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]; omega)) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]

end Rv64mc.ProofF.Drop.StackClaims
