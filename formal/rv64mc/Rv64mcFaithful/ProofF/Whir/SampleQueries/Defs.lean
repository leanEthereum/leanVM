/-
  Rv64mcFaithful.ProofF.Whir.SampleQueries.Defs

  What the parts of `sample_queries`' proof (`Rv64mc.GenF.Verifier.Whir.SampleQueries`, 164 instructions) share: the
  entry's facts (`Ent`), the thirteen saved words (`Sv`), what every part keeps (`Kp`), the frame's locals (`Loc`:
  the slot, the count, the transcript, and the result's header `cap = count`, `ptr`, `len`), the result's words
  (`Res`), and the heap with the result's block (`Hb`).

  ## Main definitions

  * `tabW`, `Ent`, `Sv`, `Kp`, `Loc`, `Res`, `Hb`, `spg`

  ## Main results

  * `toNat_shr`, `toNat_shl`, `debruijn_table`
-/

import Rv64mcFaithful.ProofF.Whir.Contracts
import Rv64mcFaithful.ProofF.Shared.Contracts.Transcript
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mc.TacticH.SymTH
import Rv64mc.Proof.Whir.SampleQueriesP.Model
import Rv64mc.GenF.Tmpl.Verifier.Whir.SampleQueries

namespace Rv64mc.ProofF.Whir.SampleQueries

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared (DstOk)
open Rv64mc.GenF.Verifier.Whir.SampleQueries (Link tmpl)

/-- The image's nine doublewords holding the de Bruijn table's 64 bytes (from `0xa0000643`), from `0xa0000640`. -/
def tabW : List Word := [0x03070201003a3b2a#64, 0x091c0e190413080d#64, 0x0f261a1105281422#64,
  0x1536231f0a301d2e#64, 0x18120c063f392932#64, 0x1e2f2d251027211b#64, 0x2420170b3e383135#64,
  0x3c332b163d37342c#64, 0x03070201003a3b2a#64]

/-- **The de Bruijn table's entry for `2^h`** read from `tabW`: `h`. -/
theorem debruijn_table : ∀ h : Fin 64, ∃ k, ∃ hk : k < 9,
    alignToDword (0xa0000643#64 + ((BitVec.ofNat 64 (2 ^ h.val) &&& 0#64 - BitVec.ofNat 64 (2 ^ h.val)) *
      0x0218a392cd3d5dbf#64) >>> 58) = 0xa0000640#64 + BitVec.ofNat 64 (8 * k) ∧
    BitVec.zeroExtend 64 (extractByte tabW[k] (byteOffset (0xa0000643#64 +
      ((BitVec.ofNat 64 (2 ^ h.val) &&& 0#64 - BitVec.ofNat 64 (2 ^ h.val)) * 0x0218a392cd3d5dbf#64) >>> 58))) =
      BitVec.ofNat 64 h.val := by
  decide

theorem toNat_shr {w : Word} {k : Nat} : (w >>> k).toNat = w.toNat / 2 ^ k := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem toNat_shl {w : Word} {k : Nat} (h : w.toNat * 2 ^ k < 2 ^ 64) : (w <<< k).toNat = w.toNat * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt h

/-- The sponge's address, `a1` (the transcript's `sponge` field is at `0`). -/
abbrev spg (regs : Reg → Word) : Word := spongeAddr regs

/-- **The entry's facts**: the template and its callees, the image's allocator and static data, the contract's
precondition (`own = []`), its stopping hypothesis and its continuation. -/
structure Ent (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needD : Nat) (t : Model.TState)
    (live : List Hole) (τ : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) (regs : Reg → Word)
    (m : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  hD : L.d_ALLOCATOR.addr = 0xa0002008#64
  hdA : L.d_c8_14ca7de5.addr = 0xa00003d0#64
  hdB : L.d_c64_b1d69b10.addr = 0xa0000643#64
  hmul : (0xa00003d0#64, 0x0218a392cd3d5dbf#64) ∈ env.data
  htab : ∀ k (h : k < 9), (0xa0000640#64 + BitVec.ofNat 64 (8 * k), tabW[k]) ∈ env.data
  haff : AffSpecT env p L.allocateFirstFit.idx
  hhalt : HaltH env p L.halt.idx
  hcov : AbortsH env p L.capacityOverflow.idx 0
  hdup : Shared.DuplexC env p L.duplex.idx needD
  ra : regs .x1 = ret
  sp : regs .x2 = top
  stk : env.stackLimit.toNat + 176 + needD ≤ top.toNat
  st : env.Static m
  pre : QueriesPre env t live [] τ regs m
  heap : HeapPre env.alloc live [] τ m
  al : top.toNat % 16 = 0
  win : WindowsH env top m
  hstop : ∀ fr st r' m', HeapStop env.alloc τ (queriesP regs m) regs m r' m' →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩
  hk : ∀ r' m', HoldsTH.post env
    (fun regs m r' m' => HeapPost env.alloc live [] τ (queriesP regs m) (QueriesPost t live [] τ regs m r' m') m')
    (HeapW env live [] QueriesOut) ret top regs m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The thirteen words the prologue saves. -/
def Sv (top ret : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    M.getMem (top + 18446744073709551560#64) = regs .x21 ∧ M.getMem (top + 18446744073709551552#64) = regs .x22 ∧
    M.getMem (top + 18446744073709551544#64) = regs .x23 ∧ M.getMem (top + 18446744073709551536#64) = regs .x24 ∧
    M.getMem (top + 18446744073709551528#64) = regs .x25 ∧ M.getMem (top + 18446744073709551520#64) = regs .x26 ∧
    M.getMem (top + 18446744073709551512#64) = regs .x27

/-- **What every part keeps**: the saved words, the contract's frame from the entry, the static data, the code. -/
def Kp (env : EnvH) (live : List Hole) (top ret : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Sv top ret regs M ∧ FrameW (HeapW env live [] QueriesOut regs m) m M ∧ env.Static M ∧ M.code = m.code

/-- **The frame's locals**: the slot, the count, the transcript, the result's capacity (the count), pointer `P` and
length `len`. -/
def Loc (top : Word) (regs : Reg → Word) (P : Word) (len : Nat) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551440#64) = regs .x10 ∧ M.getMem (top + 18446744073709551448#64) = regs .x13 ∧
    M.getMem (top + 18446744073709551456#64) = regs .x11 ∧ M.getMem (top + 18446744073709551464#64) = regs .x13 ∧
    M.getMem (top + 18446744073709551472#64) = P ∧
    M.getMem (top + 18446744073709551480#64) = BitVec.ofNat 64 len

/-- **The result's words** `r` from `P`. -/
def Res (P : Word) (r : List Word) (M : MachineState) : Prop :=
  ∀ k (h : k < r.length), M.getMem (P + BitVec.ofNat 64 (8 * k)) = r[k]

/-- **The heap with the result's block** at `P` (`8 count` bytes, `count > 0`): in use, new, ending below `τ` plus
the peak. -/
def Hb (env : EnvH) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m : MachineState) (P : Word)
    (M : MachineState) : Prop :=
  ∃ h' : LHeap, AllocAt env.alloc M h' (⟨P.toNat, alignSize (8 * (regs .x13).toNat)⟩ :: live) ∧
    (⟨P.toNat, alignSize (8 * (regs .x13).toNat)⟩ : Hole) ∉ live ∧
    P.toNat + alignSize (8 * (regs .x13).toNat) ≤ τ + queriesP regs m

/-- **The outer loop's head** (label 78) with `k` positions sampled: the depth `d` in `s0`, the mask in `s3`, the
buffer `P` in `s4`, `0x81` in `s7`, `k` in `s11`, the ground's tag word in `a4`; the Model's run from the entry is
its loop from the positions `r` so far and the state `tc`, with fuel `F` enough for the `count - k` left. -/
def OI (env : EnvH) (t : Model.TState) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word)
    (m : MachineState) (P : Word) (d k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551440#64 ∧ R .x8 = BitVec.ofNat 64 d ∧
    R .x19 = regs .x12 + 18446744073709551615#64 ∧ R .x20 = P ∧ R .x23 = 129#64 ∧ R .x27 = BitVec.ofNat 64 k ∧
    R .x14 = M.getMem (spg regs) ∧ Kp env live top ret regs m M ∧ Hb env live τ regs m P M ∧
    Model.log2StrictRust (regs .x12) = some d ∧ (regs .x13).toNat < 2 ^ 60 ∧ k < (regs .x13).toNat ∧
    Loc top regs P k M ∧
    ∃ (r : List Word) (tc : Model.TState) (F : Nat), r.length = k ∧ (regs .x13).toNat ≤ F + k ∧ Res P r M ∧
      Rv64mc.Spec.Transcript.SpongeAt M (spg regs) tc.sponge ∧
      (Model.sampleQueriesRust (regs .x12) (regs .x13).toNat).run t =
        (Model.sampleQueriesLoop (regs .x12) d (regs .x13).toNat F r).run tc

/-- The 128-bit sample of the limbs `c0`, `c1` (`Model.sampleWord`'s form). -/
def word (c0 c1 : Word) : BitVec 128 := c0.setWidth 128 ||| c1.setWidth 128 <<< 64

/-- **The inner loop's head** (label 105) with `k` positions so far: as `OI`, and the count in `s1`, `8 k` in `s5`,
the sample's limbs `c0` in `s9` and `c1` in `s2` (`c1 << 1` in `s10`), the shift `sh` in `a0` and `sh + d` in `s6`;
the Model's run is the outer loop from `queryChunks` of the sample at `sh`, the next chunk pushed (`sh + d ≤ 128`). -/
def II (env : EnvH) (t : Model.TState) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word)
    (m : MachineState) (P : Word) (d k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551440#64 ∧ R .x8 = BitVec.ofNat 64 d ∧
    R .x19 = regs .x12 + 18446744073709551615#64 ∧ R .x20 = P ∧ R .x23 = 129#64 ∧ R .x27 = BitVec.ofNat 64 k ∧
    R .x9 = regs .x13 ∧ R .x21 = BitVec.ofNat 64 (8 * k) ∧
    R .x14 = M.getMem (spg regs) ∧ Kp env live top ret regs m M ∧ Hb env live τ regs m P M ∧
    Model.log2StrictRust (regs .x12) = some d ∧ (regs .x13).toNat < 2 ^ 60 ∧ k < (regs .x13).toNat ∧
    Loc top regs P k M ∧
    ∃ (c0 c1 : Word) (sh : Nat) (r : List Word) (tc : Model.TState) (F G : Nat),
      R .x25 = c0 ∧ R .x18 = c1 ∧ R .x26 = c1 <<< 1 ∧ R .x10 = BitVec.ofNat 64 sh ∧
      R .x22 = BitVec.ofNat 64 (sh + d) ∧ r.length = k ∧ sh + d ≤ 128 ∧ (regs .x13).toNat ≤ G + k ∧
      (regs .x13).toNat ≤ F + k + 1 ∧ Res P r M ∧ Rv64mc.Spec.Transcript.SpongeAt M (spg regs) tc.sponge ∧
      (Model.sampleQueriesRust (regs .x12) (regs .x13).toNat).run t =
        (Model.sampleQueriesLoop (regs .x12) d (regs .x13).toNat F
          (Model.queryChunks (word c0 c1) (regs .x12) d (regs .x13).toNat G sh r)).run tc

end Rv64mc.ProofF.Whir.SampleQueries
