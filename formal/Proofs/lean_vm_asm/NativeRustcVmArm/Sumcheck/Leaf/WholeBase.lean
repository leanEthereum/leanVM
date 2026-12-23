module

public import NativeRustcVmArm.Sumcheck.Leaf.WholeExec
public import NativeRustcVmArm.Sumcheck.Leaf.Last

/-! Register and spill-slot invariants for the whole-rate-block loop. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model

@[expose] public section

/-- The loop arguments and counters, indexed by the number of blocks already absorbed. -/
def fullReg (m : MachineData) (r : RowsW) (P : BitVec 64) (n : Nat) : XReg → BitVec 64
  | .X19 => rb m r P - BitVec.ofNat 64 (8 * r.zeros) + 64#64
  | .X20 => BitVec.ofNat 64 (17 * n + 16)
  | .X21 => BitVec.ofNat 64 (width r)
  | .X22 => BitVec.ofNat 64 (136 * nBlocks r)
  | .X23 => BitVec.ofNat 64 (136 * n)
  | .X24 => BitVec.ofNat 64 r.zeros
  | .X25 => BitVec.ofNat 64 (17 * nBlocks r)
  | .X26 => BitVec.ofNat 64 (8 * r.row)
  | .X27 => BitVec.ofNat 64 r.bytes.length
  | .X28 => BitVec.ofNat 64 (k m * (8 * r.row))
  | .X29 => 0#64 - BitVec.ofNat 64 (8 * r.zeros)
  | _ => 0

/-- The callee-saved loop registers. -/
def FullRegs (m : MachineData) (r : RowsW) (P : BitVec 64) (n : Nat) (d : MachineData) : Prop :=
  ∀ x ∈ fullKept, (d.regs.getXReg x).toBitVec = fullReg m r P n x

/-- The arguments spilled by the loop and the row bounds it will reload. -/
structure FullScratch (m : MachineData) (r : RowsW) (P : BitVec 64) (d : MachineData) : Prop where
  s8 : NativeRustcVm.WordAt d.dmem (off (fb m) 8) (UInt64.ofBitVec P)
  s16 : NativeRustcVm.WordAt d.dmem (off (fb m) 16) m.regs.X2
  s24 : NativeRustcVm.WordAt d.dmem (off (fb m) 24) m.regs.X0
  s36 : NativeRustcVm.BytesAt d.dmem (off (fb m) 36) (List.replicate 4 0)
  s40 : NativeRustcVm.WordAt d.dmem (off (fb m) 40) (rowEnd r (k m)).toUInt64
  s48 : NativeRustcVm.WordAt d.dmem (off (fb m) 48) (rowStart r (k m)).toUInt64

/-- The state shared by all lanes of whole block `n`. -/
structure FullCtx (m : MachineData) (r : RowsW) (P : BitVec 64) (n : Nat) (d : MachineData) : Prop where
  body : Body m d
  regs : FullRegs m r P n d
  scratch : FullScratch m r P d

end

public section

variable {m d d' : MachineData} {r : RowsW} {P : BitVec 64} {n : Nat}

/-- Keeping the frame's low 56 bytes keeps the loop's spills. -/
theorem FullScratch.keep (s : FullScratch m r P d)
    (h : ∀ o < 56, d'.dmem.get? (off (fb m) o) = d.dmem.get? (off (fb m) o)) :
    FullScratch m r P d' := by
  have keepBytes {o : Nat} {bs : List UInt8} (hn : o + bs.length ≤ 56)
      (hw : NativeRustcVm.BytesAt d.dmem (off (fb m) o) bs) :
      NativeRustcVm.BytesAt d'.dmem (off (fb m) o) bs := by
    intro j hj
    rw [off_add, h _ (by omega), ← off_add]
    exact hw j hj
  exact ⟨keepBytes (by rw [length_wordBytes]; native_decide) s.s8,
    keepBytes (by rw [length_wordBytes]; native_decide) s.s16,
    keepBytes (by rw [length_wordBytes]; native_decide) s.s24,
    keepBytes (by native_decide) s.s36, keepBytes (by rw [length_wordBytes]; native_decide) s.s40,
    keepBytes (by rw [length_wordBytes]) s.s48⟩

/-- A lane path only changes caller-saved registers, its lane, and its control state. -/
theorem FullCtx.keep (s : FullCtx m r P n d) (hb : Body m d')
    (hr : ∀ x ∈ fullKept, d'.regs.getXReg x = d.regs.getXReg x)
    (hm : ∀ o < 56, d'.dmem.get? (off (fb m) o) = d.dmem.get? (off (fb m) o)) :
    FullCtx m r P n d' :=
  ⟨hb, fun x hx ↦ (congrArg UInt64.toBitVec (hr x hx)).trans (s.regs x hx), s.scratch.keep hm⟩

end
end NativeRustcVmArm.Sumcheck.Leaf
