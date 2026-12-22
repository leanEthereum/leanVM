module

public import ProverAsm.Witness.X64.Transpose.Stage
public import ProverAsm.Witness.X64.Lanes.Template

/-!
# A stage of the `lanes` closure's transpose, between two cuts

The transpose of the `lanes` closure (`ProverAsm.Witness.X64.Lanes.Template`) keeps its 16 YMM
registers spilled in the frame (offsets `704` to `1216`) between its stages: the swap loops for
`j = 8, 4, 2, 1` (their heads `stageAt`), then the `vpshufb` fix and `transpose4`, which store the
transposed rows at offset `96`. A stage is a walk between two of these points, an instance of
`ProverAsm.Witness.X64.Transpose.Stage` for the closure's setting `lanesT` (its code, its frame of
1248 bytes, its constants `lanesTables`): the template `stageS rc di` has RCX at frame offset `rc`,
RDI `di` (the swap loop's counter) and YMM9 the `j = 8` mask.

- `StageOk m rc di`: the machine state `m` is what `stageS rc di` describes, the constants in
  memory (`ConstsIn`);
- `NextOk`, `EndOk`, `stage_step`, `stage_last`: the generic stage's, for the closure's registers.
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1

export ProverAsm.Witness.X64.Transpose (FrameRange srcOf)

@[expose] public section

/-- The frame's size from the aligned RSP. -/
def frameSize : Nat := 1248

/-- **The closure's transpose's setting.** -/
def lanesT : Transpose.Setting where
  code := code
  frameSize := frameSize
  tables := lanesTables

/-- YMM9's lanes: the `j = 8` mask. -/
def mask8Lanes : List Sym := [.lit mask8, .lit mask8, .lit mask8, .lit mask8]

/-- A stage's registers: RCX at frame offset `rc`, RDI `di`. -/
def stageRegs (rc : Int) (di : Nat) : List (Reg64 × Sym) := [(.rcx, .ptr 0 rc), (.rdi, .lit di)]

/-- A stage's vector registers: YMM9 the mask. -/
def stageVregs : List (RegMm × List Sym) := [(.mm9, mask8Lanes)]

/-- **A stage's template**: the frame, the constants, RCX at frame offset `rc`, RDI `di`, YMM9. -/
def stageS (rc : Int) (di : Nat := 0) : SState := Transpose.stageS lanesT (stageRegs rc di) stageVregs

/-- What a stage's end must say: RSP the frame's base, the writes in the frame's bytes `[lo, hi)`. -/
def EndOk (S : SState) (lo hi : Nat) : Bool := Transpose.EndOk lanesT S lo hi

/-- What a stage's end must say for the next stage: `EndOk`, RCX at frame offset `rc'`, RDI `di'`,
YMM9 the mask. -/
def NextOk (S : SState) (rc' : Int) (di' lo hi : Nat) : Bool :=
  Transpose.NextOk lanesT S (stageRegs rc' di') stageVregs lo hi

section
variable [Kraken.Labels]

/-- The constants' regions. -/
def constRegions : List (BitVec 64 × Nat) := lanesT.constRegions

/-- **The constants in memory `d`**, apart from the frame at `f`. -/
abbrev ConstsIn (d : DataMem) (f : BitVec 64) : Prop := Transpose.ConstsIn lanesT d f

/-- **A stage's start**: the machine state `m` is what `stageS rc di` describes. -/
abbrev StageOk (m : MachineData) (rc : Int) (di : Nat := 0) : Prop :=
  Transpose.StageOk lanesT m (stageRegs rc di) stageVregs

/-- The template's environment at a machine state. -/
def stageEnv (m : MachineData) : Env := lanesT.env m

end

end

public section

theorem forms_ok (rc : Int) (di : Nat) : Transpose.FormsOk (stageRegs rc di) stageVregs = true := by
  simp [Transpose.FormsOk, stageRegs, stageVregs, mask8Lanes, Transpose.SymOk]

variable [Kraken.Labels]

/-- YMM9 of a stage's start: the mask in its four lanes. -/
theorem StageOk.ymm9 {m : MachineData} {rc : Int} {di : Nat} (h : StageOk m rc di) (j : Nat)
    (hj : 64 * j < 512) : lane64 (m.zmms.get512 .mm9) j =
      if j < 4 then BitVec.ofNat 64 mask8 else 0 := by
  rw [h.vregs (.mm9, mask8Lanes) (by simp [stageVregs]) j hj]
  rcases j with _ | _ | _ | _ | j
  all_goals first
    | rfl
    | (rw [ite_eq_right (by omega)]
       simp [vlaneAt, mask8Lanes, Transpose.symVal])

end

section
variable [Host]

/-- **A stage**: `Transpose.stage_last` for the closure. -/
public theorem stage_last {k i j : Nat} {rc : Int} {di : Nat} {S' : SState} {lo hi : Nat}
    (hp : Placed code k) (hw : run code (jumpTable code) [j] i (stageS rc di) = some [⟨[], S', .at j⟩])
    (hn : EndOk S' lo hi = true) {m : MachineData} (h : StageOk m rc di) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + j) ∧
      Match (stageEnv m) S' st.data ∧ rspOf st.data = rspOf m ∧
      (∀ r, S'.reg r = some (.reg r) → st.data.regs.get64 r = m.regs.get64 r) ∧
      SameOutside m.dmem st.data.dmem (FrameRange (rspOf m) lo hi)) ⟨m, Host.addrOf (k + i)⟩ :=
  Transpose.stage_last (T := lanesT) hp hw hn (forms_ok rc di) h

/-- **A stage before another**: `Transpose.stage_step` for the closure. -/
public theorem stage_step {k i j : Nat} {rc rc' : Int} {di di' : Nat} {S' : SState} {lo hi : Nat}
    (hp : Placed code k) (hw : run code (jumpTable code) [j] i (stageS rc di) = some [⟨[], S', .at j⟩])
    (hn : NextOk S' rc' di' lo hi = true) {m : MachineData} (h : StageOk m rc di) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + j) ∧
      Match (stageEnv m) S' st.data ∧ StageOk st.data rc' di' ∧ rspOf st.data = rspOf m ∧
      (∀ r, S'.reg r = some (.reg r) → st.data.regs.get64 r = m.regs.get64 r) ∧
      SameOutside m.dmem st.data.dmem (FrameRange (rspOf m) lo hi)) ⟨m, Host.addrOf (k + i)⟩ :=
  Transpose.stage_step (T := lanesT) hp hw hn (forms_ok rc di) (forms_ok rc' di') h

end

end ProverAsm.Witness.X64.Lanes
