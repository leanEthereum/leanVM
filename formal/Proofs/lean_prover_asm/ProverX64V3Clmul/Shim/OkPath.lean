module

public import ProverX64V3Clmul.Shim.Dispatch
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts
public meta import ProverX64V3Clmul.Shim.Heap

/-!
# `leanvm_prover_prove`: the proof's bytes

`cpu::prove`'s result a proof: its length written to the output; longer than the buffer, its
buffer given back and the status `3` (`afterFree105`); else (`fits`) its bytes copied to the buffer
by `memcpy` (`memcpy_call`), its buffer given back, the first drop loop with the status `0`.
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

/-- At `.LBB32_28`: the proof's length written, within the buffer's capacity. -/
def QFits [Kraken.Labels] (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input) (r : Run)
    (dp : DataMem) (rb : List HeapBlock) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ bs, r.cpu C x = .ok bs ∧ bs.length ≤ c.cap ∧ PF C c x r dp rb rb bs.length 0 g d

/-- Past `memcpy`: the proof's bytes in the buffer. -/
def QCopied [Kraken.Labels] (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input)
    (r : Run) (dp : DataMem) (rb : List HeapBlock) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  ∃ bs, r.cpu C x = .ok bs ∧ bs.length ≤ c.cap ∧ PF C c x r dp rb rb bs.length 0 g d ∧
    BytesAt d.dmem c.buf bs

/-- Past the proof's buffer's `free`, the proof longer than the buffer's capacity. -/
def QLong [Kraken.Labels] (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input) (r : Run)
    (dp : DataMem) (rb : List HeapBlock) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ bs, r.cpu C x = .ok bs ∧ c.cap < bs.length ∧ PF C c x r dp rb [] bs.length 0 g d

/-- A word's 8 bytes read as `wordOf` does. -/
theorem natAt_wordOf {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {v : Nat}
    (h : NatAt R d a 8 v) : wordOf d a 8 = v :=
  (wordAt_of_digits h.1 fun i hi ↦ (h.2.1 i (by simpa [leBytes] using hi)).trans (by
    simp only [leBytes, List.getElem_map, List.getElem_range, Option.some.injEq]
    apply UInt8.toNat.inj
    simp only [UInt8.toNat_ofNat']
    omega)).2

/-- `a ≤ b` as the walk tests it. -/
theorem le_cond [Kraken.Labels] (env : Env) (a b : Sym) :
    (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval env =
      decide ((a.eval env).toNat ≤ (b.eval env).toNat) := by
  show (CmpOp.apply .ult .W64 _ _ || CmpOp.apply .eq .W64 _ _) = _
  simp only [CmpOp.apply, low_W64, BitVec.ult]
  by_cases h : (a.eval env).toNat < (b.eval env).toNat
  · simp [h, Nat.le_of_lt h]
  · by_cases h' : a.eval env = b.eval env
    · simp [h']
    · have : ¬ (a.eval env).toNat ≤ (b.eval env).toNat := fun hle ↦
        h' (BitVec.eq_of_toNat_eq (by omega))
      simp [h, h', this]

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop} {r : Run}

/-- **The output's capacity word** at a cut past `start`. -/
theorem out_cap (he : EntryHyp c x R) {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    (hA2 : A.rs[2]? = some (Reg64.rsi.idx, 32)) (hdirty : A.dirty = dirty0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH A P g s) :
    (Sym.load 2 8 8).eval (A.envAt c.k g s.data) = BitVec.ofNat 64 c.cap := by
  have hb2 : (A.envAt c.k g s.data).base 2 = c.outp := Env.base_eq (base2 hA2 hA.fixed s.data _)
  have hw : WordAt (fun _ ↦ True) c.m0.dmem (at' c.outp 8) c.cap := he.output.2.2.1.2 1 (by simp)
  show (A.envAt c.k g s.data).load 2 8 8 = _
  rw [load8, hb2]
  congr 1
  rw [← natAt_wordOf hw]
  exact wordOf_congr fun i hi ↦ by
    show s.data.dmem.get? _ = _
    rw [addr_add, outp_kept he hA0 hA2 hdirty hA (by omega)]

/-- **The output's buffer word** at a cut past `start`. -/
theorem out_buf (he : EntryHyp c x R) {A : Cut2} (hA0 : A.rs[0]? = some (17, frameSize + 8))
    (hA2 : A.rs[2]? = some (Reg64.rsi.idx, 32)) (hdirty : A.dirty = dirty0)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH A P g s) :
    (Sym.load 2 0 8).eval (A.envAt c.k g s.data) = c.buf := by
  have hb2 : (A.envAt c.k g s.data).base 2 = c.outp := Env.base_eq (base2 hA2 hA.fixed s.data _)
  have hw : WordAt (fun _ ↦ True) c.m0.dmem (at' c.outp 0) c.buf.toNat :=
    he.output.2.2.1.2 0 (by simp)
  show (A.envAt c.k g s.data).load 2 0 8 = _
  rw [load8, hb2]
  have : wordOf s.data.dmem (c.outp + BitVec.ofNat 64 0) 8 = c.buf.toNat := by
    rw [← natAt_wordOf hw]
    exact wordOf_congr fun i hi ↦ by
      rw [addr_add, outp_kept he hA0 hA2 hdirty hA (by omega)]
  show BitVec.ofNat 64 (wordOf s.data.dmem _ 8) = _
  rw [this]
  simp

end

end

end ProverX64V3Clmul.Shim
