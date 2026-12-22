module

public import ProverAsm.Bus.X64.Products.Chunks.FoldScalar.Run
public import ProverAsm.Runtime.X64.GotSlots
public import ProverX64V3Clmul.Pool.FinishCounts.Head

/-!
# `fold_scalar`'s trampoline: a claim's hypotheses (x86-64)

- `Hyp`: what a claim's run needs, `Ctx` with `FoldScalarJobSpec`'s hypotheses, the job's
  invariant's and the runtime's; `Hyp.mem`, the words the trampoline reads; `Hyp.valsFit`, each
  task's values fill its chunk.
- `headEnv`: the task loop's head's environment, the frame and the words the head reads
  (`headRo`), read-only; `Step` states its facts as lemmas.
- Byte ranges of two or three words (`bytes16`, `bytes24`).
-/

namespace ProverAsm.Bus.X64.Products.FoldScalarTramp

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Bus.GkrQuaternaryLayerStateClosure0
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Model.Gkr ProverAsm.Bus.X64.Products.ChunksArith
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Calib (stackBelow_toNat)

@[expose] public section

/-- The claim's hypotheses: `Ctx`, `FoldScalarJobSpec`'s, the job's invariant's and the runtime's. -/
structure Hyp [Kraken.Labels] (rt : Runtime) (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64)
    (dtp : Nat) (lines : Nat → BitVec 64 × Nat) (S S' : Nat) (y : ChunksView)
    (a b p c e : BitVec 64) (R fullRows : Nat) (identity : List (Nat × Nat)) (values : Array E)
    (r : E) (inputs : BitVec 64 → Prop) (cl : Claim) (m : MachineData) : Prop
    extends Ctx S S' y inputs cl m where
  chain : y.chain =
    [(y.w0, a.toNat), (a, b.toNat), (b, p.toNat), (off b 8, c.toNat), (c, R), (p, e.toNat)]
  hw : y.width = 4 * R
  R0 : 0 < R
  hl : y.len = 4 * fullRows
  dst8 : y.dst.toNat % 8 = 0
  sorted : Sorted identity
  vrows : 2 * fullRows ≤ values.size / 4
  vsz : 24 * values.size < 2 ^ 63
  nwb : NoWrap b 16
  ro : RodataIn m.dmem
  reads : Reads inputs (fun d ↦ FoldWindowEnvAt inputs d e identity values r) m.dmem
  ap : ∀ q, inputs q ∨ RodataBytes q → ¬ y.Dst q
  rtat : RtAt rt σ m.dmem
  offrt : ∀ q, JF y inputs q ∨ scratchRet m S q → OffRt σ T tbs dtp lines q

/-- The words the head reads, its environment's read-only regions `1` to `6`: `w0`'s two, the
view, `a`'s, `b`'s two, `c`'s, `p`'s. -/
def headRo (y : ChunksView) (a b c p : BitVec 64) : List (BitVec 64 × Nat) :=
  [(y.w0, 16), (y.v, 24), (a, 8), (b, 16), (c, 8), (p, 8)]

/-- The head's environment at `st`, task `t`: the frame from the call's return slot (RSP at its
offset 8), the words the head reads; the quotient and the remainder of the length by the width;
the return address after `b4`'s call. -/
def headEnv [Host] (k : Nat) (m : MachineData) (y : ChunksView) (a b c p : BitVec 64)
    (st : MachineData) : Env :=
  { Env.ofMachine st ((stackBelow m 32, 40) :: headRo y a b c p)
      (fun i ↦ if i = 0 then BitVec.ofNat 64 (y.len / y.width) else BitVec.ofNat 64 (y.len % y.width))
      (Host.addrOf (k + b4Offset + b4.length)).toBitVec with
    roRegions := [1, 2, 3, 4, 5, 6] }

end

public section

theorem wordAt_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := by
  rw [← h.2]
  unfold wordOf
  exact (digits_div (b := fun j ↦ ((d.get? (a + BitVec.ofNat 64 j)).getD 0).toNat)
    (fun _ ↦ UInt8.toNat_lt _) 8).1

theorem divS_eq (S : SState) : divS S = afterDiv 0 1 S := rfl

theorem off_add (x : BitVec 64) (i j : Nat) : off x i + BitVec.ofNat 64 j = x + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A byte of the 16 bytes from `x`, from the words at `x` and `x + 8`. -/
theorem bytes16 {P : BitVec 64 → Prop} {x : BitVec 64} (h0 : ∀ i < 8, P (x + BitVec.ofNat 64 i))
    (h1 : ∀ i < 8, P (off x 8 + BitVec.ofNat 64 i)) : ∀ i < 16, P (x + BitVec.ofNat 64 i) := by
  intro i hi
  by_cases h : i < 8
  · exact h0 i h
  · have := h1 (i - 8) (by omega)
    rwa [off_add, show 8 + (i - 8) = i by omega] at this

/-- A byte of the 24 bytes from `x`, from the words at `x`, `x + 8` and `x + 16`. -/
theorem bytes24 {P : BitVec 64 → Prop} {x : BitVec 64} (h0 : ∀ i < 8, P (x + BitVec.ofNat 64 i))
    (h1 : ∀ i < 8, P (off x 8 + BitVec.ofNat 64 i)) (h2 : ∀ i < 8, P (off x 16 + BitVec.ofNat 64 i)) :
    ∀ i < 24, P (x + BitVec.ofNat 64 i) := by
  intro i hi
  by_cases h : i < 16
  · exact bytes16 h0 h1 i h
  · have := h2 (i - 16) (by omega)
    rwa [off_add, show 16 + (i - 16) = i by omega] at this

section
variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {dtp : Nat}
  {lines : Nat → BitVec 64 × Nat} {S S' : Nat} {y : ChunksView} {a b p c e : BitVec 64}
  {R fullRows : Nat} {identity : List (Nat × Nat)} {values : Array E} {r : E}
  {inputs : BitVec 64 → Prop} {cl : Claim} {m : MachineData}

theorem Hyp.mem (hx : Hyp rt σ T tbs dtp lines S S' y a b p c e R fullRows identity values r inputs cl m)
    {w : BitVec 64 × Nat}
    (hw : w ∈ [(y.data, y.w0.toNat), (off y.w0 8, y.v.toNat), (y.v, y.dst.toNat), (off y.v 8, y.width),
      (off y.v 16, y.len), (y.w0, a.toNat), (a, b.toNat), (b, p.toNat), (off b 8, c.toNat), (c, R),
      (p, e.toNat)]) : w ∈ y.words := by
  rw [ChunksView.words, hx.chain]
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw ⊢
  tauto

/-- Each task's values fill its chunk. -/
theorem Hyp.valsFit (hx : Hyp rt σ T tbs dtp lines S S' y a b p c e R fullRows identity values r inputs cl m) :
    y.Fits (vals values r identity R fullRows) := fits hx.hw hx.hl hx.sorted values r

end

end

end ProverAsm.Bus.X64.Products.FoldScalarTramp
