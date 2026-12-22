module

public import ProverAsm.Layout.FillJob.Kit
public import ProverAsm.Runtime.Fragment

/-!
# The fills' block closures as fragments: the conventions

A table's block closure (`FillBlockSpec`) runs inside its trampoline from a state `m0` (`FillBlockPre`). Its cut
proofs treat it as a function entered from `m0` with `fsz = 8`, as `Layout.X64.Frag` does `layout_of`'s fragment:
ghost 17 is RSP − 8 (`Fragment.fragBase`), region 0 is the trampoline's frame from there, `frameSize + 8` bytes, so
that the frame slot `o(%rsp)` is offset `o + 8` of region 0, and the callees' return slot is offset `0`.

- `OutB`: the block's outer memory, what may change outside its cuts' regions: the stack below the frame, the
  runtime's memory at `m0` (`RtMem`) and `TABLES`' buffers at `m0` (`gPowBlocks`), but the frame region. With
  `TABLES`' buffers outer memory at `m0`, the regions of its buffers in the cuts after the `Once` check are born
  regions whether `TABLES` was built before the block or by it (outer memory or the runtime's at `m0`); that the
  block keeps a built `TABLES`' buffers is the runtime invariant's to state.
- `FrameFacts`: what the block needs of the frame and is not yet in `FillBlockPre` (the frame mapped and not
  wrapping, RSP 16-aligned, the read-only data `ts` its code and callees read at their labels, aligned: `clmul`'s,
  and per table its own); the step lemmas take it as a hypothesis.
- `start_at`: the state at the piece's start is at a cut whose ghosts below 18 are the fixed ones.
- `outB_frame`, `outB_reads`: a frame byte and a byte the job reads (`FillJ`) are no outer memory.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks)

@[expose] public section

section
variable [Kraken.Labels]

/-- The frame region's bytes: from the callees' return slot, RSP − 8, to the frame's end. -/
abbrev InFrameB (m0 : MachineData) (frameSize : Nat) (a : BitVec 64) : Prop :=
  InRange (Fragment.fragBase m0) (frameSize + 8) a

/-- **The block's outer memory**: the `S` bytes of stack below RSP, the runtime's memory at `m0` (`RtMem`: its
own, the unmapped, the workers' scratch lines) and `TABLES`' buffers at `m0`, but the frame region. -/
def OutB (S frameSize : Nat) (σ0 : RtState) (T : Nat) (lines0 : Nat → BitVec 64 × Nat) (m0 : MachineData)
    (a : BitVec 64) : Prop :=
  (scratch m0 S a ∨ RtMem σ0 T lines0 m0.dmem a ∨ InRegions (gPowBlocks m0.dmem) a) ∧ ¬ InFrameB m0 frameSize a

/-- **What the block needs of its frame**, not yet in `FillBlockPre`: the `frameSize` bytes from RSP data memory
that does not wrap, RSP 16-aligned (a call from the frame enters its callee with RSP `8` modulo `16`), the read-only
data `ts` at their labels, aligned and apart from the stack (`clmul`'s, `ProverAsm.Statement.Bus.clmulRodata`, and
the table's own). -/
structure FrameFacts (S frameSize : Nat) (ts : List (Label × List UInt8)) (m0 : MachineData) : Prop where
  mapped : Mapped m0.dmem (rspOf m0) frameSize
  noWrap : NoWrap (rspOf m0) frameSize
  align : (rspOf m0).toNat % 16 = 0
  tables : ProverAsm.Statement.TablesAt m0 S ts

/-- A frame byte is no outer memory. -/
theorem outB_frame {S frameSize : Nat} {σ0 : RtState} {T : Nat} {lines0 : Nat → BitVec 64 × Nat}
    {m0 : MachineData} {a : BitVec 64} (h : InFrameB m0 frameSize a) : ¬ OutB S frameSize σ0 T lines0 m0 a :=
  fun hO => hO.2 h

/-- **A byte off the runtime's state, mapped, off the stack and off `TABLES`' buffers is no outer memory**: the bytes
the job reads (`FillJ`, by `FillBlockPre`'s `OffRt`, its apartness from the stack and `FillRel`'s from the buffers). -/
theorem outB_of_off {S frameSize : Nat} {σ0 : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines0 : Nat → BitVec 64 × Nat} {m0 : MachineData} {a : BitVec 64} (hrt : OffRt σ0 T tbs off lines0 a)
    (hm : (m0.dmem.get? a).isSome) (hs : ¬ scratchRet m0 S a) (hb : ¬ InRegions (gPowBlocks m0.dmem) a) :
    ¬ OutB S frameSize σ0 T lines0 m0 a := by
  rintro ⟨hs' | (ho | hn | ⟨i, hi, hl⟩) | hg, -⟩
  · refine hs ?_
    unfold scratch at hs'
    unfold scratchRet
    exact Nat.lt_of_lt_of_le hs' (Nat.le_add_right _ _)
  · exact hrt.1 ho
  · rw [Option.isNone_iff_eq_none.mp hn] at hm
    cases hm
  · exact hrt.2.2 i hi (.inr hl)
  · exact hb hg

end

/-! ## The start -/

section
variable [Host]

/-- **The piece's start is at a cut** `c` whose ghosts `g` below 18 are the fixed ones (`fixedG m0 8`), as a function
entered from `m0` with `fsz = 8`: given its environment well formed, its registers, words, labels, aliases, vector
registers and bounds, no region byte outer memory, no born region, and its facts. -/
theorem start_at {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    (hg : ∀ j < 18, g j = fixedG m0 8 j) (hwf : (c.envAt k g m0).WFRo)
    (hr : ∀ p ∈ c.regs, m0.regs.get64 p.1 = p.2.eval (c.envAt k g m0))
    (hk : ∀ w ∈ c.words, ∀ i < w.n,
      m0.dmem.get? ((c.envAt k g m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (c.envAt k g m0)) i))
    (hl : ∀ p ∈ c.labels, (c.envAt k g m0).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (ha : ∀ p ∈ c.aliases,
      p.1.eval (c.envAt k g m0) = (c.envAt k g m0).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ c.vregs, VecOk (c.envAt k g m0) p.2 (m0.zmms.get512 p.1))
    (hb : ∀ p ∈ c.bounds, (p.1.eval (c.envAt k g m0)).toNat < p.2)
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) → ∀ i < n, ¬ Out (b + BitVec.ofNat 64 i))
    (hborn : c.born = []) (hP : P g m0) :
    At2 k m0 8 Out H c P g ⟨m0, Host.addrOf (k + c.i)⟩ := by
  have hfix : Fixed m0 8 g :=
    ⟨fun r => by rw [hg r.idx (by cases r <;> decide)]; exact fixedG_reg m0 8 r,
      by rw [hg 16 (by decide)]; rfl,
      by rw [hg 17 (by decide)]; exact BitVec.sub_add_cancel _ _⟩
  refine ⟨rfl, hfix, hwf, Cut2.match_of hr hk hl ha hv hb, Kept.refl _, SameOutside.refl _ _,
    fun r b n h _ => hout r b n h, fun r hr => (by rw [hborn] at hr; cases hr), hP⟩

end

end

end ProverAsm.Layout.FillJob.Block
