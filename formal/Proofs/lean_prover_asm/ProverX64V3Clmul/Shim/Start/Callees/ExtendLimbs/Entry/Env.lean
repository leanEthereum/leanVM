module

public import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Entry.Arith
public meta import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Cuts

/-!
# `Vec<F192>::extend_trusted`: the entry's environment

The entry's environment (`envE`): its regions, loads and registers, the count `n`, `Com` before
any copy, the entry's leaves' writes.
-/

namespace ProverX64V3Clmul.Shim.Start.ExtendLimbs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Runtime.LibcWitness (wordOf_lt)
open ProverAsm.Bus.X64.LayoutTables.Extend (nS nS_eval gt_test eqv_test slotS slotS_eval)
open ProverX64V3Clmul.Prove.DecodeClosure7Map

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {vs : List UInt8}
  {m0 : MachineData}

/-- The entry's environment. -/
abbrev envE (k : Nat) (m0 : MachineData) : Env := entry.envAt k (g0 48 m0) m0

theorem envE_regions : (envE k m0).regions = [(frm m0, 56), (vecA m0, 24)] :=
  entry_regions 48 [(.rdi, 24)] 108 [] m0

/-- A word of the `Vec` at the entry. -/
theorem envE_load (j : Nat) :
    (envE k m0).load 1 (8 * j) 8 = BitVec.ofNat 64 (fieldOf m0.dmem (vecA m0) j) := by
  rw [load8, Env.base_eq (b := vecA m0) (n := 24) (by rw [envE_regions]; rfl)]
  rfl

theorem envE_rdx : (envE k m0).vars 3 = reg m0 .rdx := by
  show g0 48 m0 Reg64.rdx.idx = _
  rw [g0, entryG_low (by decide), fixedG_reg]

theorem envE_rsi : (envE k m0).vars 4 = srcB m0 := by
  show g0 48 m0 Reg64.rsi.idx = _
  rw [g0, entryG_low (by decide), fixedG_reg]

/-- The source's end, `src + N`. -/
theorem rdx_eq (F : Facts rt S σ vs m0) : reg m0 .rdx = srcB m0 + BitVec.ofNat 64 vs.length := F.rdx

/-- The source's length as the entry computes it, `RDX - RSI`. -/
theorem sub_eval (F : Facts rt S σ vs m0) :
    (Sym.bin .sub .W64 (.var 3) (.var 4)).eval (envE k m0) = BitVec.ofNat 64 vs.length := by
  show BinOp.apply .sub .W64 ((envE k m0).vars 3) ((envE k m0).vars 4) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [envE_rdx, envE_rsi, rdx_eq F, BitVec.add_comm, BitVec.add_sub_cancel]

/-- **The count** at the entry: `n`. -/
theorem nS_val (F : Facts rt S σ vs m0) : nS.eval (envE k m0) = BitVec.ofNat 64 (nOf vs) := by
  have hN := F.N_eq
  have hlt := F.n_lt
  have hn : nOf vs = vs.length / 24 := rfl
  refine nS_eval (p := srcB m0) ?_ envE_rsi (by omega)
  rw [envE_rdx, rdx_eq F]
  show _ + BitVec.ofNat 64 vs.length = _ + BitVec.ofNat 64 (24 * (vs.length / 24))
  rw [← hN]

/-- An empty source: its two ends equal. -/
theorem nil_of_eq (F : Facts rt S σ vs m0) (h : (envE k m0).vars 4 = (envE k m0).vars 3) :
    vs.length = 0 := by
  have hlt : vs.length < 2 ^ 64 := by have := F.N_eq; have := F.room; have := F.cap; omega
  rw [envE_rdx, envE_rsi, rdx_eq F] at h
  have h0 : BitVec.ofNat 64 vs.length = 0#64 := by
    have e := congrArg (fun x ↦ x - srcB m0) h
    rw [BitVec.sub_self, BitVec.add_comm, BitVec.add_sub_cancel] at e
    exact e.symm
  have := congrArg BitVec.toNat h0
  rw [toNat_ofNat_lt hlt] at this
  exact this

/-- **`Com` at the entry**: nothing copied. -/
theorem com0 (F : Facts rt S σ vs m0) : Com rt σ vs m0 0 m0 :=
  ⟨F.fpre.1, ⟨F.fpre.2.1.2.1, F.fpre.2.1.2.2.1, .refl F.fpre.2.1.2.2.2.2.1, fun _ h ↦ .inl h⟩,
    HoleKept.refl _, fun i hi ↦ absurd hi (by simp)⟩

/-- The entry's leaves write the frame. -/
theorem entry_cov (F : Facts rt S σ vs m0) {a : BitVec 64} (h : InLim (envE k m0) [(0, 0, 48)] a) :
    InRange (frm m0) 48 a ∨ InRange (dstB m0) vs.length a :=
  cov_of (w := 0) F (by rw [envE_regions]; rfl) (fun b n hb ↦ by rw [envE_regions] at hb; cases hb)
    (by decide) h

end

end

end ProverX64V3Clmul.Shim.Start.ExtendLimbs
