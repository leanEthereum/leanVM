module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Ops
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.OpsVec

/-!
# `tables`' phase G: the operands' vector and `bytecode`

From `gB17`, the leaf builds the second constant in the operands' buffer, copies the four forms from the frame into
it and writes the vector's header at the frame's 1144: the operands a record (`gB17_step`), their forms of height
`0`. Then `Flushes::bytecode(pc, cnt_bc, OP_JUMP, operands)` pushes its row to JUMP's `Flushes` and frees the
operands (`gV_step`): `g_callG`, the call taking the `Flushes`' buffers and the operands' blocks, the rows already
pushed kept.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- `bytecode`'s operands: `col(o_c, 0)`, `col(o_d, 0)`, `col(o_f, 0)`, `constant(E::ZERO)` twice. -/
abbrev opsJ : List FormRs := [col 2 0, col 3 0, col 4 0, constant 0, constant 0]

/-- G's records at `gV`: JUMP's columns and `Flushes`, the operands at the frame's 1144. -/
abbrev rV : GRecs := { rS with vs := [(1144, opsJ)], hz := [1144] }

/-- JUMP's `Flushes` after `bytecode`. -/
abbrev flB : FlushesRs := flS.bytecode 0 11 opJumpRs opsJ

/-- G's records at `gBC`. -/
abbrev rBC : GRecs := { named := true, fl := some flB }

/-- Two bytes ranges of `d` that agree with `d0` at one and the same place of `d0`. -/
theorem Same.of_two {d0 d : DataMem} {a a' : BitVec 64} {n : Nat} (h1 : Same d0 d a a' n) (h2 : Same d0 d a a n) :
    Same d d a a' n := fun i hi => (h1 i hi).trans (h2 i hi).symm

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The operands a record**, from `gB17` to `gV`: the second constant in the buffer at 96, the four forms
copied into it, the header at the frame's 1144 (`GFacts.opsVec`); the edge drops regions 10 and 11. -/
theorem gB17_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gB17 (GFacts rt σ0 m0 14 rO4 [(g 52, 120), (g 49, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 gV (GFacts rt σ0 m0 14 rV []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB17 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gB17 = true := by decide
  have h10 : (gB17.regions g)[10]? = some (g 52, 120) := rfl
  have h11 : (gB17.regions g)[11]? = some (g 49, 544) := rfl
  have hw := List.all_eq_true.mp gB17_words
  -- the second constant, the buffer's fifth form
  have hc5 := inline_const hA hm h10 (o := 96) (by omega) h11
    (List.all_eq_true.mpr fun w hw' => hw w (List.mem_append_left _ hw')) gB17_len
  have h104 := usize_has hA hm (hw ⟨10, 104, 8, .lit 0⟩ (by simp [formWr])) h10 (by show 104 + 8 ≤ 120; omega)
  have hF2 : GFacts rt σ0 m0 14 rV [] g st1.data := GFacts.opsVec (r0 := rS) (fs0 := []) (ops := rO4.fs)
    (fl := constant 0) hpre hS hA0 hA hm gB17_within (fun h => cutG_lim hA (by decide) h)
    (List.all_eq_true.mpr fun q hq => List.all_eq_true.mp gB17_writes q (List.mem_append_left _ hq)) (by decide)
    (rb := 10) h10 (padK := []) (by rw [constNode_blocks]; exact List.Perm.refl _) (fun _ h => nomatch h) hc5 h104
    gB17_copies gB17_known (by decide) (oV := 1144) (by omega)
    (List.all_eq_true.mpr fun w hw' => hw w (List.mem_append_right _ hw')) (by decide) (by decide)
  exact g_drop (B := gV) (p := 10) hpre hS hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl hA hA.p
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gB17_edge gB17_cov hF2

/-- **`bytecode(pc, cnt_bc, OP_JUMP, operands)`**, from `gV` to `gBC`: JUMP's `Flushes` its second row, the operands
freed (`g_bytecode`). -/
theorem gV_step (hp : Placed code k) (hbc : BytecodeSpec rt Sr) (hSr : bytecodeStack Sr 0 + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gV (GFacts rt σ0 m0 14 rV []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gBC
      (GFacts rt σ0 m0 14 rBC []) g' st') st := by
  have hS : 2064 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGV ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := gV_regs
  have hA0 : Std0 gV = true := by decide
  have hw := callOk2_within gV_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hun : (rV.recs.all fun q => untouched wGV.S0 0 q.1 q.2) = true := gV_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => .inl h) hun (by decide)
  have hrsi : (reg st1.data .rsi).toNat = 0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    show (g 31).toNat = 0
    rw [show g 31 = 0 from hA.p.1.2.1.2 0 (by omega)]
    rfl
  have hrdx : (reg st1.data .rdx).toNat = 11 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    show (g 43).toNat = 11
    rw [show g 43 = 11 from hA.p.1.2.1.2 12 (by omega)]
    rfl
  have hrcx : (reg st1.data .rcx).toNat = 4 := by
    rw [show reg st1.data .rcx = _ from hm.regs .rcx _ hr5]
    rfl
  exact g_bytecode (r0 := rS) (oV := 1144) hbc hSr hpre hA0 (by decide) rfl rfl rfl rfl rfl (by decide) rfl rfl hA hm
    hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) hrod (by decide) (by decide) gV_call (by decide) hr1
    hr2 hr6 hrsi hrdx hrcx (by simp [col, constant, FormRs.term]) (by simp) (by decide) (by decide)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
