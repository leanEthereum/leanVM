module

public import ProverAsm.Bus.X64.LayoutTables.Clmul.Entry
public import ProverAsm.Bus.X64.LayoutTables.Clmul.Fuse
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Clmul.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FieldClmul

/-!
# `clmul`: from the reversal to the return

The walk from `rev` (`wRev`) multiplies the reversed operands' classes with `vpmuludq`, folds the
lanes, reverses the result with `bswap` and the swaps of nibbles, pairs and bits, shifts it right by
one into RDX, and returns the low word, `rev`'s RDI masked or R13, in RAX. `high_check`: RDX, its
products fused (`fuse`), is `clmulLow` of the reversed operands reversed and shifted (by
`Lin.check`). `clmul_specR`: `clmul` meets its contract under any step relation that takes the steps within its stack
and its constants; `clmul_spec`: `ClmulSpec`, under the plain steps.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clmul

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement.Commit.X64 ProverAsm.Runtime
open ProverX64V3Clmul.Verifier.FieldClmul

set_option Elab.async false

@[expose] public section

sym_walk wRev := run code (jumpTable code) cuts rev.i rev.S

/-- RDX at the return. -/
def rdxT : Sym := (wRev.S0.reg .rdx).getD (.lit 0)

/-- RAX at the return: the low word's parts. -/
theorem rax_ret : wRev.S0.reg .rax = some (.bin .or .W64 (.bin .and .W64 (.var 31) (.lit m3)) (.var 32)) := by
  decide +kernel

theorem rdx_ret : wRev.S0.reg .rdx = some rdxT := by decide +kernel

/-- **The high word**: RDX is `clmul_low` of the reversed operands, reversed, shifted right by one. -/
theorem high_check :
    Lin.check 64 (fuse rdxT) (.bin .shr .W64 (Lin.revS (Lin.clmulLowS (.var 34) (.var 33))) (.lit 1)) =
      true := by
  decide +kernel

/-- The return: to the return address, the callee-saved registers restored, nothing written. -/
theorem exit_ok : exitOk 48 rev.toCut wRev.S0 (.var 16) [] = true := by decide +kernel

section
variable [Host] {k S : Nat} {m0 : MachineData}

variable {Rd Wr : BitVec 64 → Prop} {tr : MachineState → (MachineState → Prop) → Prop}

/-- **From the reversal to the return**, under `tr`. -/
theorem rev_step (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) (hpre : ClmulPre S m0) (hS : 48 ≤ S)
    (hp : Placed code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 NoOut NoH rev (PRev S m0) g st) (hin : rev.In Rd Wr g) :
    Eventually tr
      (fun st => st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ClmulPost S m0 st.data) st := by
  obtain ⟨hdf, hsame, hlow, h33, h34⟩ := hA.p
  refine At2.walkR hlift hp hA hin (cuts := cuts) (jt := jumpTable code) wRev ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := rev.envAt k g st.data
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc exit_ok
  have h5 : g 5 = m0.regs.get64 .rdi := hA.fixed.regs .rdi
  have h4 : g 4 = m0.regs.get64 .rsi := hA.fixed.regs .rsi
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := by
    rw [← hA.fixed.base]
    exact (BitVec.add_sub_cancel _ _).symm
  have h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    show some (g 17, 56) = _
    rw [h17]
  have hsame' : SameOutside m0.dmem st'.data.dmem (scratch m0 S) :=
    (hsame.trans (hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by decide +kernel))).mono
      fun a h => h.elim id fun h => frame_scratch hpre hS h0 h
  refine .done _ ⟨h1, h2, h3, ?_, ?_, hsame', (hm.df).trans hdf⟩
  · rw [show reg st'.data .rax = st'.data.regs.get64 .rax from rfl, hm.regs .rax _ rax_ret]
    show BinOp.apply .or .W64 (BinOp.apply .and .W64 (g 31) (BitVec.ofNat 64 m3)) (g 32) = _
    rw [Lin.or_apply, Lin.and_apply, show reg m0 .rdi = m0.regs.get64 .rdi from rfl,
      show reg m0 .rsi = m0.regs.get64 .rsi from rfl, ← h5, ← h4]
    exact hlow
  · rw [show reg st'.data .rdx = st'.data.regs.get64 .rdx from rfl, hm.regs .rdx _ rdx_ret, ← eval_fuse env,
        Lin.eval_eq_of_check high_check env]
    show BinOp.apply .shr .W64 ((Lin.revS _).eval env) (BitVec.ofNat 64 1) = _
    rw [Lin.shr_apply _ (show 1 < 64 by decide), Lin.eval_revS, Lin.eval_clmulLowS]
    show (NativeRustcVm.Field.clmulLow (g 34) (g 33)).reverse >>> 1 = _
    rw [h33, h34, show reg m0 .rdi = m0.regs.get64 .rdi from rfl,
      show reg m0 .rsi = m0.regs.get64 .rsi from rfl, ← h5, ← h4]
    rfl

/-- **`clmul`'s contract under a step relation `tr`** (`SpecR`), its stack within `Rd` and `Wr` and its constants
within `Rd`, with `S` bytes of stack. -/
def ClmulSpecR (tr : MachineState → (MachineState → Prop) → Prop) (Rd Wr : BitVec 64 → Prop) (S : Nat) : Prop :=
  SpecR tr (Kraken.label! clmulLabel) (fun m => ClmulPre S m ∧ (∀ q, scratchRet m S q → Rd q ∧ Wr q) ∧
    ∀ t ∈ ProverAsm.Statement.Bus.clmulRodata, ∀ i < t.2.length,
      Rd ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i)) (ClmulPost S)

/-- **`verifier::field::clmul` meets its contract under any step relation** that takes the steps within `Rd` and `Wr`,
with 48 bytes of stack. -/
theorem clmul_specR (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) (hp : Placed code k) (hS : 48 ≤ S) :
    ClmulSpecR tr Rd Wr S := by
  intro m0 ⟨hpre, hstk, hro⟩
  have hl : Kraken.label! clmulLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  exact Eventually.bindR (entry_step hlift hp hpre hS (entry_in hpre hS hstk hro)) fun st ⟨g, hA, hin⟩ =>
    rev_step hlift hpre hS hp hA hin

/-- **`verifier::field::clmul` meets its contract**, with 48 bytes of stack. -/
theorem clmul_spec (hp : Placed code k) (hS : 48 ≤ S) : ClmulSpec S := fun m0 hpre =>
  clmul_specR (Rd := fun _ => True) (Wr := fun _ => True) (tr := step1 Host.exe)
    (fun _ _ h => Kraken.Effects.AllAcc.all h) hp hS m0
    ⟨hpre, fun _ _ => ⟨trivial, trivial⟩, fun _ _ _ _ => trivial⟩

end

end

/-- info: 'ProverAsm.Bus.X64.LayoutTables.Clmul.clmul_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms clmul_spec

end ProverAsm.Bus.X64.LayoutTables.Clmul
