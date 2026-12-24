module

public import ProverAsm.Commit.X64.RunLayers.Oct.Setup
public meta import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the block's invariant, the loop's head and the return

The block is `OctArgs.shape`: eight slabs of `eighth` rows of `n` words. At the loop's cuts it holds
`a.shape.Rows d0 d j c` (`RunLayers/Rows`); `a.shape.Rows d0 d e 0` is `OctPost`'s block. From the
loop on the block is outer memory and the heap (`OutB`, `HB`); the closure's ends are `Fin`.

- `to_loop`: the setup's leaves, `c302` and `c2940`, as cuts of the loop (`At2.toB`).
- `c2940_step`: the return's walk, which writes nothing, returns with `OctPost`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

sym_walk w2940 := run code (jumpTable code) cuts c2940.i c2940.S

@[expose] public section

theorem x2940 : exitOk 48 c2940.toCut w2940.S0 (.var 16) [] = true := by decide +kernel

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

omit [Host] in
instance : Blocks OctPre OctArgs.blk OctArgs.be OctArgs.shape OctArgs.src where
  blk_eq _ := rfl
  be_eq _ := rfl
  in_none a hs := by simp [OctArgs.shape, OctArgs.inPtr, OctArgs.blk, hs]
  in_some a _ _ hs := by simp [OctArgs.shape, OctArgs.inPtr, hs]
  src_ok {S a m p len} h hs := by
    obtain ⟨hp0, hnw, hlen, hm, ho, hap⟩ := src_some h hs
    obtain ⟨-, hb, -, -⟩ := nums h
    exact ⟨hp0, hnw, by rw [hlen]; exact hb, hm, ho, hap⟩

/-- The outer memory from the loop on: the stack below the frame and the block. -/
abbrev OutB (S : Nat) (a : OctArgs) (m0 : MachineData) : BitVec 64 → Prop :=
  OutBlk 1384 S a.blk (8 * a.be) m0

/-- The heap from the loop on: the block. -/
abbrev HB (a : OctArgs) : (Nat → BitVec 64) → BitVec 64 → Prop := HBlk a.blk (8 * a.be)

/-- The closure's ends: the return with `OctPost`, or a stop entry. -/
def Fin (S : Nat) (a : OctArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ OctPost S a m0 st.data) ∨ AtStop st

/-- **The loop's head** (`c302`): group `i < eighth` next, the groups before it done. -/
def P302 (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  PS S a m0 g d ∧ ∃ i < a.e, GrpG a m0 g d i ∧ a.shape.Rows m0.dmem d.dmem i 0

/-- **The return's block** (`c2940`): every group done. -/
def P2940 (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P11 S a m0 g d ∧ a.shape.Rows m0.dmem d.dmem a.e 0

/-- From the setup on: the closure's ends, the loop's head or the return's block, the block outer
memory and the heap. -/
def AfterSu (k S : Nat) (a : OctArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  Fin S a m0 st ∨ (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c302 (P302 S a m0) g st) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c2940 (P2940 S a m0) g st)

/-- **Into the loop**: `c302` or `c2940` with the block as at the entry. -/
theorem to_loop (h : OctPre S a m0) (hS : 1600 ≤ S) {st : MachineState} :
    After182 k S a m0 st → AfterSu k S a m0 st := by
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  rintro (⟨g, hA⟩ | ⟨g, hA⟩)
  · exact .inr (.inl ⟨g, At2.toB h hS R14_ok (by simp [R14, R10]) hA
      (rs14_R (B := c302.toCut) rfl hA.fixed.base_eq ((hA.fixed.regs .rdi).trans hrdi)
        hA.p.1.1.1.1.1.1.2) rfl
      fun ⟨hq, he0, hgrp⟩ hrows => ⟨hq, 0, he0, hgrp, hrows⟩⟩)
  · exact .inr (.inr ⟨g, At2.toB h hS R14_ok (by simp [R14, R10]) hA
      (rs14_R (B := c2940.toCut) rfl hA.fixed.base_eq ((hA.fixed.regs .rdi).trans hrdi) hA.p.1.2) rfl
      fun ⟨hP, he0⟩ _ => ⟨hP, Shape.Rows.of_empty (.inl he0)⟩⟩)

/-- **The return**, every group done: `OctPost`. -/
theorem c2940_step (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) c2940 (P2940 S a m0) g st) :
    Eventually (step1 Host.exe) (Fin S a m0) st := by
  obtain ⟨⟨hb0, -⟩, hrows⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w2940 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inl ?_), trivial⟩
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc x2940
  have hw : writesWithin w2940.S0 [] = true := by
    have := x2940
    simp only [exitOk, Bool.and_eq_true] at this
    exact this.2
  have hsame : ∀ x, st'.data.dmem.get? x = st.data.dmem.get? x := fun x =>
    hm.sameOutside_within hA.wf hw x fun h => (not_inLim_nil h).elim
  refine ⟨h1, h2, ?_, fun x hx => (hsame x).trans (hb0.2 x hx), h3, (hm.df.trans rfl).trans hb0.1⟩
  exact Shape.Rows.post (hrows.frame fun i _ => hsame _)

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
