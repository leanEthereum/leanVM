module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Edge
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.DyingNext.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEDyingNext

/-!
# `dying_next`: no result

`zf_step`: after the front's path is freed, or with the front taken, the result's node is null and
the function returns.
-/

namespace ProverAsm.Bus.X64.LayoutOf.DyingNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Verifier.FieldEDyingNext

set_option Elab.async false

@[expose] public section

sym_walk wZf := run code (jumpTable code) cuts zf.i zf.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fr : Front} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **No result, and the return.** -/
theorem zf_step (hp : Placed code k) (hpre : DyingNextPre rt S σ0 fr m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0 fr.blocks) Hn zf (PZf rt σ0 m0 fr) g st (Rl σ0 fr)) :
    Eventually (step1 Host.exe) (Done rt S σ0 fr m0) st := by
  obtain ⟨⟨hM, h0, h64⟩, hF, ht, hn⟩ := hA.p
  have hc : Std zf = true := by decide
  obtain ⟨-, r1, r2, -⟩ := std_regions hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wZf ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have w0 := usize_wrote (o := 0) (v := .lit 0) hm r1 (by decide) (by heavy_decide)
  have k0 := usize_kept (o := 0) hm r2 (by decide) (by heavy_decide)
    (by rw [off, BitVec.add_zero]; exact h0)
  have k64 := usize_kept (o := 64) hm r2 (by decide) (by heavy_decide) h64
  rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0 k0
  refine .done _ (ret_done hpre hS hA hc hm hpc (lim := [(1, 0, 8)]) (by heavy_decide)
    (by decide) hM hF ?_ ?_)
  · rw [ht]; exact ⟨k0, k64⟩
  · rw [hn]; exact w0

end

end

end ProverAsm.Bus.X64.LayoutOf.DyingNext
