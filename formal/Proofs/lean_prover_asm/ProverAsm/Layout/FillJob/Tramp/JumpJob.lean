module

public import ProverAsm.Layout.FillJob.Tramp.Job
public import ProverAsm.Layout.FillJob.Tramp.JumpWalks
public import ProverAsm.Layout.FillJob.Jump
import ProverAsm.Heavy

/-!
# `JUMP`'s fill trampoline meets the pool's contract

`jump_jobSpec`: the trampoline (`ProverX64V3Clmul.Witness.Closure2Closure2.code`) meets `JobSpec` on every job of
its fill, under its block closure's contract (`JumpBlockSpec`) and `memcpy`'s. The offsets' facts are
checked here; the walks are `JumpWalks`'; the piece's frame is `FillJobJump`'s.
-/

namespace ProverAsm.Contract.Layout.FillTramp.Jump

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Contract.Layout.FillTramp
open ProverAsm.Model.Witness.Tables (TableKind)

public section

theorem offsOk : OffsOk O := ⟨by decide, by decide, by decide⟩

theorem bufOk : BufOk O := ⟨by decide, by decide, by decide⟩

theorem cutRegs [Kraken.Labels] : CutRegs O :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩

theorem pieceOk : PieceOk O FillJobJump.frameSize FillJobJump.bufOff := ⟨rfl, by decide, by decide, by decide⟩

theorem keepOk : ∀ o ∈ frameOffs O, ∃ e ∈ FillJobJump.keep, e.1 ≤ o ∧ o + 8 ≤ e.1 + e.2 := by decide

/-- The cuts' frame at the piece is the block closure's (`FillJobJump.FrameAt`). -/
theorem frameAt : ∀ x : Ctx, x.kind = .jump → ∀ t m, StdFrame O x t m → FillJobJump.FrameAt x.y x.a t m := by
  intro x hk t m h
  obtain ⟨e, hr⟩ := h.rows (r := .rcx) (r' := .rdx)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rw [hk] at hr
  obtain ⟨h32, -, -, hh, hn, hL, hs, hb, hc, hwo, hrbx, hex⟩ := h
  have hrb : reg m .rbx = x.y.wo := hrbx rfl
  have h240 : slotAt m 240 27 := hex (240, 27) (List.mem_cons_self ..)
  have h248 : slotAt m 248 0 := hex (248, 0) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact ⟨hrb, h32, e, hr, hh, hn, hL, hs, hb, hwo, hc, h240, h248⟩

section
variable [Host] {k : Nat}

/-- **`JUMP`'s fill trampoline meets the pool's contract**, under its block closure's contract and
`memcpy`'s, with `Sb` and `Sm` bytes of stack below its frame. -/
theorem jump_jobSpec (hp : Placed ProverX64V3Clmul.Witness.Closure2Closure2.code k)
    {rt : Runtime} {S Sb Sm off : Nat} {cell : BitVec 64}
    (hspec : FillJobJump.JumpBlockSpec rt Sb) (hmc : MemcpySpec Sm) (hS : O.fsz + Sb + Sm + 16 ≤ S) (T : Nat)
    (tbs : Nat → BitVec 64) (y : FillEnv) (vt : BitVec 64) (a : FillArgs) (Fresh : BitVec 64 → Prop) (d0 : DataMem)
    (Ready : Claim → DataMem → Prop)
    -- ← FillJobSpec RtFreshAt (union-8 JOIN): `RtFreshAt Fresh σ T lines m.dmem` unfolded, the pre's at the claim
    (hfr : ∀ σ lines (m : MachineData), ∀ q, RtMem σ T lines m.dmem q → Fresh q) :
    JobSpec rt S T tbs off (fillJob .jump y.data vt a.height) cell (FillInv .jump y a Fresh d0) (FillJ .jump y a)
      Ready (fillEff .jump a) (FillSame .jump y a Fresh d0) gPowBlocks :=
  tramp_jobSpec hp walks offsOk bufOk cutRegs rfl rfl (by decide) hS hmc pieceOk keepOk
    (fun _ ↦ List.mem_cons_self ..) frameAt (hspec k hp) T tbs y vt a Fresh d0 Ready hfr

end

#guard_axioms jump_jobSpec

end

end ProverAsm.Contract.Layout.FillTramp.Jump
