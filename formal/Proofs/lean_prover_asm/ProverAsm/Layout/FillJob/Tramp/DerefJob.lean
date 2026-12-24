module

public import ProverAsm.Layout.FillJob.Tramp.Job
public import ProverAsm.Layout.FillJob.Tramp.DerefWalks
public import ProverAsm.Layout.FillJob.Deref
import ProverAsm.Heavy

/-!
# `DEREF`'s fill trampoline meets the pool's contract

`deref_jobSpec`: the trampoline (`ProverX64V3Clmul.Witness.Closure0Closure23.code`) meets `JobSpec` on every job of
its fill, under its block closure's contract (`DerefBlockSpec`) and `memcpy`'s. The offsets' facts are
checked here; the walks are `DerefWalks`'; the piece's frame is `FillJobDeref`'s.
-/

namespace ProverAsm.Contract.Layout.FillTramp.Deref

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverAsm.Contract.Layout.FillTramp
open ProverAsm.Model.Witness.Tables (TableKind)

public section

theorem offsOk : OffsOk O := ⟨by decide, by decide, by decide⟩

theorem bufOk : BufOk O := ⟨by decide, by decide, by decide⟩

theorem cutRegs [Kraken.Labels] : CutRegs O :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩

theorem pieceOk : PieceOk O FillJobDeref.frameSize FillJobDeref.bufOff := ⟨rfl, by decide, by decide, by decide⟩

theorem keepOk : ∀ o ∈ frameOffs O, ∃ e ∈ FillJobDeref.keep, e.1 ≤ o ∧ o + 8 ≤ e.1 + e.2 := by decide

/-- The cuts' frame at the piece is the block closure's (`FillJobDeref.FrameAt`). -/
theorem frameAt : ∀ x : Ctx, x.kind = .deref → ∀ t m, StdFrame O x t m → FillJobDeref.FrameAt x.y x.a t m := by
  intro x hk t m h
  obtain ⟨e, hr⟩ := h.rows (r := .rax) (r' := .rdx)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rw [hk] at hr
  obtain ⟨h32, -, -, hh, hn, hL, hs, hb, hc, -⟩ := h
  exact ⟨h32, e, hr, hh, hn, hL, hs, hb, hc⟩

section
variable [Host] {k : Nat}

/-- **`DEREF`'s fill trampoline meets the pool's contract**, under its block closure's contract and
`memcpy`'s, with `Sb` and `Sm` bytes of stack below its frame. -/
theorem deref_jobSpec (hp : Placed ProverX64V3Clmul.Witness.Closure0Closure23.code k)
    {rt : Runtime} {S Sb Sm off : Nat} {cell : BitVec 64}
    (hspec : FillJobDeref.DerefBlockSpec rt Sb) (hmc : MemcpySpec Sm) (hS : O.fsz + Sb + Sm + 16 ≤ S) (T : Nat)
    (tbs : Nat → BitVec 64) (y : FillEnv) (vt : BitVec 64) (a : FillArgs) (Fresh : BitVec 64 → Prop) (d0 : DataMem)
    (Ready : Claim → DataMem → Prop)
    -- ← FillJobSpec RtFreshAt (union-8 JOIN): `RtFreshAt Fresh σ T lines m.dmem` unfolded, the pre's at the claim
    (hfr : ∀ σ lines (m : MachineData), ∀ q, RtMem σ T lines m.dmem q → Fresh q) :
    JobSpec rt S T tbs off (fillJob .deref y.data vt a.height) cell (FillInv .deref y a Fresh d0) (FillJ .deref y a)
      Ready (fillEff .deref a) (FillSame .deref y a Fresh d0) gPowBlocks :=
  tramp_jobSpec hp walks offsOk bufOk cutRegs rfl rfl (by decide) hS hmc pieceOk keepOk
    (fun h ↦ absurd h (by decide)) (frameAt) (hspec k hp) T tbs y vt a Fresh d0 Ready hfr

end

#guard_axioms deref_jobSpec

end

end ProverAsm.Contract.Layout.FillTramp.Deref
