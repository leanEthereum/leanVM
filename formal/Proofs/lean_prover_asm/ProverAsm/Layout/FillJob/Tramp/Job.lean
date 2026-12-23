module

public import ProverAsm.Layout.FillJob.Tramp.Loop
import ProverAsm.Heavy

/-!
# The fills' trampolines meet the pool's contract

`tramp_jobSpec`: a trampoline of the cut proof (`ARITH`'s, `SET`'s, `DEREF`'s, `JUMP`'s) placed at `k`, whose walks
pass their checks (`WalksOk`) and whose offsets meet their facts (`OffsOk`, `BufOk`, `CutRegs`), meets the pool's
contract on claims that hand out only `Fresh` (`FillSpecIn`, `JobSpecIn` until the join) on every job of its table's
fill (`fillJob kind`), under its block closure's contract (`FillBlockSpec`, the piece's frame `fs` and buffer `bo` as
the cuts have them, its live slots covering the cuts' frame words) and `memcpy`'s.

The claim (`claim_step`) returns with the memory facts (`MemOk`: the runtime stepped from the entry, `TABLES` in
place, a built one kept, a new one's buffers from the runtime's memory at the entry), the claim's rows in the windows
(`WinOk`) and memory changed only on the claim's stack, in the outer memory (`Ctx.Out`) and where there was no data
memory; `fill_claimPost` turns that into `ClaimPost`, the new buffers `Fresh` by `gPow_fresh_of_claim`.
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind runRows)

public section

/-- The windows' bytes written at the return: the claim's rows. -/
theorem wr_stop (x : Ctx) (i o : Nat) : x.Wr x.cl.stop 0 0 i o ↔ x.cl.start ≤ o / 256 ∧ o / 256 < x.cl.stop := by
  unfold Ctx.Wr
  constructor <;> intro h <;> omega

/-- **The frame's registers at the piece**: the trace rows' count in each of `rRows`. -/
theorem StdFrame.rows {O : Offs} {x : Ctx} {t : Nat} {m : MachineData} (h : StdFrame O x t m) {r r' : Reg64}
    (hr : r ∈ O.rRows) (hr' : r' ∈ O.rRows) :
    reg m r' = reg m r ∧ (reg m r).toNat = fillRows x.kind x.a.trace := by
  obtain ⟨-, hlt, hrows, -⟩ := h
  rw [hrows r hr, hrows r' hr', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact ⟨rfl, rfl⟩

section
variable [Host] {O : Offs} {k : Nat}

/-- **A fill's trampoline meets the pool's contract on claims that hand out only `Fresh`**, under its block
closure's contract (`FillBlockSpec`) and `memcpy`'s, with `Sb` and `Sm` bytes of stack below the frame. -/
theorem tramp_jobSpec {code : List Directive} (hp : Placed code k) (hw : WalksOk O code (jumpTable code))
    (ho : OffsOk O) (hb : BufOk O) (hcr : CutRegs O) {kind : TableKind}
    (hentry : code[0]? = some (.label (fillTrampoline kind))) (hn : O.nCols = kind.nCommittedColumns)
    (hpos : 0 < O.nCols) {rt : Runtime} {S Sb Sm off : Nat} {cell : BitVec 64} (hS : O.fsz + Sb + Sm + 16 ≤ S)
    (hmc : MemcpySpec Sm) {fs bo : Nat} {keep : List (Nat × Nat)} {regs : List Reg64}
    {FA : FillEnv → FillArgs → Nat → MachineData → Prop} (hpo : PieceOk O fs bo)
    (hkeep : ∀ o ∈ frameOffs O, ∃ e ∈ keep, e.1 ≤ o ∧ o + 8 ≤ e.1 + e.2) (hrbx : O.woRbx = true → .rbx ∈ regs)
    (hFA : ∀ x : Ctx, x.kind = kind → ∀ t m, StdFrame O x t m → FA x.y x.a t m)
    (hbs : FillBlockSpec rt Sb kind k O.hd O.tl fs bo keep regs FA) (T : Nat) (tbs : Nat → BitVec 64)
    (y : FillEnv) (vt : BitVec 64) (a : FillArgs) (Fresh : BitVec 64 → Prop) (d0 : DataMem) (Ready : Claim → DataMem → Prop) :
    FillSpecIn rt S T tbs off (fillJob kind y.data vt a.height) cell (FillInv kind y a Fresh d0)
      (FillJ kind y a) Ready (fillEff kind a) (FillSame kind y a Fresh d0) gPowBlocks Fresh := by
  rintro cl hcl σ lines m ⟨⟨hpre, hheap, hrt, hts, hoff⟩, hF⟩
  obtain ⟨hrdi, hrsi, hrdx, hst, hal, hnoJ, -, hinv, -, hdf⟩ := hpre
  let x : Ctx := ⟨m, rt, S, Sb, Sm, T, tbs, off, σ, lines, cl, kind, y, a, Fresh, d0⟩
  have hx : Ok O x :=
    { rdi := hrdi, rsi := hrsi, rdx := hrdx, claim := hcl.1, stopLe := hcl.2.1, stack := hst, align := hal,
      big := hS, fsz56 := ho.fsz48, stackJ := hnoJ, inv := hinv, heap := hheap, rtAt := hrt, tls := hts,
      offRt := hoff, df := hdf, nCols := hn, colsPos := hpos }
  have he : (fillJob kind y.data vt a.height).entry = Host.addrOf (k + 0) := hp.label hentry
  rw [he]
  refine (claim_step hp hw ho hb hcr hx hmc ⟨⟨fs, bo, keep, regs, FA, hpo, hkeep, hrbx, hFA x rfl, hbs⟩⟩).mono
    fun st' h ↦ h.imp (fun h ↦ ?_) id
  obtain ⟨hpc, hsp, hsv, hso, hM, hW⟩ := h
  obtain ⟨σ', hrt', hts', hjh, hown, hlive, hnew, hfresh⟩ := hM.rt
  have hstep : RtStep rt T tbs off σ lines σ' lines m st'.data :=
    ⟨hrt', hts', fun i hi _ hq ↦ .inr (.inr ⟨i, hi, hq⟩), hlive, hown, hfresh⟩
  -- `TABLES`' buffers at the return: the entry's, or new and so of the runtime's memory there
  have hold := gPow_heapOld hrt.2.1 hts hjh hM.built hM.newRt
  -- the blocks the claim keeps: `TABLES`' buffers, from the bytes of those it handed out
  have hleak := ProverAsm.Layout.TableFill.newLiveIn_of_bytes hrt'.2.1 (fun b hb ↦ (hjh b hb).1) hnew
  refine ⟨hpc, hsp, σ', lines, ?_, hstep, hjh, hold, hleak,
    fun b hb ↦ by rw [hM.built (List.ne_nil_of_mem hb)]; exact hb⟩
  -- the windows of the height: the claim's rows the effect's, the others the entry's
  have heff : ∀ p, InRegions (fillColRegions kind a) p → st'.data.dmem.get? p = (fillEff kind a cl m.dmem).get? p :=
    fun p hq ↦ winMem_eff hx.layout hW (wr_stop x) hq
  refine fill_claimPost hinv hx.layout (gPowTablesMem_mono hM.gp fun _ _ ↦ trivial)
    (fun b hb i hi ↦ gPowBlocks_live hM.gp b hb i hi) hM.built hM.keep (gPow_fresh_of_claim hstep hjh hold hF)
    (fun p hq ↦ heff p (fillW_windows hq))
    (fun p hq hn ↦ (heff p hq).trans (fillEff_get?_not hx.layout cl m.dmem hn)) (fun p hK hR ↦ hso p ?_) hsv hM.df
  -- a byte the claim may change is in `RtFrame` or among the end's bytes
  rintro (h | (h | h | h | h) | h)
  · exact hR (.inl h)
  · exact hR (.inl (hx.lowScratch h))
  · exact hR (.inr ⟨h, fun hl ↦ hK (.inr (.inl (hnew p hl)))⟩)
  · exact hK (.inl h)
  · exact hK (.inr (.inr h))
  · exact hR (.inr ⟨.inr (.inl h), fun hl ↦ hK (.inr (.inl (hnew p hl)))⟩)

end

#guard_axioms tramp_jobSpec

end

end ProverAsm.Contract.Layout.FillTramp
