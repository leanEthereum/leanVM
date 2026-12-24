module

public import ProverAsm.Layout.FillJob.Tramp.Loop
import ProverAsm.Heavy

/-!
# The fills' trampolines meet the pool's contract

`tramp_jobSpec`: a trampoline of the cut proof (`ARITH`'s, `SET`'s, `DEREF`'s, `JUMP`'s) placed at `k`, whose walks
pass their checks (`WalksOk`) and whose offsets meet their facts (`OffsOk`, `BufOk`, `CutRegs`), meets `JobSpec` on
every job of its table's fill (`fillJob kind`), under its block closure's contract (`FillBlockSpec`, the piece's
frame `fs` and buffer `bo` as the cuts have them, its live slots covering the cuts' frame words) and `memcpy`'s.

The claim (`claim_step`) returns with the memory facts (`MemOk`: the runtime stepped from the entry, `TABLES` in
place), the claim's rows in the windows (`WinOk`) and memory changed only on the claim's stack, in the outer memory
(`Ctx.Out`) and where there was no data memory; `fill_claimPost` turns that into `ClaimPost`.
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

/-- **A fill's trampoline meets the pool's contract**, under its block closure's contract (`FillBlockSpec`) and
`memcpy`'s, with `Sb` and `Sm` bytes of stack below the frame. -/
theorem tramp_jobSpec {code : List Directive} (hp : Placed code k) (hw : WalksOk O code (jumpTable code))
    (ho : OffsOk O) (hb : BufOk O) (hcr : CutRegs O) {kind : TableKind}
    (hentry : code[0]? = some (.label (fillTrampoline kind))) (hn : O.nCols = kind.nCommittedColumns)
    (hpos : 0 < O.nCols) {rt : Runtime} {S Sb Sm off : Nat} {cell : BitVec 64} (hS : O.fsz + Sb + Sm + 16 ≤ S)
    (hmc : MemcpySpec Sm) {fs bo : Nat} {keep : List (Nat × Nat)} {regs : List Reg64}
    {FA : FillEnv → FillArgs → Nat → MachineData → Prop} (hpo : PieceOk O fs bo)
    (hkeep : ∀ o ∈ frameOffs O, ∃ e ∈ keep, e.1 ≤ o ∧ o + 8 ≤ e.1 + e.2) (hrbx : O.woRbx = true → .rbx ∈ regs)
    (hFA : ∀ x : Ctx, x.kind = kind → ∀ t m, StdFrame O x t m → FA x.y x.a t m)
    (hbs : FillBlockSpec rt Sb kind k O.hd O.tl fs bo keep regs FA) (T : Nat) (tbs : Nat → BitVec 64)
    (y : FillEnv) (vt : BitVec 64) (a : FillArgs) (Fresh : BitVec 64 → Prop) (d0 : DataMem) (Ready : Claim → DataMem → Prop)
    -- ← FillJobSpec RtFreshAt (union-8 JOIN): `RtFreshAt Fresh σ T lines m.dmem` unfolded, the pre's at the claim
    (hfr : ∀ σ lines (m : MachineData), ∀ q, RtMem σ T lines m.dmem q → Fresh q)
    -- TEMPORARY (decision 11): discharged by FillJobHK. `claim_step` with the hole left alone (`HoleKept`).
    (hHole : WalksOk O code (jumpTable code) → BufOk O → CutRegs O → ∀ x : Ctx, Ok O x → MemcpySpec x.Sm →
      PieceHyp O x k →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf x.m0 ∧ rspOf st.data = rspOf x.m0 + 8#64 ∧
        Saved x.m0 st.data ∧
        SameOutside x.m0.dmem st.data.dmem (fun q ↦ scratch x.m0 x.S q ∨ x.Out O q ∨ Unm x.m0 q) ∧
        MemOk x st.data ∧ WinOk x x.cl.stop 0 0 st.data.dmem ∧ HoleKept x.m0 st.data) ∨ AtStop st)
        ⟨x.m0, Host.addrOf k⟩) :
    JobSpec rt S T tbs off (fillJob kind y.data vt a.height) cell (FillInv kind y a Fresh d0)
      (FillJ kind y a) Ready (fillEff kind a) (FillSame kind y a Fresh d0) gPowBlocks := by
  rintro cl hcl σ lines m ⟨hpre, hheap, hrt, hts, hoff⟩
  obtain ⟨hrdi, hrsi, hrdx, hst, hal, hnoJ, -, hinv, -, hdf⟩ := hpre
  let x : Ctx := ⟨m, rt, S, Sb, Sm, T, tbs, off, σ, lines, cl, kind, y, a, Fresh, d0⟩
  have hx : Ok O x :=
    { rdi := hrdi, rsi := hrsi, rdx := hrdx, claim := hcl.1, stopLe := hcl.2.1, stack := hst, align := hal,
      big := hS, fsz56 := ho.fsz48, stackJ := hnoJ, inv := hinv, heap := hheap, rtAt := hrt, tls := hts,
      offRt := hoff, df := hdf, nCols := hn, colsPos := hpos }
  have he : (fillJob kind y.data vt a.height).entry = Host.addrOf (k + 0) := hp.label hentry
  rw [he]
  refine (hHole hw hb hcr x hx hmc ⟨⟨fs, bo, keep, regs, FA, hpo, hkeep, hrbx, hFA x rfl, hbs⟩⟩).mono
    fun st' h ↦ h.imp (fun h ↦ ?_) id
  obtain ⟨hpc, hsp, hsv, hso, hM, hW, hhk⟩ := h
  obtain ⟨σ', hrt', hts', hjh, hown, hlive, hnew, hfresh⟩ := hM.rt
  refine ⟨hpc, hsp, σ', lines, ?_, ⟨hrt', hts', fun i hi _ hq ↦ .inr (.inr ⟨i, hi, hq⟩), hlive, hown, hfresh⟩, hjh⟩
  -- the windows of the height: the claim's rows the effect's, the others the entry's
  have heff : ∀ p, InRegions (fillColRegions kind a) p → st'.data.dmem.get? p = (fillEff kind a cl m.dmem).get? p :=
    fun p hq ↦ winMem_eff hx.layout hW (wr_stop x) hq
  refine fill_claimPost hinv hx.layout (gPowTablesMem_mono hM.gp fun _ _ ↦ trivial)
    (fun b hb i hi ↦ gPowBlocks_live hM.gp b hb i hi) hM.built hM.kept (fun b hb ↦ ?_) (fun p hq ↦ heff p (fillW_windows hq))
    (fun p hq hn ↦ (heff p hq).trans (fillEff_get?_not hx.layout cl m.dmem hn)) (fun p hK hR ↦ hso p ?_) hsv hM.df
    hhk
  · by_cases h0 : gPowBlocks m.dmem = []
    · exact .inr fun i hi ↦ hfr σ lines m _ (hM.freshB h0 b hb i hi)
    · exact .inl (hM.built h0 ▸ hb)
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
