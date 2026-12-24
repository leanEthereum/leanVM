module

public import ProverAsm.Layout.FillJob.Block.Deref.Walks9
public import ProverAsm.Layout.FillJob.Block.Deref.Sites
public import ProverAsm.Layout.FillJob.Block.RowEnd

/-!
# `DEREF`'s block closure: site 9 and the row's stores

With site 9's value known (`gC 9`, `rC 9`, `loC 9`) the walk stores the row's fifteen values in the buffer's row `j`,
then ends the block or goes to the next row's head (`Block.row_end`).

- `flagS_eval`: the mode's flags as the walks compute them (`sete`) are `derefRow`'s `bitK`s;
- `rowS_eval`: the walk's stored values are the row's (`derefRow`), column by column;
- `s9_step`: one walk of that shape; `gC9_step`, `rC9_step`, `loC9_step`: each.
-/

namespace ProverAsm.Layout.FillJob.Block.Deref

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (derefRow bitK)

@[expose] public section

section
variable [Kraken.Labels] {B : Blk}

/-- **The mode's flag `m`** as the walks compute it from the mode's byte (ghost 91): `bitK (mode == m)`. -/
theorem flagS_eval {E : Env} {md : LeanVM.Semantics.DerefMode}
    (h : E.vars 91 = BitVec.ofNat 64 (derefModeByte md).toNat) (m : LeanVM.Semantics.DerefMode) :
    (flagS (derefModeByte m).toNat).eval E = kWord (bitK (md == m)) := by
  simp only [flagS, Sym.eval, SBool.eval, h]
  cases md <;> cases m <;> rfl

/-- **The row's stored values** at site 9, its value `v`: the row's (`derefRow`), column by column. -/
theorem rowS_eval {E : Env} {g : Nat → BitVec 64} {d : MachineData} {j : Nat} (hE : E.vars = g)
    (hT : TF B j 9 g d) {v : Sym} (hv : v.eval E = kWord ((B.a.ctx .deref).gAt (xOf B j 9))) {c : Nat}
    (hc : c < 15) :
    ((rowS v).getD c (.lit 0)).eval E = kWord ((derefRow (B.a.ctx .deref) (row B j)).getD c 0) := by
  subst hE
  obtain ⟨-, -, ⟨hpc, o1, o2, o3, md, hop⟩, -, -, -, -, g91, g70, g73, g74, g75, hvs, -⟩ := hT
  have ho := opOf_eq hpc hop
  simp only [cellW, cellA, cellB, ho] at g70 g73 g74 g75 g91
  have hg : (B.a.ctx .deref).prog.getD (row B j).pc default = .deref o1 o2 o3 md := by
    show B.a.prog.getD (row B j).pc default = _
    unfold Array.getD
    split
    · exact hop
    · exact absurd hpc ‹_›
  have x3 : xOf B j 3 = o1 := by simp only [xOf, ho]
  have x4 : xOf B j 4 = o2 := by simp only [xOf, ho]
  have x5 : xOf B j 5 = o3 := by simp only [xOf, ho]
  unfold derefRow
  rw [hg]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨
    c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hvs 1 (by decide) le_rfl
  · exact hvs 2 (by decide) (by decide)
  · rw [← x3]; exact hvs 3 (by decide) (by decide)
  · rw [← x4]; exact hvs 4 (by decide) (by decide)
  · rw [← x5]; exact hvs 5 (by decide) (by decide)
  · exact flagS_eval g91 .pc
  · exact flagS_eval g91 .fp
  · exact g70
  · exact g73
  · exact g74
  · exact g75
  · exact hvs 6 (by decide) (by decide)
  · exact hvs 7 (by decide) (by decide)
  · exact hvs 8 (by decide) (by decide)
  · exact hv

end

section
variable [Host] {k : Nat} {B : Blk} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
/-- The buffer after row `j`: row `j` written. -/
theorem bufAt_succ (j : Nat) :
    B.bufAt shape (j + 1) = ProverAsm.Model.Witness.Tables.setRow (B.bufAt shape j) j
      (derefRow (B.a.ctx .deref) (row B j)) :=
  colsBlock_succ (fun x => derefRow (B.a.ctx .deref) (B.a.trace.deref.getD x default)) B.start j
    (padBuf .deref)

/-- **From site 9's value** `v` at a cut `A` of phase `ph`: the row's stores, then the block's end or the next row's
head (row `j + 1`). -/
theorem s9_step (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {A : Cut2} (hc : shape.IsCut A = true)
    {ph : Nat} {cs : List Nat} {S0 : SState} {σ : List (Nat × Sym)} {v : Sym}
    (hA : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A
      (AtSite shape sites B 9 ph) g st)
    (hv : ∀ j, TF B j 9 g st.data → PhaseF B (xOf B j 9) true ph g st.data →
      v.eval (A.envAt k g st.data) = kWord ((B.a.ctx .deref).gAt (xOf B j 9)))
    (hw : run code (jumpTable code) cs A.i A.S = some
      [⟨[(endS, true)], S0, .at ProverAsm.Contract.Layout.FillPieces.derefTl⟩, ⟨[(endS, false)], S0, .at loopC.i⟩])
    (he : edgeOk2 σ A loopC 6 S0 dirtyAll = true) (hf : frameOk1 false S0 = true)
    (hst : storesOk S0.mem 0 336 (.var 26) (rowS v) = true) (hrsp : S0.reg .rsp = some (.ptr 0 8))
    (hk : svKeep σ [17, 18, 19, 20, 21, 22, 27, 36] = true)
    (his : svIs σ [(26, .bin .add .W64 (.var 26) (.lit 1)),
      (24, chunkOf (.bin .add .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 27)))] = true) :
    Eventually (step1 Host.exe) (fun st' => Done shape B k ProverAsm.Contract.Layout.FillPieces.derefTl st' ∨ ∃ g',
      At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) loopC (AtLoop shape B) g' st' ∧
        (g' 26).toNat = (g 26).toNat + 1) st := by
  obtain ⟨hgh, hcom, j0, hrow0, hT0, hph0⟩ := hA.p
  exact row_end hp hpre hS8 (rowsAt_reads hpre.2.1) le_rfl hc (Bl := loopC) ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩
    (Q := fun j => TF B j 9 g st.data ∧ PhaseF B (xOf B j 9) true ph g st.data) hA
    ⟨hgh, hcom, j0, hrow0, hT0, hph0⟩ (row := fun j => derefRow (B.a.ctx .deref) (row B j)) bufAt_succ
    (fun j hQ c hc => rowS_eval rfl hQ.1 (hv j hQ.1 hQ.2) hc) hw he hf rfl hst hrsp hk his

/-- **From `gpow[x]`'s load at site 9.** -/
theorem gC9_step (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S)
    (hA : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (gC 9)
      (AtSite shape sites B 9 0) g st) :
    Eventually (step1 Host.exe) (fun st' => Done shape B k ProverAsm.Contract.Layout.FillPieces.derefTl st' ∨ ∃ g',
      At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) loopC (AtLoop shape B) g' st' ∧
        (g' 26).toNat = (g 26).toNat + 1) st :=
  s9_step hp hpre hS8 rfl hA (fun _ hT hph => gC_v hA (by decide) hT hph) wG9 wG9_edges wG9_frame w9_stores.1
    w9_stores.2.2.2.1 (by decide +kernel) (by decide +kernel)

/-- **From after `clmul` at site 9.** -/
theorem rC9_step (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S)
    (hA : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (rC 9)
      (AtSite shape sites B 9 3) g st) :
    Eventually (step1 Host.exe) (fun st' => Done shape B k ProverAsm.Contract.Layout.FillPieces.derefTl st' ∨ ∃ g',
      At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) loopC (AtLoop shape B) g' st' ∧
        (g' 26).toNat = (g 26).toNat + 1) st :=
  s9_step hp hpre hS8 rfl hA (fun _ _ hph => rC_v hph) wR9 wR9_edges wR9_frame w9_stores.2.1
    w9_stores.2.2.2.2.1 (by decide +kernel) (by decide +kernel)

/-- **From `TABLES[0][x]`'s load at site 9.** -/
theorem loC9_step (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S)
    (hA : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) (loC 9)
      (AtSite shape sites B 9 4) g st) :
    Eventually (step1 Host.exe) (fun st' => Done shape B k ProverAsm.Contract.Layout.FillPieces.derefTl st' ∨ ∃ g',
      At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) loopC (AtLoop shape B) g' st' ∧
        (g' 26).toNat = (g 26).toNat + 1) st :=
  s9_step hp hpre hS8 rfl hA (fun _ _ hph => loC_v hpre hS8 hA hph) wLo9 wLo9_edges wLo9_frame w9_stores.2.2.1
    w9_stores.2.2.2.2.2 (by decide +kernel) (by decide +kernel)

end

end

end ProverAsm.Layout.FillJob.Block.Deref
