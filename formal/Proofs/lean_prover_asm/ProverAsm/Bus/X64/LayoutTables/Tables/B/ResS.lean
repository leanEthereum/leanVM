module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.ResW

/-!
# `tables`' phase B: `three`, from `malloc(32)` to the output loop's head

`vM_step`: `malloc(32)`'s null test (`f_blkL`); a null block ends at `handle_error`, an allocation failure.
`vB_step`: `three` filled and the output loop entered (`f_edgeL`); the walk's one leaf is `kH 0`, so neither the
bounds check's `panic_bounds_check` nor `do_reserve_and_handle` is reached.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **A leaf that keeps the records and the blocks being filled**, from a cut `A` of B to G (`cutG`, any `buf` and
label regions) to `B`, which keeps `A`'s first `p` regions: F's facts carried. -/
theorem f_edgeL (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S)
    {c iA retA : Nat} {buf : Bool} {labs : List (Label × Nat × Nat)} {regsA : List (Reg64 × Sym)} {wA : List Write}
    {bl : List (Nat × Nat)} {B : Cut2} {cs : List Nat} {cnd : List (SBool × Bool)} {Sy : SState}
    (hw : run code jt cs iA (cutG iA regsA wA bl retA buf labs).S = some [⟨cnd, Sy, .at B.i⟩])
    (hA0 : Std0 (cutG iA regsA wA bl retA buf labs) = true) (hB0 : Std0 B = true) {p : Nat} (hp10 : 10 ≤ p)
    (hBr : B.rs = (cutG iA regsA wA bl retA buf labs).rs.take p) (hBal : B.aliases = [])
    (hBb : B.bounds = alignedG) {lim : List (Nat × Nat × Nat)} (hl : limG bl lim labs.length = true)
    (hok : edgeOk2 [] (cutG iA regsA wA bl retA buf labs) B p Sy lim = true) (hwi : writesWithin Sy lim = true)
    (hcv : ((cutG iA regsA wA bl retA buf labs).dirty ++ lim).all
      (coveredP [] [] (cutG iA regsA wA bl retA buf labs) B p) = true)
    {r0 : GRecs} {fs : List (Nat × FormRs)}
    (hun : (({ r0 with fs := fs } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec2 : ∀ q ∈ ({ r0 with fs := fs } : GRecs).recs, q.1 + q.2 ≤ 2072)
    {Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA bl retA buf labs) (FS rt σ0 m0 r0 fs bl Q c) g st)
    (hbuf : r0.buf = buf := by rfl) (hAl : LabsOk (cutG iA regsA wA bl retA buf labs) = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 B (FS rt σ0 m0 r0 fs bl Q c) g' st') st := by
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA1 := hA.reP (P' := GFacts rt σ0 m0 c { r0 with fs := fs } (blksAt bl g)) hA.p.1
  have hF := GFacts.leaf hpre hS hA1 hA0 hm hwi (fun h => cutG_lim hA1 hl h) hun hrec2
  exact g_drop (B := B) (p := p) hpre hS hA0 hB0 cutG_take10 hp10 hBr hAl hBal hBb hA hA.p.1
    (cutG_born (fun h => by simp [GRecs.rb, hbuf, h]) fun x hx => List.mem_append_left _ hx) hm hpc hok hcv
    ⟨hF, hA.p.2⟩

/-- **`malloc(32)`'s null test**, from `vM` to `vB`: a null block stops at `handle_error`. -/
theorem vM_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 vM (FM rt σ0 m0 (rBK 0) [] [] 120 32 (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 vB
      (FS rt σ0 m0 (rBK 0) [] [(120, 32)] (fun _ => True) 12) g' st') st :=
  f_blkL hp hpre hS wVM (by simp [stopEntries]) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (by decide +kernel) vM_edge vM_within hA rfl
    (by decide +kernel)

/-- **`three` and the output loop's head**, from `vB` to `kH 0`: `state` and `place[7]` pushed; the loop's bounds
check and its `reserve` are not reached. -/
theorem vB_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 vB (FS rt σ0 m0 (rBK 0) [] [(120, 32)] (fun _ => True) 12) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (kH 0)
      (FS rt σ0 m0 (rBK 0) [] [(120, 32)] (fun _ => True) 12) g' st') st :=
  f_edgeL hp hpre hS wVB (by decide +kernel) (by decide +kernel) (by decide) rfl rfl rfl vB_lim vB_edge vB_within
    vB_cov (all_of_eq vB_writes rfl) (by decide) hA (hAl := by decide +kernel)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
