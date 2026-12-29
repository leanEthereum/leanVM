module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Cols
public import ProverAsm.Bus.X64.LayoutTables.Arith.Pre
public import ProverAsm.Bus.X64.LayoutTables.Arith.W2
public import ProverAsm.Bus.X64.LayoutTables.Recs.New

/-!
# `flushes_arith`: `Flushes::default()` and `col(pc, 1)`

From `c3`: the leaf writes `Flushes::default()` at the frame's 424 (a record, `Held.addFl`), then `col(pc, 1)` its
form at the frame's 144 (`held_new`), at `c4`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape flushes_default)
open ProverX64V3Clmul.Verifier.LayoutFlushesArith

set_option Elab.async false

@[expose] public section

/-- The columns' indices. -/
abbrev cPc : Nat := colsAll.getD 0 0
abbrev cFp : Nat := colsAll.getD 1 0

/-- The records at `c4`: the `Flushes`, empty, and `col(pc, 1)` at the frame's 144. -/
abbrev rC4 : GRecs := { rA with fl := some {}, fs := [(144, col cPc 1)] }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {mul : Bool} {m0 : MachineData}

/-- **`Flushes::default()` and `col(pc, 1)`**, from `c3` to `c4`. -/
theorem c3_step (hp : Placed code k) (hcol : ColSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 c3 (Held rt σ0 m0 688 (GA 15) rA []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 c4 (Held rt σ0 m0 688 (GA 15) rC4 []) g' st') st := by
  have hC := ctx h (by omega)
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wC3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := c3_regs
  have hstd := (std_cut h hC hA (by decide)).regsOk
  have hw := callOk2_within c3_call
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hF := (Held.leaf hC hA hA.p hstd (blkIn_short (by decide) (by decide)) hm hw (by decide)
    (by decide)
    (by decide)).addFl rfl (flushes_default hm hb0 (by decide) c3_fl)
  have hkm := keptMine_leaf hC hA (by decide) hm hw (by decide)
  have hrsi : (reg st1.data .rsi).toNat = cPc := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    show (g 31).toNat = _
    rw [hA.p.2.1 0 (by omega)]
    decide
  have hrdx : (reg st1.data .rdx).toNat = 1 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    rfl
  refine Eventually.mono (held_new (l := colLabel) (B := c4) (σs := []) (res := []) (padF := fun _ => [])
    (r := { rA with fl := some {} }) (r' := rC4)
    (Pc := fun σ => ColPre rt Sr σ) (Qc := fun σ => ColPost rt Sr σ) hcol hC hSr (p := 9) (by decide) rfl hA hstd
    hm hpc hF (fun _ _ => blkIn_short (by decide) (by decide)) (o := 144) (by omega) c3_call (by decide) hr1 hr2
    (by decide)
    (by decide) (fun _ q hq => by cases hq) (fun _ => rfl)
    (fun σ s hrt _ _ _ hrsp hk0 hdf hrdi => colPreA h hC hSr hrsp hk0 hrt hkm hdf (by omega) (by omega) hrdi
      hrdx.le)
    (fun σ s d2 ⟨σ', t, hpost, hform, _, hNB, hno, hdf2, hhk⟩ => ⟨σ', _, hpost, hno, hNB, hdf2, hhk, fun hat => ?_⟩)
    (Q := GA 15) fun _ => hF.2.1) fun _ h => h
  have hrdi : reg st1.data .rdi = frB 688 m0 + BitVec.ofNat 64 144 := (hm.regs .rdi _ hr2).trans (hstd.ptr 144)
  rw [hrsi, hrdx, hrdi] at hform
  obtain ⟨h1, h2⟩ := hat.push (o := 144) (by rw [off]; exact hform)
  exact ⟨_, h1, h2 ▸ List.perm_append_comm⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Arith
