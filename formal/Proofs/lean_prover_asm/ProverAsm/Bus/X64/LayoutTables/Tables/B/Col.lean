module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Start
public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Lab
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Prod1
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Kit

/-!
# `tables`' phase B: the columns split, `Flushes::default()` and `col(pc, 1)`

`bC3`'s leaf runs the inlined `cols(KECCAK_HEAD, ["o_x0", "o_x1"])`, whose two loops read `KECCAK_HEAD`'s names in
the label regions (the walk unrolls them), and the `place` columns (`.LCPI1172_3`, `.LCPI1172_4`): its walk starts
with the words of the label regions up to 30 (`walkB`). It overwrites the columns' header at the frame's 1176 with
`Flushes::default()`: the columns are then split, their capacity and pointer the copies at 384 and 376 (`known_same`,
`ColumnsAt.split`), their length in RBX. Then `col(pc, 1)` (`bC3_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- B's records with the columns split: capacity at 384, pointer at 376. -/
abbrev rBS : GRecs := { rB0 with co := 384, cpo := some 376 }

/-- And with `Flushes::default()` at 1176. -/
abbrev rBL : GRecs := { rBS with fl := some {} }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **A word the cut knows twice**, at the frame's `os` and `od`, the leaf leaving `od` alone: the 8 bytes at `od`
after the leaf are those at `os` at the cut. -/
theorem known_same {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 c P g st) {Sy : SState} {d1 : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d1) {fr : BitVec 64}
    (hb0 : (c.envAt k g st.data).regions[0]? = some (fr, 2072)) {os od : Nat} {v : Sym}
    (hs : (⟨0, os, 8, v⟩ : Write) ∈ c.words) (hd : (⟨0, od, 8, v⟩ : Write) ∈ c.words)
    (hod : od + 8 ≤ 2072) (hu : untouched Sy 0 od 8 = true) :
    Same st.data.dmem d1.dmem (fr + BitVec.ofNat 64 os) (fr + BitVec.ofNat 64 od) 8 := by
  intro i hi
  have h1 := known_byte hA hm hd hb0 hod (fun t ht => untouched_spec hu t ht) i hi
  have h2 := hA.m.known _ hs i hi
  rw [Env.base_eq hb0] at h2
  rw [addr_add, addr_add]
  exact h1.trans h2.symm

omit [Host] in
/-- The `i`th column of B's `cols`, its ghost, as a number. -/
theorem gB_col {g : Nat → BitVec 64} {n : Nat} (hP : GP false clB n g) {i : Nat} (hi : i < n) (hi12 : i < 14) :
    (g (31 + i)).toNat = [0, 1, 2, 15, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14].getD i 0 := by
  rw [hP.2 i hi, clB_eq, BitVec.toNat_ofNat]
  interval_cases i <;> rfl

/-- **`Flushes::default()` and `col(pc, 1)`**, from `bC3` to `bC`: the columns split, the `Flushes` at the frame's
1176, `col(pc, 1)`'s form at 1416. -/
theorem bC3_step (hp : Placed code k) (hcol : ColSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 bC3 (GFacts rt σ0 m0 12 rB0 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 bC
      (GFacts rt σ0 m0 12 { rBL with fs := [(1416, col 0 1)] } []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine walkB (cs := cutsB) hp hpre hS hA (by decide) (by decide) cutB_labs (fun w hw => (List.mem_filter.mp hw).1)
    wBC3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := bC3_regs
  have hA0 : Std0 bC3 = true := by decide
  have hw := callOk2_within bC3_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have hu := List.all_eq_true.mp bC3_writes
  -- the columns split: their capacity and pointer the copies at the frame's 384 and 376
  have hF0 : GFacts rt σ0 m0 12 rBS [] g st1.data :=
    GFacts.leafWith hpre hS hA hA0 hm hw (fun h => .inl h) (fun x hx => nomatch hx) rfl rfl fun s hat hag => by
      obtain ⟨⟨ht, hv⟩, hc, -, hl, -⟩ := hat
      refine ⟨s, ⟨⟨⟨ht.1, fun i hi => absurd hi (by simp)⟩, ⟨hv.1, fun i hi => absurd hi (by simp)⟩⟩, fun _ => ?_,
        fun f hf => by simp at hf, hl, fun i hi => absurd hi (by simp)⟩, .refl _⟩
      have hcap := known_same (os := 1176) (od := 384) (v := .var 54) hA hm hb0 (by decide) (by decide) (by decide)
        (hu (384, 8) (by simp))
      have hptr := known_same (os := 1184) (od := 376) (v := .var 55) hA hm hb0 (by decide) (by decide) (by decide)
        (hu (376, 8) (by simp))
      exact ColumnsAt.split (hc rfl) (by rw [off, off]; exact hcap) (by rw [off, off, off, addr_add]; exact hptr)
        (hag.mono fun x hx =>
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simpa using hx))))
  have hF : GFacts rt σ0 m0 12 rBL [] g st1.data := hF0.addFl rfl (flushes_default hm hb0 (by decide) bC3_fl)
  have hrdi : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 1416 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hr2]
    show (bC3.envAt k g st.data).base 0 + BitVec.ofInt 64 ((1416 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrsi : (reg st1.data .rsi).toNat = 0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    exact gB_col (i := 0) hA.p.1.2.1 (by decide) (by decide)
  have hrdx : (reg st1.data .rdx).toNat = 1 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    rfl
  refine Eventually.mono (g_call (Sr := Sr) (l := colLabel) (B := bC) (σs := []) (res := [])
    (padF := fun _ => []) (r := rBL) (r' := { rBL with fs := [(1416, col 0 1)] })
    (Pc := fun σ => ColPre rt Sr σ) (Qc := fun σ => ColPost rt Sr σ) hcol hSr hpre
    hA0 (by decide) cutG_take10 (p := 50) (by decide) (by decide +kernel) (by decide +kernel) rfl rfl
    (by decide +kernel) hA hm hpc hF
    (fun s _ => cutG_born (fun h => absurd h (by decide)) (by simp [blksAt])) (o := 1416) (by omega) bC3_call
    (by decide) hr1 hr2 (by decide) (by decide) (fun _ _ _ => rfl) (fun _ => rfl)
    (fun σ s hrt _ _ _ hrsp hk0 hdf _ =>
      colPre_of hpre hSr hrt hrsp hk0 hdf hrod (by omega) (by omega) hrdi hrdx.le)
    (fun σ s d2 ⟨σ', t, hpost, hform, _, hNB, hno, hdf2, hhk⟩ => ⟨σ', _, hpost, hno, hNB, hdf2, hhk, fun hat => ?_⟩)
    (Q := fun _ => True) fun _ => trivial) fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  rw [hrsi, hrdx, hrdi] at hform
  exact push_new hat (by rw [off]; exact hform)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
