module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Add1

/-!
# `tables`' phase G: `prod(b, v_pc, 0) + prod(b, pc, 1) + col(pc, 1)`

From `gA1`, `col(pc, 1)` writes its form at the frame's 408 (`gA1_step`), then `<Form as Add>::add` adds it to the
sum at the frame's 24 and writes `state_derived`'s next `pc` at the frame's 56 (`gL1_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- `prod(b, v_pc, 0) + prod(b, pc, 1)`. -/
abbrev nextPc2 : FormRs := (prod 13 6 0).add (prod 13 0 1)

/-- G's records at `gL1`: the sum at the frame's 24, `col(pc, 1)` at 408. -/
abbrev rL1 : GRecs := { rJ with fs := [(24, nextPc2), (408, col 0 1)] }

/-- G's records at `gA2`: `state_derived`'s next `pc`, `prod(b, v_pc, 0) + prod(b, pc, 1) + col(pc, 1)`, at the
frame's 56. -/
abbrev rA2 : GRecs := { rJ with fs := [(56, nextPc2.add (col 0 1))] }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sa : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`col(pc, 1)`**, from `gA1` to `gL1`: its form at the frame's 408. -/
theorem gA1_step (hp : Placed code k) (hcol : ColSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gA1 (GFacts rt σ0 m0 14 rA1 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gL1
      (GFacts rt σ0 m0 14 rL1 []) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGA1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := gA1_regs
  have hA0 : Std0 gA1 = true := by decide
  have hw := callOk2_within gA1_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hun : (rA1.recs.all fun q => untouched wGA1.S0 0 q.1 q.2) = true := gA1_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => .inl h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have hrdi : reg st1.data .rdi = fr0 m0 + BitVec.ofNat 64 408 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hr2]
    show (gA1.envAt k g st.data).base 0 + BitVec.ofInt 64 ((408 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrsi : (reg st1.data .rsi).toNat = 0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    show (g 31).toNat = 0
    rw [show g 31 = 0 from hA.p.1.2.1.2 0 (by omega)]
    rfl
  have hrdx : (reg st1.data .rdx).toNat = 1 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    rfl
  refine Eventually.mono (g_call (Sr := Sr) (l := colLabel) (B := gL1) (σs := []) (res := [])
    (padF := fun _ => []) (r := rA1) (r' := rL1)
    (Pc := fun σ => ColPre rt Sr σ) (Qc := fun σ => ColPost rt Sr σ) hcol hSr hpre
    hA0 (by decide) rfl (p := 10) (by decide) rfl rfl rfl rfl (by decide) hA hm hpc hF
    (fun s hat j hj b sz hb i hi => ?_) (o := 408) (by omega) gA1_call (by decide) hr1 hr2 (by decide) (by decide)
    (fun _ _ _ => rfl) (fun _ => rfl)
    (fun σ s hrt _ _ _ hrsp hk0 hdf _ =>
      colPre_of hpre hSr hrt hrsp hk0 hdf hrod (by omega) (by omega) hrdi hrdx.le)
    (fun σ s d2 ⟨σ', t, hpost, hform, _, hNB, hno, hdf2, hhk⟩ => ⟨σ', _, hpost, hno, hNB, hdf2, hhk, fun hat => ?_⟩)
    (Q := fun _ => True) fun _ => trivial) fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  · -- the born region: the result's buffer
    have hj6 : j = 6 := by simpa [gA1, cutG] using hj
    subst hj6
    rw [show (gA1.regions g)[6]? = some (g 22, 624) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨_, List.mem_cons_self, inRange_add hi⟩
  · -- the result, a record
    rw [hrsi, hrdx, hrdi] at hform
    exact push_new hat (by rw [off]; exact hform)

/-- **`prod(b, v_pc, 0) + prod(b, pc, 1) + col(pc, 1)`**, from `gL1` to `gA2`: the sum at the frame's 56. -/
theorem gL1_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gL1 (GFacts rt σ0 m0 14 rL1 []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gA2
      (GFacts rt σ0 m0 14 rA2 []) g' st') st := by
  have hS : 2064 ≤ S := by unfold formAddStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGL1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := gL1_regs
  have hA0 : Std0 gL1 = true := by decide
  have hw := callOk2_within gL1_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hun : (rL1.recs.all fun q => untouched wGL1.S0 0 q.1 q.2) = true := gL1_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => .inl h) hun (by decide)
  exact g_formAdd (rk := rJ) hadd hSr hpre hA0 (by decide) rfl (le_refl _) rfl rfl rfl rfl (by decide)
    (FormRs.add_sorted (prod_sorted _ _ _) _) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) hrod
    (by decide) (by decide) gL1_call (by decide) hr1 hr2 hr3 hr4 (by decide) (by decide)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
