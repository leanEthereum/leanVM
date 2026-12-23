module

public import ProverAsm.Bus.X64.LayoutTables.Tables.D.W1
public import ProverAsm.Bus.X64.LayoutTables.Tables.D.Arith
public import ProverAsm.Bus.X64.LayoutTables.Tables.D.Buf
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Named
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Store

/-!
# `tables`' phase D: the result's buffer, XOR's columns and `Flushes`

Phase D's records before the result's buffer (`rAr0`): KECCAK's `Table` at the frame's 1832; `named` writes the
columns at 920, `flushes_arith` the `Flushes` at 88. From `arC` (phase C done) `malloc(624)` hands out the result's
buffer (`arC_step`, `arM_step`, `arM1_step`, `arB_step`), then `named(ARITH_COLUMNS)` writes XOR's columns
(`arR_step`) and `flushes_arith(XOR, false)` its `Flushes` (`arN_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- Phase D's records before `malloc(624)`: KECCAK's `Table`, the layout of XOR's and MUL's columns and `Flushes`,
no result's buffer. -/
abbrev rAr0 : GRecs := { ts := [(1832, 5)], co := 920, cn := arithColumnsRs, fo := 88, buf := false }

/-- With the result's buffer. -/
abbrev rArR : GRecs := { rAr0 with buf := true }

/-- With XOR's columns. -/
abbrev rArN : GRecs := { rArR with named := true }

/-- With XOR's `Flushes`. -/
abbrev rArF : GRecs := { rArN with fl := some (flushesArithRs opXorRs false) }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`malloc(624)`**, from `arC` to `arM`: the result's buffer null or a new block. -/
theorem arC_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 arC (GFacts rt σ0 m0 0 rAr0 []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 arM (GMal rt σ0 m0 0 rAr0 [] 48 624) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsD) (jt := jt) wArC ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := arC_regs
  have hA0 : Std0 arC = true := by decide
  have hun : (rAr0.recs.all fun q => untouched wArC.S0 0 q.1 q.2) = true := all_of_eq arC_writes (by decide)
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within arC_call) (fun h => .inl h) hun (by decide)
  refine Eventually.mono (g_malloc (B := arM) hmal hSr hpre hA0 (by decide) rfl rfl rfl rfl rfl (by decide) hA hm
    hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) arC_call (by decide) hr1 hr2 (by omega) (by decide)
    (by decide) (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> first | rfl | omega)
    (fun _ => rfl) (padF := fun _ => []) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial)
    fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block stored at the frame's 392**, from `arM` to `arM1`: a leaf that writes the frame only. -/
theorem arM_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 arM (GMal rt σ0 m0 0 rAr0 [] 48 624) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 arM1 (GMal rt σ0 m0 0 rAr0 [] 48 624) g' st') st := by
  have hA0 : Std0 arM = true := by decide
  have h17 := (base0 hA hA0).1
  refine At2.walk hp hA (cuts := cutsD) (jt := jt) wArM ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hleaf : ∀ {pad}, GFacts rt σ0 m0 0 rAr0 pad g st.data → GFacts rt σ0 m0 0 rAr0 pad g st'.data :=
    fun hF => GFacts.leaf hpre hS (hA.reP (P' := GFacts rt σ0 m0 0 rAr0 _) hF) hA0 hm arM_within
      (fun h => .inl h) (all_of_eq arM_writes (by decide)) (by decide)
  have hbd : ∀ q ∈ arM1.bounds, (q.1.eval (arM1.envAt k g st'.data)).toNat < q.2 :=
    alignedG_ok hpre hS (by decide) rfl (show g 17 = _ from h17)
      (show g 46 = _ from g46_label (buf := false) hA rfl rfl)
  have hbl : ∀ {pad : List (BitVec 64 × Nat)}, ∀ j ∈ arM.born, ∀ b sz, (arM.regions g)[j]? = some (b, sz) →
      ∀ i < sz, InRegions (pad ++ rAr0.rb g) (b + BitVec.ofNat 64 i) := fun {_} =>
    cutG_born (fun h => absurd h (by decide)) fun x hx => by simp [blksAt] at hx
  have hedge := fun {pad : List (BitVec 64 × Nat)} (hF : GFacts rt σ0 m0 0 rAr0 pad g st.data)
      {P : (Nat → BitVec 64) → MachineData → Prop} (hP : P g st'.data) =>
    g_edge (A := arM) (B := arM1) (p := 10) (by decide) rfl (by decide) hA hF hbl hm hpc arM_edge arM_cov hbd hP
  rcases hA.p with ⟨h0, hF⟩ | ⟨h0, h8, hF⟩
  · exact hedge hF (P := GMal rt σ0 m0 0 rAr0 [] 48 624) (.inl ⟨h0, hleaf hF⟩)
  · exact hedge hF (P := GMal rt σ0 m0 0 rAr0 [] 48 624) (.inr ⟨h0, h8, hleaf hF⟩)

/-- **The null test**, from `arM1` to `arB`: a null block stops at `handle_alloc_error`; a block is region 10. -/
theorem arM1_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 arM1 (GMal rt σ0 m0 0 rAr0 [] 48 624) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 arB (GFacts rt σ0 m0 0 rAr0 [(g' 48, 624)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsD) (jt := jt) wArM1 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  have h := g_blk (A := arM1) (B := arB) (n := 0) (r := rAr0) (pad := []) (j := 48) (sz := 624) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g d => GMal rt σ0 m0 0 rAr0 [] 48 624 g d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc arM1_edge arM1_within
  rw [show gOf [] (arM1.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **The result's buffer**, from `arB` to `arR`: the block region 6, ghost 22. -/
theorem arB_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 arB (GFacts rt σ0 m0 0 rAr0 [(g 48, 624)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 arR (GFacts rt σ0 m0 0 rArR []) g' st') st :=
  g_rbuf hp hpre hS wArB arB_edge arB_within arB_cov rfl hA

/-- **`named(ARITH_COLUMNS)`**, from `arR` to `arN`: XOR's columns at the frame's 920. -/
theorem arR_step (hp : Placed code k) (hnamed : NamedSpec rt Sr) (hSr : namedStack Sr + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 arR (GFacts rt σ0 m0 0 rArR []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 arN (GFacts rt σ0 m0 0 rArN []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsD) (jt := jt) wArR ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact named_call hnamed hSr hpre (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl (arithTab hpre)
    (by decide) (by decide) (o := 920) (by omega) (by omega) rfl rfl rfl rfl rfl hA hm hpc arR_call (by decide)
    arR_regs (all_of_eq arR_writes (by decide)) (by decide) (by decide)

/-- **`flushes_arith(opcode, multiply)`** from a cut of D whose walk's leaf passes the opcode `op` and `mul` as
literals, the `Flushes` at the frame's 88: `g_flushesArith`. -/
theorem d_flushes (hfa : FlushesArithSpec rt Sr) (hSr : flushesArithStack Sr + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {iA iB retA retB : Nat} {Sy : SState} {r : GRecs} (hfl : r.fl = none)
    (hfo : r.fo = 88) (hrb : r.buf = true) {op : Nat} {mul : Bool} (hop : op < 2 ^ 64)
    (hok : callOk2 [] [] [] (cutG iA [] [] [] retA) (cutG iB [] [] [] retB) 10 Sy [(0, 0, 2064)] [(0, 88, 136)] [] =
      true)
    (hcv : ((cutG iA [] [] [] retA).dirty ++ [(0, 0, 2064)] ++ [(0, 88, 136)]).all
      (coveredP [] (exOf [] []) (cutG iA [] [] [] retA) (cutG iB [] [] [] retB) 10) = true)
    (hbn : BornG (cutG iA [] [] [] retA) = true) (hd : DirtyG (cutG iA [] [] [] retA) = true)
    (hregs : Sy.reg .rsp = some (.ptr 0 0) ∧ Sy.reg .rdi = some (.ptr 0 88) ∧ Sy.reg .rsi = some (.lit op) ∧
      Sy.reg .rdx = some (.lit mul.toNat))
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec : ∀ q ∈ r.recs, q.1 + q.2 ≤ 88 ∨ 136 ≤ q.1)
    (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA [] [] [] retA) (GFacts rt σ0 m0 0 r []) g st) {st1 : MachineState}
    (hm : Match ((cutG iA [] [] [] retA).envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok ((cutG iA [] [] [] retA).envAt k g st.data) k st1 (.call flushesArithLabel iB)) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtT k S σ0 m0 (cutG iB [] [] [] retB)
      (GFacts rt σ0 m0 0 { r with fl := some (flushesArithRs op mul) } []) g' st2) st1 := by
  have hS : 2064 ≤ S := by unfold flushesArithStack at hSr; omega
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hregs
  have hA0 : Std0 (cutG iA [] [] [] retA) = true := rfl
  have hw := callOk2_within hok
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => .inl h) hun hrec2
  have hl : LimG (cutG iA [] [] [] retA) [(0, 0, 2064)] = true := rfl
  exact g_flushesArith hfa hSr hpre hA0 rfl rfl rfl rfl rfl rfl hbn
    hfl (by omega) (by omega) hA hm hpc hF
    (fun s _ => cutG_born (fun _ => by simp [GRecs.rb, hrb]) (by simp [blksAt]))
    (rod_leaf hpre hS hA hA0 hd hm hw hl) (by rw [hfo]; exact hok) (by rw [hfo]; exact hcv)
    hr1 (by rw [hfo]; exact hr2)
    (by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]; exact Nat.mod_eq_of_lt hop)
    (by rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]; cases mul <;> rfl)
    (by rw [hfo]; exact hrec) hrec2

/-- **`flushes_arith(XOR, false)`**, from `arN` to `arF`: XOR's `Flushes` at the frame's 88. -/
theorem arN_step (hp : Placed code k) (hfa : FlushesArithSpec rt Sr) (hSr : flushesArithStack Sr + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 arN (GFacts rt σ0 m0 0 rArN []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 arF (GFacts rt σ0 m0 0 rArF []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsD) (jt := jt) wArN ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact d_flushes (op := 0) (mul := false) hfa hSr hpre rfl rfl rfl (by decide) arN_call (by decide) (by decide)
    (by decide) arN_regs (all_of_eq arN_writes (by decide)) (by decide) (by decide) hA hm hpc

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
