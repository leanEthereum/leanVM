module

public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Cnt
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.A.Lab

/-!
# `tables`' phase A: the columns' buffer

From `aH1`, `size_hint`'s result `(136, Some(136))` known (`hint_known`), the walk refutes `.LBB1172_369` (the
result not `Some`, or `usize::MAX`), an empty buffer and the capacity overflow, and calls `malloc(3288)`, 137
`String`s (`aH1_step`); a null block ends at `raw_vec::handle_error`, a stop entry, and a block is region 54 of `aB1`
(`aM1_step`). From `aB1` the second `size_hint` (`aB1_step`) and, from `aH2`, the walk refutes `.LBB1172_371` and the
reserve `.LBB1172_373` (the hint plus one is the capacity) and reaches the names' loop `aN 0` with the columns' empty
`Vec` a record (`aH2_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

sym_walk wAH1 := run code jt cutsA aH1.i (withRoA aH1 hintW).S

theorem aH1_call : callOk2 [] [(.rax, 104)] [] aH1 aM1 aH1.rs.length wAH1.S0 [(0, 0, 2064)] [] [] = true := by
  decide +kernel

theorem aH1_cov : (aH1.dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [(.rax, 104)] []) aH1 aM1 aH1.rs.length) =
    true := by
  decide +kernel

theorem aH1_regs : wAH1.S0.reg .rsp = some (.ptr 0 0) ∧ wAH1.S0.reg .rdi = some (.lit 3288) := by decide +kernel

sym_walk wAM1 := run code jt cutsA aM1.i aM1.S

theorem aM1_edge : edgeOk2 [] aM1 aB1 aM1.rs.length wAM1.S0 [] = true := by decide +kernel

theorem aM1_within : writesWithin wAM1.S0 [] = true := by decide +kernel

sym_walk wAB1 := run code jt cutsA aB1.i aB1.S

theorem aB1_call :
    callOk2 [] [] [] aB1 aH2 aB1.rs.length wAB1.S0 [(0, 0, 2064)] [(0, 1416, 1440)] [] = true := by
  decide +kernel

theorem aB1_cov : (aB1.dirty ++ [(0, 0, 2064)] ++ [(0, 1416, 1440)]).all
    (coveredP [] (exOf [] []) aB1 aH2 aB1.rs.length) = true := by
  decide +kernel

theorem aB1_regs : wAB1.S0.reg .rsp = some (.ptr 0 0) ∧ wAB1.S0.reg .rdi = some (.ptr 0 1416) ∧
    wAB1.S0.reg .rsi = some (.ptr 0 456) := by
  decide +kernel

theorem aB1_iter : iterW.all (hasWord aB1 wAB1.S0) = true := by decide +kernel

sym_walk wAH2 := run code jt cutsA aH2.i (withRoA aH2 hintW).S

theorem aH2_edge : edgeOk2 [] aH2 (aN 0) aH2.rs.length wAH2.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem aH2_cols : (⟨0, 1176, 8, .lit 137⟩ : Write) ∈ aH2.S.known ∧ (⟨0, 1184, 8, .ptr 53 0⟩ : Write) ∈ aH2.S.known ∧
    untouched wAH2.S0 0 1176 8 = true ∧ untouched wAH2.S0 0 1184 8 = true := by
  decide +kernel

theorem aH2_keep : ((rCb : ARecs).recs.all fun q => untouched wAH2.S0 0 q.1 q.2) = true := by decide +kernel

theorem vec_hoH2 : LabsOk aH2 = true := by decide +kernel

theorem vec_hrH2 : aH2.rs.take 10 = rsGb false := by decide +kernel

theorem aH2_cov : (aH2.dirty ++ [(0, 0, 2064)]).all (coveredP [] [] aH2 (aN 0) 10) = true := by decide +kernel

/-! ## The cuts' shapes -/

theorem vec_hH1 : Std0 aH1 = true := by decide +kernel

theorem vec_hM1 : Std0 aM1 = true := by decide +kernel

theorem vec_hB1 : Std0 aB1 = true := by decide +kernel

theorem vec_hH2 : Std0 aH2 = true := by decide +kernel

theorem vec_hN0 : Std0 (aN 0) = true := by decide +kernel

theorem vec_hdH1 : DirtyG aH1 = true := by decide +kernel

theorem vec_hdH2 : DirtyG aH2 = true := by decide +kernel

theorem vec_hlH1 : LabsA aH1 = true := by decide +kernel

theorem vec_hlH2 : LabsA aH2 = true := by decide +kernel

theorem vec_hoH1 : LabsOk aH1 = true := by decide +kernel

theorem vec_hoM1 : LabsOk aM1 = true := by decide +kernel

theorem vec_hoB1 : LabsOk aB1 = true := by decide +kernel

theorem vec_hbH1 : BornG aH1 = true := by decide +kernel

theorem vec_hbM1 : BornG aM1 = true := by decide +kernel

theorem vec_hbB1 : BornG aB1 = true := by decide +kernel

theorem vec_hrH1 : aH1.rs.take 10 = rsGb false := by decide +kernel

theorem vec_hrM1 : aM1.rs.take 10 = rsGb false := by decide +kernel

theorem vec_hrB1 : aB1.rs.take 10 = rsGb false := by decide +kernel

theorem vec_hMH : aM1.rs = aH1.rs := by decide +kernel

theorem vec_haM1 : aM1.aliases = [] := by decide +kernel

theorem vec_hgM1 : aM1.bounds = alignedG := by decide +kernel

theorem vec_hBM : aB1.rs = aM1.rs ++ [(104, 3288)] := by decide +kernel

theorem vec_hbnB : aM1.rs.length ∈ aB1.born := by decide +kernel

theorem vec_haB1 : aB1.aliases = [] := by decide +kernel

theorem vec_hgB1 : aB1.bounds = alignedG := by decide +kernel

theorem vec_hpM1 : ∀ q ∈ aM1.rs, 0 < q.2 ∨ q = (22, 0) := by decide +kernel

theorem vec_hdMB : ∀ q ∈ aM1.dirty, q ∈ aB1.dirty := by decide +kernel

theorem vec_hHB : aH2.rs = aB1.rs.take aB1.rs.length := by decide +kernel

theorem vec_haH2 : aH2.aliases = [] := by decide +kernel

theorem vec_hgH2 : aH2.bounds = alignedG := by decide +kernel

theorem vec_hbH1p : aH1.born = [6] := by decide +kernel

theorem vec_hbM1p : aM1.born = [6] := by decide +kernel

theorem vec_hbB1p : aB1.born = [6, 53] := by decide +kernel

theorem vec_hbH2p : aH2.born = [6, 53] := by decide +kernel

theorem vec_hNl : (aN 0).rs.length ≤ aH2.rs.length := by decide +kernel

theorem vec_haN : (aN 0).aliases = [] := by decide +kernel

theorem vec_hgN : (aN 0).bounds = alignedG := by decide +kernel

theorem vec_hrN : (aN 0).rs.take 10 = rsGb false := by decide +kernel

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The records with `"cnt_bc"` and `size_hint`'s result. -/
abbrev rH1 : ARecs := { rCb with ws := hintWs }

/-- **`malloc(3288)`**, from `aH1` to `aM1`. -/
theorem aH1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 aH1 (fun g d => AFacts rt σ0 m0 rH1 [] g d ∧ True) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 aM1 (fun g d => AMal rt σ0 m0 rH1 [] 104 3288 g d ∧ True) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine walkA hp hpre hS hA vec_hH1 vec_hdH1 vec_hlH1 (ws := hintW) (fun w hw => .inr (.inr (hint_known hA vec_hH1
    (fun q hq => by simp [hintWs] at hq ⊢; simpa using hq) w hw))) wAH1 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hF : AFacts rt σ0 m0 rH1 [] g st1.data :=
    AFacts.leafKeep hpre hS hA vec_hH1 hm (callOk2_within aH1_call) (fun h => .inl h) (by decide +kernel) (by decide)
  exact a_malloc (A := aH1) (B := aM1) (r := rH1) (j := 104) (sz := 3288)
      (padF := fun _ => []) hmal hSr hpre vec_hH1 vec_hM1
    vec_hrH1 vec_hMH vec_hoH1 vec_haM1 vec_hgM1 vec_hbH1 hA hm hpc hF
        (fun s _ => born6 vec_hbH1p vec_hrH1 rfl) aH1_call aH1_cov
    aH1_regs.1 (by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ aH1_regs.2]; rfl) (by decide) (by decide)
    (fun d2 j' h => by rcases h with rfl | rfl | rfl <;> rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => trivial)

/-- **After `malloc(3288)`**: a null block ends at `raw_vec::handle_error`, a stop entry; a block, 8-aligned, is
region 53 of `aB1`. -/
theorem aM1_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 aM1 (fun g d => AMal rt σ0 m0 rH1 [] 104 3288 g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 aB1
      (fun g d => AFacts rt σ0 m0 rH1 [(g 104, 3288)] g d ∧ (g 104).toNat % 8 = 0) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wAM1 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)), trivial⟩
  have hnz : g 104 ≠ 0 := fun h0 => by
    have h1 := hc.1
    have h2 := (zero_test (.var 104) (env := aM1.envAt k g st.data) rfl).mpr h0
    simp only [SBool.eval] at h1 h2
    rw [h2] at h1
    cases h1
  have hal : (g 104).toNat % 8 = 0 := by
    rcases hA.p.1 with ⟨h0, -⟩ | ⟨-, h8, -⟩
    · exact absurd h0 hnz
    · exact h8 (by decide)
  have hA' := hA.reP (P' := fun g' d => AMal rt σ0 m0 rH1 [] 104 3288 g' d ∧ (g 104).toNat % 8 = 0) ⟨hA.p.1, hal⟩
  have h := a_blk (A := aM1) (B := aB1) (r := rH1) (pad := []) (j := 104) (sz := 3288) hpre hS vec_hM1 vec_hB1
    (buf := false) vec_hrM1 vec_hoM1 vec_hbM1 vec_hBM vec_hbnB vec_haB1 vec_hgB1 vec_hpM1 (by decide) vec_hdMB hA' hnz
    (fun s _ => born6 vec_hbM1p vec_hrM1 rfl) hm hpc aM1_edge aM1_within
  refine .done _ (.inr ⟨_, h.reP ?_⟩)
  have hp := h.p
  simp only [List.nil_append] at hp
  exact hp

/-- **The second `size_hint`**, from `aB1` to `aH2`. -/
theorem aB1_step (hp : Placed code k) (hhint : ColumnsHintSpec) (hSh : columnsHintStack + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 aB1 (fun g d => AFacts rt σ0 m0 rH1 [(g 104, 3288)] g d ∧ (g 104).toNat % 8 = 0) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 aH2
      (fun g' d => AFacts rt σ0 m0 { rCb with ws := [] ++ hintWs } [(g 104, 3288)] g' d ∧
        g' 104 = g 104 ∧ (g' 104).toNat % 8 = 0) g' st') st := by
  have hS : 2064 ≤ S := by unfold columnsHintStack at hSh; omega
  have hA' := hA.reP (P' := fun g' d => AFacts rt σ0 m0 rH1 [(g 104, 3288)] g' d ∧ (g 104).toNat % 8 = 0) hA.p
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wAB1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hb53 : (aB1.envAt k g st.data).regions[53]? = some (g 104, 3288) := by
    show (aB1.regions g)[53]? = _
    rw [Cut.regions_get, show aB1.rs[53]? = some (104, 3288) by decide +kernel]
    rfl
  have hF : AFacts rt σ0 m0 rH1 [(g 104, 3288)] g st1.data :=
    AFacts.leafKeep hpre hS hA' vec_hB1 hm (callOk2_within aB1_call) (fun h => .inl h) (by decide +kernel)
      (by decide)
  exact a_hint (A := aB1) (B := aH2) (r := rCb) (pad := [(g 104, 3288)]) (σs := []) hhint hSh hpre vec_hB1 vec_hH2
    vec_hrB1 (by decide) vec_hHB vec_hoB1 vec_haH2 vec_hgH2 vec_hbB1 hA hm hpc hF.dropWs aB1_call aB1_cov aB1_regs.1
    aB1_regs.2.1 aB1_regs.2.2 aB1_iter (by decide) (by decide) (fun s _ j hj b sz hb i hi => by
      rw [vec_hbB1p] at hj
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl
      · rw [Cut.regions_get, show aB1.rs[6]? = some (22, 0) by decide +kernel] at hb
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        omega
      · rw [show (aB1.regions g)[53]? = _ from hb53] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact ⟨(g 104, 3288), by simp, inRange_add hi⟩)
    (Q := fun g' => g' 104 = g 104 ∧ (g' 104).toNat % 8 = 0) (fun _ => ⟨rfl, hA.p.2⟩)

/-- The records at the names' loop: the columns' empty `Vec`, `"cnt_bc"`. -/
abbrev rN0 : ARecs := { vec := true, n := 0, pend := [(432, "cnt_bc")] }

/-- **The second hint, and the columns' `Vec`**, from `aH2` to the names' loop `aN 0`. -/
theorem aH2_step (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 aH2 (fun g' d => AFacts rt σ0 m0 { rCb with ws := [] ++ hintWs } [(g 104, 3288)] g' d ∧
        (g' 104).toNat % 8 = 0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (aN 0)
      (fun g' d => AFacts rt σ0 m0 rN0 [] g' d ∧ True) g' st') st := by
  refine walkA hp hpre hS hA vec_hH2 (by decide +kernel) (by decide +kernel) (ws := hintW)
    (fun w hw => .inr (.inr (hint_known hA vec_hH2 (fun q hq => by simp [hintWs] at hq ⊢; simpa using hq) w hw)))
    wAH2 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hF0, hal⟩ := hA.p
  have hF := hF0.dropWs
  have hA' := hA.reP (P' := fun g' d => AFacts rt σ0 m0 rCb [(g 104, 3288)] g' d ∧ True) ⟨hF, trivial⟩
  have hw := edgeOk2_within aH2_edge
  have hF1 : AFacts rt σ0 m0 rCb [(g 104, 3288)] g st1.data :=
    AFacts.leafKeep hpre hS hA' vec_hH2 hm hw (fun h => .inl h) aH2_keep (by decide)
  set E0 := aH2.envAt k g st.data
  have hb0 : E0.regions[0]? = some (fr0 m0, 2072) := frame_region hA vec_hH2
  have hb53 : E0.regions[53]? = some (g 104, 3288) := by
    show (aH2.regions g)[53]? = _
    rw [Cut.regions_get, show aH2.rs[53]? = some (104, 3288) by decide +kernel]
    rfl
  have u1176 : UsizeAt st1.data.dmem (off (fr0 m0) 1176) 137 := by
    have := usizeAt_of_bytes (d := st.data.dmem) (a := E0.base 0 + BitVec.ofNat 64 1176)
      (x := (Sym.lit 137).eval E0) fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hA.m.known _ aH2_cols.1 i hi
    have e : ((Sym.lit 137).eval E0).toNat = 137 := by
      show (BitVec.ofNat 64 137).toNat = 137
      rfl
    rw [e, Env.base_eq hb0] at this
    exact UsizeAt.move this (untouched_same hm hb0 (by omega) aH2_cols.2.2.1)
  have u1184 : UsizeAt st1.data.dmem (off (fr0 m0) 1184) (g 104).toNat := by
    have := usizeAt_of_bytes (d := st.data.dmem) (a := E0.base 0 + BitVec.ofNat 64 1184)
      (x := (Sym.ptr 53 0).eval E0) fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hA.m.known _ aH2_cols.2.1 i hi
    have e : (Sym.ptr 53 0).eval E0 = g 104 := by
      show E0.base 53 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb53]
      exact BitVec.add_zero _
    rw [e, Env.base_eq hb0] at this
    exact UsizeAt.move this (untouched_same hm hb0 (by omega) aH2_cols.2.2.2)
  have hF2 : AFacts rt σ0 m0 rN0 [] g st1.data :=
    AFacts.toVec (b := g 104) (c := 137) hF1 rfl u1176 u1184 (by decide) (by norm_num) hal
  have hbd := alignedG_ok (k := k) (d := st1.data) (g := g) hpre hS vec_hN0 vec_hrN (base0 hA vec_hH2).1
    (g46_label hA vec_hoH2 vec_hrH2)
  exact .done _ ⟨g, a_edge (A := aH2) (B := aN 0) vec_hNl vec_haN hA hF (fun s _ j hj b sz hb i hi => by
      rw [vec_hbH2p] at hj
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl
      · rw [Cut.regions_get, show aH2.rs[6]? = some (22, 0) by decide +kernel] at hb
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        omega
      · rw [show (aH2.regions g)[53]? = _ from hb53] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact ⟨(g 104, 3288), by simp, inRange_add hi⟩) hm hpc aH2_edge aH2_cov (by rw [vec_hgN]; exact hbd)
    (P := fun g' d => AFacts rt σ0 m0 rN0 [] g' d ∧ True) ⟨hF2, trivial⟩⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
