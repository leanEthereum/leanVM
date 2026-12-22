module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.SD
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W5

/-!
# `tables`' phase G: `bytecode`'s operands, built inline

From `gS`, the operands' buffer from `malloc(120)` (region 10 until `gV`, the blocks the code is filling), then
`col(o_c, 0)`, `col(o_d, 0)` and `col(o_f, 0)` built inline and made records at the frame's 56, 24 and 200 (`gS_step`
to `gB15_step`), the first `constant(E::ZERO)` built inline and made a record at the frame's 408 (`gD6_step` to
`gB16_step`), then the second constant's leaf (`gD7_step`, `gM17_step`). `Bytecode` goes on from `gB17`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- G's records with the first `n` operands at the frame's offsets `opsO`. -/
abbrev rO1 : GRecs := { rS with fs := [(56, col 2 0)] }
abbrev rO2 : GRecs := { rS with fs := [(56, col 2 0), (24, col 3 0)] }
abbrev rO3 : GRecs := { rS with fs := [(56, col 2 0), (24, col 3 0), (200, col 4 0)] }
abbrev rO4 : GRecs := { rS with fs := [(56, col 2 0), (24, col 3 0), (200, col 4 0), (408, constant 0)] }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-! ## The buffer -/

/-- **`malloc(120)`**, from `gS` to `gM9`: the operands' buffer null or a new block. -/
theorem gS_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gS (GFacts rt σ0 m0 14 rS []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM9 (GMal rt σ0 m0 14 rS [] 52 120) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGS ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gS_regs
  have hA0 : Std0 gS = true := by decide
  have hun : (rS.recs.all fun q => untouched wGS.S0 0 q.1 q.2) = true := gS_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gS_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM9) (padF := fun g => [])
    hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gS_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM9` to `gB9`: a null block stops at `handle_alloc_error`; a block is region 10. -/
theorem gM9_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM9 (GMal rt σ0 m0 14 rS [] 52 120) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB9 (GFacts rt σ0 m0 14 rS [(g' 52, 120)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM9 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 52 ≠ 0 := fun h0 => by
    have := (zero_test (.var 52) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM9) (B := gB9) (n := 14) (r := rS) (pad := []) (j := 52) (sz := 120) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rS [] 52 120 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM9_edge gM9_within
  rw [show gOf [] (gM9.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-! ## `col(o_c, 0)`, inline -/

/-- **`malloc(8)`**, from `gB9` to `gM10`: `col(o_c, 0)`'s key's buffer null or a new block. -/
theorem gB9_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gB9 (GFacts rt σ0 m0 14 rS [(g 52, 120)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM10 (GMal rt σ0 m0 14 rS [(g' 52, 120)] 48 8) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB9 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gB9_regs
  have hA0 : Std0 gB9 = true := by decide
  have hun : (rS.recs.all fun q => untouched wGB9.S0 0 q.1 q.2) = true := gB9_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gB9_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM10) (padF := fun g => [(g 52, 120)])
    hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gB9_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM10` to `gB10`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem gM10_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM10 (GMal rt σ0 m0 14 rS [(g 52, 120)] 48 8) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB10
        (GFacts rt σ0 m0 14 rS [(g' 52, 120), (g' 48, 8)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM10 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM10) (B := gB10) (n := 14) (r := rS) (pad := [(g 52, 120)]) (j := 48) (sz := 8) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rS [(g 52, 120)] 48 8 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM10_edge gM10_within
  rw [show gOf [] (gM10.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`malloc(544)`**, from `gB10` to `gM11`: the leaf null or a new block. -/
theorem gB10_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 gB10 (GFacts rt σ0 m0 14 rS [(g 52, 120), (g 48, 8)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM11 (GMal rt σ0 m0 14 rS [(g' 52, 120), (g' 48, 8)] 49 544) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB10 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gB10_regs
  have hA0 : Std0 gB10 = true := by decide
  have hun : (rS.recs.all fun q => untouched wGB10.S0 0 q.1 q.2) = true := gB10_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gB10_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM11) (padF := fun g => [(g 52, 120), (g 48, 8)])
    hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gB10_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM11` to `gB11`: a null block stops at `handle_alloc_error`; a block is region 12. -/
theorem gM11_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM11 (GMal rt σ0 m0 14 rS [(g 52, 120), (g 48, 8)] 49 544) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB11
        (GFacts rt σ0 m0 14 rS [(g' 52, 120), (g' 48, 8), (g' 49, 544)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM11 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM11) (B := gB11) (n := 14) (r := rS) (pad := [(g 52, 120), (g 48, 8)])
      (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rS [(g 52, 120), (g 48, 8)] 49 544 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM11_edge gM11_within
  rw [show gOf [] (gM11.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`col(o_c, 0)` a record**, from `gB11` to `gD4`: the leaf writes the form at the frame's 56, and the edge drops
regions 11 and 12. -/
theorem gB11_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 gB11 (GFacts rt σ0 m0 14 rS [(g 52, 120), (g 48, 8), (g 49, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gD4 (GFacts rt σ0 m0 14 rO1 [(g' 52, 120)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB11 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gB11 = true := by decide
  have hun : (rS.recs.all fun q => untouched wGB11.S0 0 q.1 q.2) = true := gB11_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm gB11_within (fun h => cutG_lim hA (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h11 : (gB11.regions g)[11]? = some (g 48, 8 * 1) := rfl
  have h12 : (gB11.regions g)[12]? = some (g 49, 544) := rfl
  obtain ⟨h48, h48a⟩ := hA.p.2 (g 48, 8) (by simp)
  have hform := inline_form hA hm hb0 (o := 56) (by omega) (rk := 11) (rl := 12) (n := 1) h11 h12 (by decide)
    h48 h48a (ks := [.var 33]) rfl gB11_inline gB11_len
  have hks : ([Sym.var 33].map fun s => (s.eval (gB11.envAt k g st.data)).toNat) = [2] := by
    show [(g 33).toNat] = [2]
    rw [show g 33 = 2 from hA.p.1.2.1.2 2 (by omega)]
    rfl
  rw [hks, col_term] at hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨1, g 48⟩, [2], eNew 1 0 0)] [])) =
      [(g 49, 544), (g 48, 8 * 1)] := Term.leaf_blocks _ _ (by decide) _
  have hF2 : GFacts rt σ0 m0 14 rO1 [(g 52, 120)] g st1.data := GFacts.addForm hF (by
    rw [hfb]
    exact (List.reverse_perm _).symm) (by rw [off]; exact hform)
  exact g_drop (B := gD4) (p := 11) hpre hS hA0 (by decide) rfl (by decide) rfl rfl rfl rfl (by decide) hA hA.p
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gB11_edge gB11_cov hF2

/-! ## `col(o_d, 0)`, inline -/

/-- **`malloc(8)`**, from `gD4` to `gM12`: `col(o_d, 0)`'s key's buffer null or a new block. -/
theorem gD4_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gD4 (GFacts rt σ0 m0 14 rO1 [(g 52, 120)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM12 (GMal rt σ0 m0 14 rO1 [(g' 52, 120)] 48 8) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGD4 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gD4_regs
  have hA0 : Std0 gD4 = true := by decide
  have hun : (rO1.recs.all fun q => untouched wGD4.S0 0 q.1 q.2) = true := gD4_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gD4_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM12) (padF := fun g => [(g 52, 120)])
    hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gD4_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM12` to `gB12`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem gM12_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM12 (GMal rt σ0 m0 14 rO1 [(g 52, 120)] 48 8) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB12
        (GFacts rt σ0 m0 14 rO1 [(g' 52, 120), (g' 48, 8)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM12 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM12) (B := gB12) (n := 14) (r := rO1) (pad := [(g 52, 120)]) (j := 48) (sz := 8) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rO1 [(g 52, 120)] 48 8 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM12_edge gM12_within
  rw [show gOf [] (gM12.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`malloc(544)`**, from `gB12` to `gM13`: the leaf null or a new block. -/
theorem gB12_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 gB12 (GFacts rt σ0 m0 14 rO1 [(g 52, 120), (g 48, 8)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM13 (GMal rt σ0 m0 14 rO1 [(g' 52, 120), (g' 48, 8)] 49 544) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB12 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gB12_regs
  have hA0 : Std0 gB12 = true := by decide
  have hun : (rO1.recs.all fun q => untouched wGB12.S0 0 q.1 q.2) = true := gB12_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gB12_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM13) (padF := fun g => [(g 52, 120), (g 48, 8)])
    hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gB12_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM13` to `gB13`: a null block stops at `handle_alloc_error`; a block is region 12. -/
theorem gM13_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM13 (GMal rt σ0 m0 14 rO1 [(g 52, 120), (g 48, 8)] 49 544) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB13
        (GFacts rt σ0 m0 14 rO1 [(g' 52, 120), (g' 48, 8), (g' 49, 544)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM13 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM13) (B := gB13) (n := 14) (r := rO1) (pad := [(g 52, 120), (g 48, 8)])
      (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rO1 [(g 52, 120), (g 48, 8)] 49 544 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM13_edge gM13_within
  rw [show gOf [] (gM13.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`col(o_d, 0)` a record**, from `gB13` to `gD5`: the leaf writes the form at the frame's 24, and the edge drops
regions 11 and 12. -/
theorem gB13_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 gB13 (GFacts rt σ0 m0 14 rO1 [(g 52, 120), (g 48, 8), (g 49, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gD5 (GFacts rt σ0 m0 14 rO2 [(g' 52, 120)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB13 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gB13 = true := by decide
  have hun : (rO1.recs.all fun q => untouched wGB13.S0 0 q.1 q.2) = true := gB13_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm gB13_within (fun h => cutG_lim hA (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h11 : (gB13.regions g)[11]? = some (g 48, 8 * 1) := rfl
  have h12 : (gB13.regions g)[12]? = some (g 49, 544) := rfl
  obtain ⟨h48, h48a⟩ := hA.p.2 (g 48, 8) (by simp)
  have hform := inline_form hA hm hb0 (o := 24) (by omega) (rk := 11) (rl := 12) (n := 1) h11 h12 (by decide)
    h48 h48a (ks := [.var 34]) rfl gB13_inline gB13_len
  have hks : ([Sym.var 34].map fun s => (s.eval (gB13.envAt k g st.data)).toNat) = [3] := by
    show [(g 34).toNat] = [3]
    rw [show g 34 = 3 from hA.p.1.2.1.2 3 (by omega)]
    rfl
  rw [hks, col_term] at hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨1, g 48⟩, [3], eNew 1 0 0)] [])) =
      [(g 49, 544), (g 48, 8 * 1)] := Term.leaf_blocks _ _ (by decide) _
  have hF2 : GFacts rt σ0 m0 14 rO2 [(g 52, 120)] g st1.data := GFacts.addForm hF (by
    rw [hfb]
    exact (List.reverse_perm _).symm) (by rw [off]; exact hform)
  exact g_drop (B := gD5) (p := 11) hpre hS hA0 (by decide) rfl (by decide) rfl rfl rfl rfl (by decide) hA hA.p
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gB13_edge gB13_cov hF2

/-! ## `col(o_f, 0)`, inline -/

/-- **`malloc(8)`**, from `gD5` to `gM14`: `col(o_f, 0)`'s key's buffer null or a new block. -/
theorem gD5_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gD5 (GFacts rt σ0 m0 14 rO2 [(g 52, 120)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM14 (GMal rt σ0 m0 14 rO2 [(g' 52, 120)] 48 8) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGD5 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gD5_regs
  have hA0 : Std0 gD5 = true := by decide
  have hun : (rO2.recs.all fun q => untouched wGD5.S0 0 q.1 q.2) = true := gD5_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gD5_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM14) (padF := fun g => [(g 52, 120)])
    hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gD5_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM14` to `gB14`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem gM14_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM14 (GMal rt σ0 m0 14 rO2 [(g 52, 120)] 48 8) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB14
        (GFacts rt σ0 m0 14 rO2 [(g' 52, 120), (g' 48, 8)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM14 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM14) (B := gB14) (n := 14) (r := rO2) (pad := [(g 52, 120)]) (j := 48) (sz := 8) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rO2 [(g 52, 120)] 48 8 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM14_edge gM14_within
  rw [show gOf [] (gM14.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`malloc(544)`**, from `gB14` to `gM15`: the leaf null or a new block. -/
theorem gB14_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
        (hA : AtT k S σ0 m0 gB14 (GFacts rt σ0 m0 14 rO2 [(g 52, 120), (g 48, 8)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM15 (GMal rt σ0 m0 14 rO2 [(g' 52, 120), (g' 48, 8)] 49 544) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB14 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gB14_regs
  have hA0 : Std0 gB14 = true := by decide
  have hun : (rO2.recs.all fun q => untouched wGB14.S0 0 q.1 q.2) = true := gB14_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gB14_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM15) (padF := fun g => [(g 52, 120), (g 48, 8)])
    hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gB14_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM15` to `gB15`: a null block stops at `handle_alloc_error`; a block is region 12. -/
theorem gM15_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM15 (GMal rt σ0 m0 14 rO2 [(g 52, 120), (g 48, 8)] 49 544) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB15
        (GFacts rt σ0 m0 14 rO2 [(g' 52, 120), (g' 48, 8), (g' 49, 544)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM15 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM15) (B := gB15) (n := 14) (r := rO2) (pad := [(g 52, 120), (g 48, 8)])
      (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rO2 [(g 52, 120), (g 48, 8)] 49 544 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM15_edge gM15_within
  rw [show gOf [] (gM15.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`col(o_f, 0)` a record**, from `gB15` to `gD6`: the leaf writes the form at the frame's 200, and the edge drops
regions 11 and 12. -/
theorem gB15_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtT k S σ0 m0 gB15 (GFacts rt σ0 m0 14 rO2 [(g 52, 120), (g 48, 8), (g 49, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gD6 (GFacts rt σ0 m0 14 rO3 [(g' 52, 120)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB15 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gB15 = true := by decide
  have hun : (rO2.recs.all fun q => untouched wGB15.S0 0 q.1 q.2) = true := gB15_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm gB15_within (fun h => cutG_lim hA (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h11 : (gB15.regions g)[11]? = some (g 48, 8 * 1) := rfl
  have h12 : (gB15.regions g)[12]? = some (g 49, 544) := rfl
  obtain ⟨h48, h48a⟩ := hA.p.2 (g 48, 8) (by simp)
  have hform := inline_form hA hm hb0 (o := 200) (by omega) (rk := 11) (rl := 12) (n := 1) h11 h12 (by decide)
    h48 h48a (ks := [.var 35]) rfl gB15_inline gB15_len
  have hks : ([Sym.var 35].map fun s => (s.eval (gB15.envAt k g st.data)).toNat) = [4] := by
    show [(g 35).toNat] = [4]
    rw [show g 35 = 4 from hA.p.1.2.1.2 4 (by omega)]
    rfl
  rw [hks, col_term] at hform
  have hfb : formBlocks (some (Node.mk (g 49) [(⟨1, g 48⟩, [4], eNew 1 0 0)] [])) =
      [(g 49, 544), (g 48, 8 * 1)] := Term.leaf_blocks _ _ (by decide) _
  have hF2 : GFacts rt σ0 m0 14 rO3 [(g 52, 120)] g st1.data := GFacts.addForm hF (by
    rw [hfb]
    exact (List.reverse_perm _).symm) (by rw [off]; exact hform)
  exact g_drop (B := gD6) (p := 11) hpre hS hA0 (by decide) rfl (by decide) rfl rfl rfl rfl (by decide) hA hA.p
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gB15_edge gB15_cov hF2

/-! ## The first `constant(E::ZERO)`, inline -/

/-- **`malloc(544)`**, from `gD6` to `gM16`: the constant's leaf null or a new block. -/
theorem gD6_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gD6 (GFacts rt σ0 m0 14 rO3 [(g 52, 120)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM16 (GMal rt σ0 m0 14 rO3 [(g' 52, 120)] 49 544) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGD6 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gD6_regs
  have hA0 : Std0 gD6 = true := by decide
  have hun : (rO3.recs.all fun q => untouched wGD6.S0 0 q.1 q.2) = true := gD6_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gD6_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM16) (padF := fun g => [(g 52, 120)])
    hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gD6_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM16` to `gB16`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem gM16_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM16 (GMal rt σ0 m0 14 rO3 [(g 52, 120)] 49 544) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB16
        (GFacts rt σ0 m0 14 rO3 [(g' 52, 120), (g' 49, 544)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM16 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM16) (B := gB16) (n := 14) (r := rO3) (pad := [(g 52, 120)]) (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rO3 [(g 52, 120)] 49 544 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM16_edge gM16_within
  rw [show gOf [] (gM16.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

/-- **`constant(E::ZERO)` a record**, from `gB16` to `gD7`: the leaf writes the form at the frame's 408, and the edge
drops region 11. -/
theorem gB16_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gB16 (GFacts rt σ0 m0 14 rO3 [(g 52, 120), (g 49, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gD7 (GFacts rt σ0 m0 14 rO4 [(g' 52, 120)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGB16 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hA0 : Std0 gB16 = true := by decide
  have hun : (rO3.recs.all fun q => untouched wGB16.S0 0 q.1 q.2) = true := gB16_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm gB16_within (fun h => cutG_lim hA (by decide) h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have h11 : (gB16.regions g)[11]? = some (g 49, 544) := rfl
  have hform := inline_const hA hm hb0 (o := 408) (by omega) h11 gB16_inline gB16_len
  have hF2 : GFacts rt σ0 m0 14 rO4 [(g 52, 120)] g st1.data := GFacts.addForm hF (by
    rw [constNode_blocks]
    exact List.Perm.swap _ _ []) (by rw [off]; exact hform)
  exact g_drop (B := gD7) (p := 11) hpre hS hA0 (by decide) rfl (by decide) rfl rfl rfl rfl (by decide) hA hA.p
    (cutG_born (by simp) (by simp [blksAt])) hm hpc gB16_edge gB16_cov hF2

/-! ## The second constant's leaf -/

/-- **`malloc(544)`**, from `gD7` to `gM17`: the second constant's leaf null or a new block. -/
theorem gD7_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPre rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 gD7 (GFacts rt σ0 m0 14 rO4 [(g 52, 120)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtT k S σ0 m0 gM17 (GMal rt σ0 m0 14 rO4 [(g' 52, 120)] 49 544) g' st') st := by
  have hS : 2064 ≤ S := by omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGD7 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := gD7_regs
  have hA0 : Std0 gD7 = true := by decide
  have hun : (rO4.recs.all fun q => untouched wGD7.S0 0 q.1 q.2) = true := gD7_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm (callOk2_within gD7_call) (fun h => cutG_lim hA (by decide) h) hun
    (by decide)
  refine Eventually.mono (g_malloc (B := gM17) (padF := fun g => [(g 52, 120)])
    hmal hSr hpre hA0 (by decide) rfl rfl
    rfl rfl rfl (by decide) hA hm hpc hF (fun s _ => cutG_born (by simp) (by simp [blksAt])) gD7_call (by decide)
    hr1 hr2 (by omega) (by decide) (by decide)
    (fun _ j' h => by rcases h with rfl | rfl | rfl | ⟨h1, h2⟩ <;> [rfl; rfl; rfl; (interval_cases j' <;> rfl)])
    (fun _ => rfl) (fun _ => rfl) (Q := fun _ => True) fun _ => trivial) fun _ ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩

/-- **The block**, from `gM17` to `gB17`: a null block stops at `handle_alloc_error`; a block is region 11. -/
theorem gM17_step (hp : Placed code k) (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 gM17 (GMal rt σ0 m0 14 rO4 [(g 52, 120)] 49 544) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gB17
        (GFacts rt σ0 m0 14 rO4 [(g' 52, 120), (g' 49, 544)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGM17 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 49 ≠ 0 := fun h0 => by
    have := (zero_test (.var 49) hc.1).mpr h0
    cases this
  have h := g_blk (A := gM17) (B := gB17) (n := 14) (r := rO4) (pad := [(g 52, 120)]) (j := 49) (sz := 544) hpre hS
    (by decide) (by decide) rfl rfl (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide)
    (hA.reP (P' := fun g' d => GMal rt σ0 m0 14 rO4 [(g 52, 120)] 49 544 g' d ∧ True) ⟨hA.p, trivial⟩) hnz
    (fun s _ => cutG_born (by simp) (by simp [blksAt])) hm hpc gM17_edge gM17_within
  rw [show gOf [] (gM17.envAt k g st.data) = g from funext fun _ => rfl] at h
  exact h.reP h.p.1

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
