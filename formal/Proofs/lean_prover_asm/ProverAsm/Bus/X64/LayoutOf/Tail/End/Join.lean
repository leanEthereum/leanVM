module

public import ProverAsm.Bus.X64.LayoutOf.Tail.End.Run
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegF.Main
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegG.Main
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.Main
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegI.Main
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegJ
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegC3
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegE6
public import ProverAsm.Bus.X64.LayoutOf.Body.SegBEnd
import ProverAsm.Heavy

/-!
# `layout_of` meets its contract

`layoutOf_run` joins the parts of the code in order: the heights (`heights_run`), the framework's blocks (`frame_run`),
the tuples of the tables (305 to 416), the loop over the tables (`tables_run`), the columns' sizes (`sizes_all`), the
stack (`SegF` to `SegJ`) and the end (`end_run`). `CalL` has the callees' contracts.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.End

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Model.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Ctx heightsOf bxF heights_run frame_run GrowTo BcTo Taus)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Tail.Filter (segF)
open ProverAsm.Bus.X64.LayoutOf.Tail.Pairs (StackTo segG)
open ProverAsm.Bus.X64.LayoutOf.Tail.Tree (segH)
open ProverAsm.Bus.X64.LayoutOf.Tail.Search (segI)
open ProverAsm.Runtime.X64.ReserveVerifier (ReserveAllocSpec)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The contracts of the code's callees**, for `Sc` bytes of stack. -/
structure CalL [Host] (Stp : MachineState → Prop) (rt : Runtime) (Sc : Nat) : Prop extends CalD Stp rt Sc where
  grow : GrowTo Stp rt Sc
  bc : BcTo Stp rt Sc
  tab : TabTo Stp rt Sc
  from_ : FromTo Stp rt Sc
  dropT : DropTableTo Stp rt Sc
  resV : ReserveAllocSpec rt Sc 8
  stk : StackTo Stp rt Sc
  sort : SortedTo Stp rt Sc
  cpy : MemcpySpec Sc
  mov : MemmoveSpec Sc
  dropM : DropMapTo Stp rt Sc
  cal : CallocSpec rt Sc
  dropTs : DropTablesTo Stp rt Sc

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k lb lm : Nat} {σ0 : RtState} {rows : Vector Nat 6}
  {m0 : MachineData}

/-- The heights are at most 30. -/
theorem kaT_le (h : ∀ i (h : i < 6), rows[i] ≤ 2 ^ 30) (i : Nat) : kaT rows i ≤ 30 := by
  have h1 := (tableLogHeightsRs_facts (rows := rows.toList) (by simp) fun r hr ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    simpa using h j (by simpa using hj)).2
  unfold kaT heightsOf
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < (tableLogHeightsRs rows.toList).length
  · rw [List.getElem?_eq_getElem hi]
    exact h1 _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (Nat.not_lt.mp hi)]
    exact Nat.zero_le _

theorem kapL_ok (h : ∀ i (h : i < 6), rows[i] ≤ 2 ^ 30) (hb : lb ≤ 31) (hm : lm ≤ 32) : KapOk (kapL rows lb lm) :=
  columnKappasRs_facts (by omega) (by omega) (tableLogHeightsRs_facts (rows := rows.toList) (by simp) fun r hr ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    simpa using h j (by simpa using hj)).2

/-- **The entry's facts.** -/
theorem tailEnv_of (hp : Placed code k) (hS : Sc + 912 ≤ S) (hst : ∀ st, AllocStop st → Stp st)
    (h : LayoutOfFormatPre rt S σ0 lb lm rows m0) : TailEnv Stp rt S Sc σ0 m0 k := by
  have C : Ctx rt S σ0 lb lm rows m0 := ⟨h.1, by show 912 ≤ S; omega⟩
  exact ⟨hp, C.ok, ctx_obj C, hS, h.1.1.2.2.2.2.2.2.2.2.2.2, h.1.2, h.2, hst⟩

/-- **The whole code of `layout_of`.** -/
theorem layoutOf_run (hp : Placed code k) (hS : Sc + 912 ≤ S) (hst : ∀ st, AllocStop st → Stp st)
    (C : CalL Stp rt Sc) (h : LayoutOfFormatPre rt S σ0 lb lm rows m0) :
    Eventually (step1 Host.exe) (fun st1 ↦ (st1.pc = retOf m0 ∧ rspOf st1.data = rspOf m0 + 8#64 ∧
      LayoutOfPost rt S σ0 lb lm rows m0 st1.data) ∨ Stp st1) ⟨m0, Host.addrOf k⟩ := by
  have hX : Ctx rt S σ0 lb lm rows m0 := ⟨h.1, by show 912 ≤ S; omega⟩
  have e : TailEnv Stp rt S Sc σ0 m0 k := tailEnv_of hp hS hst h
  obtain ⟨-, -, hlb, hlm, hrows, -, b1, b2, b3, -⟩ := h.1.1
  have hkap := kapL_ok (lb := lb) (lm := lm) b3 b1 b2
  refine Eventually.bind (heights_run hp hX C.mal hS) fun st h1 ↦ ?_
  rcases h1 with h1 | ⟨g, h1⟩
  · exact .done _ (.inr (hst _ h1))
  have htau : Taus rows g := by
    obtain ⟨σ, H⟩ := h1.p
    exact (H.box _ fun _ _ ↦ rfl).2
  refine Eventually.bind (frame_run hp hX hst C.mal C.grow C.bc hS h1) fun st h2 ↦ ?_
  rcases h2 with ⟨g, h2⟩ | h2
  swap
  · exact .done _ (.inr h2)
  have htau : Taus rows g := by
    obtain ⟨σ, H⟩ := h2.p
    exact (H.box _ fun _ _ ↦ rfl).taus
  obtain ⟨g1, h3⟩ := join305 e h2
  have hK : Keeps 40 (bxF g) (FwK rows lb lm g) := fwK_keeps
  refine Eventually.bind (step305 e C.tab hK h3) fun st h4 ↦ ?_
  rcases h4 with ⟨hT, B, g2, h4⟩ | h4
  swap
  · exact .done _ (.inr h4)
  refine Eventually.bind (step331 e C.mal hK h4) fun st h5 ↦ ?_
  rcases h5 with ⟨g3, h5⟩ | h5
  swap
  · exact .done _ (.inr h5)
  refine Eventually.bind (loop_step e C.from_ hK 5 0 _ g3 st rfl h5) fun st h6 ↦ ?_
  rcases h6 with ⟨hp', g4, h6⟩ | h6
  swap
  · exact .done _ (.inr h6)
  refine Eventually.bind (step398 e C.dropT C.free hK h6 rfl) fun st h7 ↦ ?_
  rcases h7 with ⟨g5, h7⟩ | h7
  swap
  · exact .done _ (.inr h7)
  refine Eventually.bind (tables_run e C.toCalD hrows htau h7) fun st h8 ↦ ?_
  rcases h8 with ⟨hP, hQ, hC, g6, h8⟩ | h8
  swap
  · exact .done _ (.inr h8)
  have hN : Keeps 42 (hP ++ hQ ++ hC ++ [(g 42, 48)]) (EndP rows lb lm g hP hQ hC) := endP_keeps
  refine Eventually.bind (sizes_all e ⟨C.mal, C.cal, C.resV, C.cpy, C.free, C.tab, C.dropTs⟩ hN
    (fun g' d hd i hi ↦ ?_) (fun i _ ↦ kaT_le b3 i) hlm hlb h8) fun st h9 ↦ ?_
  · rw [hd.1.2 i hi]
    exact htau i hi
  rcases h9 with ⟨g7, h9⟩ | h9
  swap
  · exact .done _ (.inr h9)
  refine Eventually.bind (segF e C.mal C.resV _ _ _ hkap hN g7 st h9) fun st h10 ↦ ?_
  rcases h10 with ⟨g8, h10⟩ | h10
  swap
  · exact .done _ (.inr h10)
  refine Eventually.bind (segG e C.stk C.mal C.free C.sort _ _ _ hkap hN g8 st h10) fun st h11 ↦ ?_
  rcases h11 with ⟨g9, h11⟩ | h11
  swap
  · exact .done _ (.inr h11)
  refine Eventually.bind (segH e C.mal C.free C.cpy C.mov _ _ _ hkap hN g9 st h11) fun st h12 ↦ ?_
  rcases h12 with ⟨g10, h12⟩ | h12
  swap
  · exact .done _ (.inr h12)
  refine Eventually.bind (segI e C.mal _ _ _ hkap hN g10 st h12) fun st h13 ↦ ?_
  rcases h13 with ⟨g11, h13⟩ | h13
  swap
  · exact .done _ (.inr h13)
  refine Eventually.bind (segJ e C.dropM C.free _ _ _ hkap hN g11 st h13) fun st h14 ↦ ?_
  rcases h14 with ⟨g12, h14⟩ | h14
  swap
  · exact .done _ (.inr h14)
  exact end_run e C.free hrows htau hkap h14

/-- **`layout_of` meets `LayoutOfFormatSpec`**, from the contracts of its callees. -/
theorem layoutOf_format (hp : Placed code k) (hS : Sc + 912 ≤ S) (C : CalL AtStop rt Sc) :
    LayoutOfFormatSpec rt S := by
  intro σ logBc logMem rows m hpre
  rw [show Kraken.label! layoutOfLabel = Host.addrOf (k + 0) from hp.label (by decide +kernel), Nat.add_zero]
  exact layoutOf_run hp hS (fun _ ↦ AllocStop.atStop) C hpre

end

#guard_axioms layoutOf_format

end ProverAsm.Bus.X64.LayoutOf.Tail.End
