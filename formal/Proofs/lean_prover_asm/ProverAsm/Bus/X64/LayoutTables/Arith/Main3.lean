module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Main2
public import ProverAsm.Bus.X64.LayoutTables.Arith.Ops
public import ProverAsm.Bus.X64.LayoutTables.Arith.W4

/-!
# `flushes_arith`: the operands and `bytecode`

From `c5`: the operands' buffer from `malloc(120)` (`c5_step`, `p3_step`); `col(o_a, 0)`, `col(o_b, 0)` and
`col(o_c, 0)` built inline, each a key's buffer from `malloc(8)`, a leaf from `malloc(544)` and the form a record at
the frame's 120, 40 and 144 (`n3_step` to `n9_step`); the first `constant(E::ZERO)`'s leaf and the form a record at
the frame's 216 (`o3_step` to `n10_step`); the second constant's leaf, built into the buffer with the four forms
copied, the operands a vector at the frame's 560 (`o4_step` to `n11_step`); `bytecode` (`d11_step`), at `c6`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs col_term constNode_blocks inline_const usize_has formWr)
open ProverX64V3Clmul.Verifier.LayoutFlushesArith

set_option Elab.async false

@[expose] public section

/-- The columns' indices. -/
abbrev cOa : Nat := colsAll.getD 2 0
abbrev cOb : Nat := colsAll.getD 3 0
abbrev cOc : Nat := colsAll.getD 4 0
abbrev cBc : Nat := colsAll.getD 8 0

/-- `bytecode`'s operands. -/
abbrev opsA : List FormRs := [col cOa 0, col cOb 0, col cOc 0, constant 0, constant 0]

/-- The records with the operands' first forms. -/
abbrev rO1 : GRecs := { rC5 with fs := [(120, col cOa 0)] }
abbrev rO2 : GRecs := { rC5 with fs := [(120, col cOa 0), (40, col cOb 0)] }
abbrev rO3 : GRecs := { rC5 with fs := [(120, col cOa 0), (40, col cOb 0), (144, col cOc 0)] }
abbrev rO4 : GRecs := { rC5 with fs := [(120, col cOa 0), (40, col cOb 0), (144, col cOc 0), (216, constant 0)] }

/-- The records at `d11`: the operands a vector at the frame's 560. -/
abbrev rV : GRecs := { rC5 with vs := [(560, opsA)], hz := [560] }

/-- The `Flushes` after `bytecode`, `op` the opcode. -/
abbrev flB (op : Nat) : FlushesRs := flS.bytecode cPc cBc op opsA

/-- The records at `c6`. -/
abbrev rC6 (op : Nat) : GRecs := { rA with fl := some (flB op) }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {mul : Bool} {m0 : MachineData}

/-! ## The buffer -/

/-- **`malloc(120)`**, from `c5` to `p3`: the operands' buffer null or a new block. -/
theorem c5_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 c5 (Held rt σ0 m0 688 (GA 15) rC5 []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 p3 (HMal rt σ0 m0 688 (GA 15) rC5 [] 52 120) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wC5 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := c5_regs
  exact a_mal (padF := fun _ => []) (A := c5) (B := p3) (σs := []) (j := 52) hmal hSr h (by decide) (p := 9)
    (by decide) rfl rfl hA (fun _ _ => blkIn_short (by decide) (by decide)) hm hpc c5_call (by decide) (by decide)
    hr1 hr2 (by decide) (by decide) c5_writes (by decide) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The buffer**, from `p3` to `n3`: a null block stops at `handle_alloc_error`; a block is region 9. -/
theorem p3_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 p3 (HMal rt σ0 m0 688 (GA 15) rC5 [] 52 120) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 n3
      (Held rt σ0 m0 688 (GA 15) rC5 [(g' 52, 120)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wP3 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 52 ≠ 0 := fun h0 => by
    have := (zero_test (.var 52) hc.1).mpr h0
    cases this
  exact held_blk (A := p3) (B := n3) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz (blkIn_short (by decide) (by decide)) hm hpc p3_edge p3_within
    (by decide) (fun q hq => nomatch hq)

/-! ## `col(o_a, 0)`, inline -/

/-- **`malloc(8)` for `col(o_a, 0)`'s key's buffer**, from `n3` to `p4`. -/
theorem n3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 n3 (Held rt σ0 m0 688 (GA 15) rC5 [(g 52, 120)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 p4
      (fun g d => HMal rt σ0 m0 688 (GA 15) rC5 [(g 52, 120)] 50 8 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wN3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := n3_regs
  exact a_mal (padF := fun g => [(g 52, 120)]) (A := n3) (B := p4) (σs := []) (j := 50) hmal hSr h (by decide)
    (by decide) rfl rfl hA (fun _ hL => mk_blkIn (bl := [(52, 120)]) rfl (by decide) (by decide) hL) hm hpc n3_call
    (by decide) (by decide) hr1 hr2 (by decide) (by decide) n3_writes (by decide) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `p4` to `n4`: a null block stops at `handle_alloc_error`. -/
theorem p4_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 p4 (HMal rt σ0 m0 688 (GA 15) rC5 [(g 52, 120)] 50 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 n4
      (Held rt σ0 m0 688 (GA 15) rC5 [(g' 52, 120), (g' 50, 8)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wP4 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := p4) (B := n4) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(52, 120)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc p4_edge p4_within (by decide)
    (fun q hq => nomatch hq)

/-- **The key and `malloc(544)` for `col(o_a, 0)`'s leaf**, from `n4` to `p5`. -/
theorem n4_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 n4 (Held rt σ0 m0 688 (GA 15) rC5 [(g 52, 120), (g 50, 8)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 p5
      (fun g d => HMal rt σ0 m0 688 (GA 15) rC5 [(g 52, 120), (g 50, 8)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wN4 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := n4_regs
  exact a_mal (padF := fun g => [(g 52, 120), (g 50, 8)]) (A := n4) (B := p5) (σs := []) (j := 51) hmal hSr h
      (by decide)
    (by decide) rfl rfl hA (fun _ hL => mk_blkIn (bl := [(52, 120), (50, 8)]) rfl (by decide)
        (by decide) hL) hm hpc n4_call
    (by decide) (by decide) hr1 hr2 (by decide) (by decide) n4_writes (by decide) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `p5` to `n5`: a null block stops at `handle_alloc_error`. -/
theorem p5_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 p5 (HMal rt σ0 m0 688 (GA 15) rC5 [(g 52, 120), (g 50, 8)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 n5
      (Held rt σ0 m0 688 (GA 15) rC5 [(g' 52, 120), (g' 50, 8), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wP5 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := p5) (B := n5) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(52, 120), (50, 8)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc p5_edge p5_within
        (by decide)
    (fun q hq => nomatch hq)

/-- **`col(o_a, 0)` a record**, from `n5` to `o1`: the leaf writes the form at the frame's 120, the edge drops
regions 10 and 11. -/
theorem n5_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtA k S σ0 m0 n5 (Held rt σ0 m0 688 (GA 15) rC5 [(g 52, 120), (g 50, 8), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 o1 (Held rt σ0 m0 688 (GA 15) rO1 [(g' 52, 120)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wN5 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hks : ([Sym.var 33].map fun s => (s.eval (n5.envAt k g st.data)).toNat) = [colsAll.getD 2 0] := by
    show [(g 33).toNat] = _
    rw [hA.p.2.1 2 (by omega)]
    decide
  have := a_inline (A := n5) (B := o1) (pad0 := [(g 52, 120)]) h hS (by decide) (p := 10) (by decide) rfl rfl hA
    (mk_blkIn (bl := [(52, 120), (50, 8), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc
    n5_edge n5_within (by decide) (by decide) n5_writes (by decide) (o := 120) (rk := 10) (rl := 11) (n := 1)
    (by omega) rfl rfl (by decide) (by decide) (by simp) (ks := [.var 33]) rfl n5_inline n5_len
    (List.reverse_perm _).symm
  rw [hks, col_term] at this
  exact this

/-! ## `col(o_b, 0)`, inline -/

/-- **`malloc(8)` for `col(o_b, 0)`'s key's buffer**, from `o1` to `p6`. -/
theorem o1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 o1 (Held rt σ0 m0 688 (GA 15) rO1 [(g 52, 120)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 p6
      (fun g d => HMal rt σ0 m0 688 (GA 15) rO1 [(g 52, 120)] 50 8 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wO1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := o1_regs
  exact a_mal (padF := fun g => [(g 52, 120)]) (A := o1) (B := p6) (σs := []) (j := 50) hmal hSr h (by decide)
    (by decide) rfl rfl hA (fun _ hL => mk_blkIn (bl := [(52, 120)]) rfl (by decide) (by decide) hL) hm hpc o1_call
    (by decide) (by decide) hr1 hr2 (by decide) (by decide) o1_writes (by decide) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `p6` to `n6`: a null block stops at `handle_alloc_error`. -/
theorem p6_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 p6 (HMal rt σ0 m0 688 (GA 15) rO1 [(g 52, 120)] 50 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 n6
      (Held rt σ0 m0 688 (GA 15) rO1 [(g' 52, 120), (g' 50, 8)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wP6 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := p6) (B := n6) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(52, 120)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc p6_edge p6_within (by decide)
    (fun q hq => nomatch hq)

/-- **The key and `malloc(544)` for `col(o_b, 0)`'s leaf**, from `n6` to `p7`. -/
theorem n6_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 n6 (Held rt σ0 m0 688 (GA 15) rO1 [(g 52, 120), (g 50, 8)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 p7
      (fun g d => HMal rt σ0 m0 688 (GA 15) rO1 [(g 52, 120), (g 50, 8)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wN6 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := n6_regs
  exact a_mal (padF := fun g => [(g 52, 120), (g 50, 8)]) (A := n6) (B := p7) (σs := []) (j := 51) hmal hSr h
      (by decide)
    (by decide) rfl rfl hA (fun _ hL => mk_blkIn (bl := [(52, 120), (50, 8)]) rfl (by decide)
        (by decide) hL) hm hpc n6_call
    (by decide) (by decide) hr1 hr2 (by decide) (by decide) n6_writes (by decide) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `p7` to `n7`: a null block stops at `handle_alloc_error`. -/
theorem p7_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 p7 (HMal rt σ0 m0 688 (GA 15) rO1 [(g 52, 120), (g 50, 8)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 n7
      (Held rt σ0 m0 688 (GA 15) rO1 [(g' 52, 120), (g' 50, 8), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wP7 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := p7) (B := n7) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(52, 120), (50, 8)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc p7_edge p7_within
        (by decide)
    (fun q hq => nomatch hq)

/-- **`col(o_b, 0)` a record**, from `n7` to `o2`: the leaf writes the form at the frame's 40, the edge drops
regions 10 and 11. -/
theorem n7_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtA k S σ0 m0 n7 (Held rt σ0 m0 688 (GA 15) rO1 [(g 52, 120), (g 50, 8), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 o2 (Held rt σ0 m0 688 (GA 15) rO2 [(g' 52, 120)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wN7 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hks : ([Sym.var 34].map fun s => (s.eval (n7.envAt k g st.data)).toNat) = [colsAll.getD 3 0] := by
    show [(g 34).toNat] = _
    rw [hA.p.2.1 3 (by omega)]
    decide
  have := a_inline (A := n7) (B := o2) (pad0 := [(g 52, 120)]) h hS (by decide) (p := 10) (by decide) rfl rfl hA
    (mk_blkIn (bl := [(52, 120), (50, 8), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc
    n7_edge n7_within (by decide) (by decide) n7_writes (by decide) (o := 40) (rk := 10) (rl := 11) (n := 1)
    (by omega) rfl rfl (by decide) (by decide) (by simp) (ks := [.var 34]) rfl n7_inline n7_len
    (List.reverse_perm _).symm
  rw [hks, col_term] at this
  exact this

/-! ## `col(o_c, 0)`, inline -/

/-- **`malloc(8)` for `col(o_c, 0)`'s key's buffer**, from `o2` to `p8`. -/
theorem o2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 o2 (Held rt σ0 m0 688 (GA 15) rO2 [(g 52, 120)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 p8
      (fun g d => HMal rt σ0 m0 688 (GA 15) rO2 [(g 52, 120)] 50 8 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wO2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := o2_regs
  exact a_mal (padF := fun g => [(g 52, 120)]) (A := o2) (B := p8) (σs := []) (j := 50) hmal hSr h (by decide)
    (by decide) rfl rfl hA (fun _ hL => mk_blkIn (bl := [(52, 120)]) rfl (by decide) (by decide) hL) hm hpc o2_call
    (by decide) (by decide) hr1 hr2 (by decide) (by decide) o2_writes (by decide) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `p8` to `n8`: a null block stops at `handle_alloc_error`. -/
theorem p8_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 p8 (HMal rt σ0 m0 688 (GA 15) rO2 [(g 52, 120)] 50 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 n8
      (Held rt σ0 m0 688 (GA 15) rO2 [(g' 52, 120), (g' 50, 8)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wP8 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := p8) (B := n8) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(52, 120)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc p8_edge p8_within (by decide)
    (fun q hq => nomatch hq)

/-- **The key and `malloc(544)` for `col(o_c, 0)`'s leaf**, from `n8` to `p9`. -/
theorem n8_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 n8 (Held rt σ0 m0 688 (GA 15) rO2 [(g 52, 120), (g 50, 8)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 p9
      (fun g d => HMal rt σ0 m0 688 (GA 15) rO2 [(g 52, 120), (g 50, 8)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wN8 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := n8_regs
  exact a_mal (padF := fun g => [(g 52, 120), (g 50, 8)]) (A := n8) (B := p9) (σs := []) (j := 51) hmal hSr h
      (by decide)
    (by decide) rfl rfl hA (fun _ hL => mk_blkIn (bl := [(52, 120), (50, 8)]) rfl (by decide)
        (by decide) hL) hm hpc n8_call
    (by decide) (by decide) hr1 hr2 (by decide) (by decide) n8_writes (by decide) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `p9` to `n9`: a null block stops at `handle_alloc_error`. -/
theorem p9_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 p9 (HMal rt σ0 m0 688 (GA 15) rO2 [(g 52, 120), (g 50, 8)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 n9
      (Held rt σ0 m0 688 (GA 15) rO2 [(g' 52, 120), (g' 50, 8), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wP9 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := p9) (B := n9) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(52, 120), (50, 8)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc p9_edge p9_within
        (by decide)
    (fun q hq => nomatch hq)

/-- **`col(o_c, 0)` a record**, from `n9` to `o3`: the leaf writes the form at the frame's 144, the edge drops
regions 10 and 11. -/
theorem n9_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtA k S σ0 m0 n9 (Held rt σ0 m0 688 (GA 15) rO2 [(g 52, 120), (g 50, 8), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 o3 (Held rt σ0 m0 688 (GA 15) rO3 [(g' 52, 120)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wN9 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hks : ([Sym.var 35].map fun s => (s.eval (n9.envAt k g st.data)).toNat) = [colsAll.getD 4 0] := by
    show [(g 35).toNat] = _
    rw [hA.p.2.1 4 (by omega)]
    decide
  have := a_inline (A := n9) (B := o3) (pad0 := [(g 52, 120)]) h hS (by decide) (p := 10) (by decide) rfl rfl hA
    (mk_blkIn (bl := [(52, 120), (50, 8), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc
    n9_edge n9_within (by decide) (by decide) n9_writes (by decide) (o := 144) (rk := 10) (rl := 11) (n := 1)
    (by omega) rfl rfl (by decide) (by decide) (by simp) (ks := [.var 35]) rfl n9_inline n9_len
    (List.reverse_perm _).symm
  rw [hks, col_term] at this
  exact this

/-! ## The first `constant(E::ZERO)`, inline -/

/-- **`malloc(544)` for the first constant's leaf**, from `o3` to `p10`. -/
theorem o3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 o3 (Held rt σ0 m0 688 (GA 15) rO3 [(g 52, 120)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 p10
      (fun g d => HMal rt σ0 m0 688 (GA 15) rO3 [(g 52, 120)] 53 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wO3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := o3_regs
  exact a_mal (padF := fun g => [(g 52, 120)]) (A := o3) (B := p10) (σs := []) (j := 53) hmal hSr h (by decide)
    (by decide) rfl rfl hA (fun _ hL => mk_blkIn (bl := [(52, 120)]) rfl (by decide) (by decide) hL) hm hpc o3_call
    (by decide) (by decide) hr1 hr2 (by decide) (by decide) o3_writes (by decide) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `p10` to `n10`: a null block stops at `handle_alloc_error`. -/
theorem p10_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 p10 (HMal rt σ0 m0 688 (GA 15) rO3 [(g 52, 120)] 53 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 n10
      (Held rt σ0 m0 688 (GA 15) rO3 [(g' 52, 120), (g' 53, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wP10 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 53 ≠ 0 := fun h0 => by
    have := (zero_test (.var 53) hc.1).mpr h0
    cases this
  exact held_blk (A := p10) (B := n10) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(52, 120)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc p10_edge p10_within (by decide)
    (lcpi_ok h hA (by decide) (by decide))

/-- **`constant(E::ZERO)` a record**, from `n10` to `o4`: the leaf writes the form at the frame's 216, the edge drops
region 10. -/
theorem n10_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtA k S σ0 m0 n10 (Held rt σ0 m0 688 (GA 15) rO3 [(g 52, 120), (g 53, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 o4 (Held rt σ0 m0 688 (GA 15) rO4 [(g' 52, 120)]) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wN10 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  exact a_const (A := n10) (B := o4) (pad0 := [(g 52, 120)]) h hS (by decide) (p := 10) (by decide) rfl rfl hA
    (mk_blkIn (bl := [(52, 120), (53, 544)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc n10_edge
    n10_within (by decide) (by decide) n10_writes (by decide) (o := 216) (rl := 10) (by omega) rfl n10_inline
    n10_len (List.Perm.swap _ _ [])

/-! ## The second constant, the operands' vector -/

/-- **`malloc(544)`** for the second constant's leaf, from `o4` to `p11`. -/
theorem o4_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 o4 (Held rt σ0 m0 688 (GA 15) rO4 [(g 52, 120)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 p11
      (fun g d => HMal rt σ0 m0 688 (GA 15) rO4 [(g 52, 120)] 54 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wO4 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := o4_regs
  exact a_mal (padF := fun g => [(g 52, 120)]) (A := o4) (B := p11) (σs := []) (j := 54) hmal hSr h (by decide)
    (by decide) rfl rfl hA (fun _ hL => mk_blkIn (bl := [(52, 120)]) rfl (by decide) (by decide) hL) hm hpc o4_call
    (by decide) (by decide) hr1 hr2 (by decide) (by decide) o4_writes (by decide) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `p11` to `n11`: a null block stops at `handle_alloc_error`. -/
theorem p11_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 p11 (HMal rt σ0 m0 688 (GA 15) rO4 [(g 52, 120)] 54 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 n11
      (Held rt σ0 m0 688 (GA 15) rO4 [(g' 52, 120), (g' 54, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wP11 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 54 ≠ 0 := fun h0 => by
    have := (zero_test (.var 54) hc.1).mpr h0
    cases this
  exact held_blk (A := p11) (B := n11) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(52, 120)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc p11_edge p11_within (by decide)
    (lcpi_ok h hA (by decide) (by decide))

/-- **The operands a record**, from `n11` to `d11`: the second constant in the buffer at 96, the four forms copied
into it, the header at the frame's 560 (`Held.opsVec`); the edge drops regions 9 and 10. -/
theorem n11_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtA k S σ0 m0 n11 (Held rt σ0 m0 688 (GA 15) rO4 [(g 52, 120), (g 54, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 d11 (Held rt σ0 m0 688 (GA 15) rV []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wN11 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hC := ctx h hS
  have hstd := (std_cut h hC hA (by decide)).regsOk
  have hbl : BlkIn 9 n11 g [(g 52, 120), (g 54, 544)] :=
    mk_blkIn (bl := [(52, 120), (54, 544)]) rfl (by decide) (by decide) fun x hx => hx
  have h9 : (n11.regions g)[9]? = some (g 52, 120) := rfl
  have h10 : (n11.regions g)[10]? = some (g 54, 544) := rfl
  have hw := List.all_eq_true.mp n11_words
  -- the second constant, the buffer's fifth form
  have hc5 := inline_const hA hm h9 (o := 96) (by omega) h10
    (List.all_eq_true.mpr fun w hw' => hw w (List.mem_append_left _ hw')) n11_len
  have h104 := usize_has hA hm (hw ⟨9, 104, 8, .lit 0⟩ (by simp [formWr])) h9 (by show 104 + 8 ≤ 120; omega)
  have hF2 : Held rt σ0 m0 688 (GA 15) rV [] g st1.data := Held.opsVec (r0 := rC5) (fs0 := []) (ops := rO4.fs)
    (fl := constant 0) hC hA hA.p hstd hbl hm n11_within (by decide) n11_writes (by decide)
    (rb := 9) h9 (padK := []) (by rw [constNode_blocks]; exact List.Perm.refl _) (fun _ h => nomatch h) hc5 h104
    n11_copies n11_known (by decide) (oV := 560) (by omega)
    (List.all_eq_true.mpr fun w hw' => hw w (List.mem_append_right _ hw')) (by decide) (by decide)
  obtain ⟨-, -, -, σ, s, -, -, hnb, -⟩ := hA.p
  exact held_edge (B := d11) (p := 9) (by decide) rfl hA hnb (blkIn_mono hbl fun x hx => List.mem_append_left _ hx)
    hm hpc n11_edge (by decide) (fun q hq => nomatch hq) hF2

/-! ## `bytecode` -/

/-- **`bytecode(pc, cnt_bc, opcode, operands)`**, from `d11` to `c6`: the `Flushes` its second row, the operands
freed (`a_bytecode`). -/
theorem d11_step (hp : Placed code k) (hbc : BytecodeSpec rt Sr) (hSr : bytecodeStack Sr 0 + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 d11 (Held rt σ0 m0 688 (GA 15) rV []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 c6
      (Held rt σ0 m0 688 (GA 15) (rC6 (reg m0 .rsi).toNat) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wD11 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := d11_regs
  have hrsi : (reg st1.data .rsi).toNat = cPc := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3]
    show (g 31).toNat = _
    rw [hA.p.2.1 0 (by omega)]
    decide
  have hrdx : (reg st1.data .rdx).toNat = cBc := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    show (g 39).toNat = _
    rw [hA.p.2.1 8 (by omega)]
    decide
  have hrcx : (reg st1.data .rcx).toNat = (reg m0 .rsi).toNat := by
    rw [show reg st1.data .rcx = _ from hm.regs .rcx _ hr5]
    show (g 4).toNat = _
    rw [show g 4 = _ from hA.fixed.regs .rsi]
  exact a_bytecode (r0 := rC5) (oV := 560) hbc hSr h (A := d11) (B := c6) (by decide) (by decide) (p := 9)
    (by decide) rfl rfl rfl rfl hA (blkIn_short (by decide) (by decide)) hm hpc (by decide) (by decide) d11_call
    (by decide) (by decide) (by decide) hr1 hr2 hr6 hrsi hrdx hrcx d11_writes (by decide)
    (by simp [col, constant, FormRs.term]) (by simp) (by decide) (by decide)
    fun d2 => hA.p.2.1.gC fun i hi => ⟨by simp [exOf], rfl⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Arith
