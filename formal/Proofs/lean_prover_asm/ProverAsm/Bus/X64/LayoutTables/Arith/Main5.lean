module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Main4
public import ProverAsm.Bus.X64.LayoutTables.Arith.Add
public import ProverAsm.Bus.X64.LayoutTables.Arith.W6

/-!
# `flushes_arith`: the branch without `multiply`

From `b0` (`multiply` false), for each lane `i`: `col(va[i], 0)` built inline at the frame's 40 (a key's buffer from
`malloc(8)`, a leaf from `malloc(544)`), `col(vb[i], 0)` at the frame's 144, `<Form as Add>::add` into the frame's
400 (`a_formAdd`), the sum moved (`a_move`) to the frame's 216 or 240; after the third lane the three sums at the
frame's 40, 64 and 88, `memory`'s `values` (`t0`). The offsets of height `0` (`hzB`) are set at `b0`: the forms
`add` reads first and the sums wherever they are moved.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs col_term)
open ProverX64V3Clmul.Verifier.LayoutFlushesArith

set_option Elab.async false

/-- A side condition of a step: `decide` on a closed one, `simp` through the records on one that mentions the
free `op` (the bytecode's opcode in the `Flushes`). -/
local macro "arith_dec" : tactic =>
  `(tactic| first | decide | simp [RecsIn, Tables.GRecs.recs, Tables.GRecs.HzOk])

@[expose] public section

/-- `va[i]`'s and `vb[i]`'s columns. -/
abbrev vA (i : Nat) : Nat := colsAll.getD (9 + i) 0
abbrev vB (i : Nat) : Nat := colsAll.getD (12 + i) 0

/-- The result's lane `i` without `multiply`. -/
abbrev sumL (i : Nat) : FormRs := (col (vA i) 0).add (col (vB i) 0)

/-- The offsets of height `0` in the branch. -/
abbrev hzB : List Nat := [40, 400, 216, 240, 64, 88]

/-- The branch's records: the `Flushes` after the two `memory_cols`, the forms `fs`. -/
abbrev rL (op : Nat) (fs : List (Nat × FormRs)) : GRecs := { rC8 op with fs := fs, hz := hzB }

/-- A sum's terms: at most two. -/
theorem sumL_len (i : Nat) : (sumL i).terms.length ≤ 11 :=
  le_trans (Tables.FormRs.add_length_le _ _) (by simp [col, FormRs.term])

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {mul : Bool} {m0 : MachineData}


/-! ## Lane 0 -/


/-- **`malloc(8)`** for a key's buffer, from `b0` to `q1`. -/
theorem b0_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 b0 (Held rt σ0 m0 688 (GA 15) (rC8 op) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 q1 (HMal rt σ0 m0 688 (GA 15) (rL op []) [] 50 8) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wB0 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := b0_regs
  exact a_mal (padF := fun _ => []) (A := b0) (B := q1) (σs := []) (j := 50) hmal hSr h (by arith_dec) (p := 9)
    (by arith_dec) rfl rfl (hA.reP (hA.p.setHz (by arith_dec)))
        (fun _ _ => blkIn_short (by arith_dec) (by arith_dec)) hm hpc b0_call (by arith_dec) (by arith_dec)
    hr1 hr2 (by arith_dec) (by arith_dec) b0_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `q1` to `k1`: a null block stops at `handle_alloc_error`. -/
theorem q1_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 q1 (HMal rt σ0 m0 688 (GA 15) (rL op []) [] 50 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 k1
      (Held rt σ0 m0 688 (GA 15) (rL op []) [(g' 50, 8)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wQ1 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := q1) (B := k1) hC rfl (by arith_dec) rfl (by arith_dec) (by arith_dec) hA
    ((std_cut h hC hA (by arith_dec)).regsOk) hA.p hnz
    (blkIn_short (by arith_dec) (by arith_dec)) hm hpc q1_edge q1_within (by arith_dec) (fun q hq => nomatch hq)

/-- **The key and `malloc(544)`** for the leaf, from `k1` to `q2`. -/
theorem k1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 k1 (Held rt σ0 m0 688 (GA 15) (rL op []) [(g 50, 8)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 q2
      (fun g d => HMal rt σ0 m0 688 (GA 15) (rL op []) [(g 50, 8)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wK1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := k1_regs
  exact a_mal (padF := fun g => [(g 50, 8)]) (A := k1) (B := q2) (σs := []) (j := 51) hmal hSr h (by arith_dec)
    (by arith_dec) rfl rfl hA (fun _ hL => mk_blkIn (bl := [(50, 8)]) rfl (by arith_dec)
        (by arith_dec) hL) hm hpc k1_call
    (by arith_dec) (by arith_dec) hr1 hr2 (by arith_dec) (by arith_dec) k1_writes (by arith_dec) (fun _ => rfl)
        (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `q2` to `l2`: a null block stops at `handle_alloc_error`. -/
theorem q2_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 q2 (HMal rt σ0 m0 688 (GA 15) (rL op []) [(g 50, 8)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 l2
      (Held rt σ0 m0 688 (GA 15) (rL op []) [(g' 50, 8), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wQ2 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := q2) (B := l2) hC rfl (by arith_dec) rfl (by arith_dec) (by arith_dec) hA
    ((std_cut h hC hA (by arith_dec)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 8)]) rfl (by arith_dec) (by arith_dec) fun x hx => hx) hm hpc q2_edge q2_within
        (by arith_dec) (fun q hq => nomatch hq)

/-- **`col` a record at the frame's 40**, from `l2` to `f1`, the edge dropping regions 9 and 10. -/
theorem l2_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 l2 (Held rt σ0 m0 688 (GA 15) (rL op []) [(g 50, 8), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 f1 (Held rt σ0 m0 688 (GA 15) (rL op [(40, col (vA 0) 0)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wL2 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hks : ([Sym.var 40].map fun s => (s.eval (l2.envAt k g st.data)).toNat) = [colsAll.getD 9 0] := by
    show [(g 40).toNat] = _
    rw [hA.p.2.1 9 (by omega)]
    decide
  have := a_inline (A := l2) (B := f1) (pad0 := []) h hS (by arith_dec) (p := 9) (by arith_dec) rfl rfl hA
    (mk_blkIn (bl := [(50, 8), (51, 544)]) rfl (by arith_dec) (by arith_dec) fun x hx => hx) hm hpc
    l2_edge l2_within (by arith_dec) (by arith_dec) l2_writes (by arith_dec) (o := 40) (rk := 9) (rl := 10) (n := 1)
    (by omega) rfl rfl (by arith_dec) (by arith_dec) (by simp) (ks := [.var 40]) rfl l2_inline l2_len
    (by simpa using List.Perm.swap (g 51, 544) (g 50, 8) [])
  rw [hks, col_term] at this
  exact this

/-- **`malloc(8)`** for a key's buffer, from `f1` to `q3`. -/
theorem f1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 f1 (Held rt σ0 m0 688 (GA 15) (rL op [(40, col (vA 0) 0)]) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 q3 (HMal rt σ0 m0 688 (GA 15) (rL op [(40, col (vA 0) 0)]) [] 50 8) g' st') st :=
          by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wF1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := f1_regs
  exact a_mal (padF := fun _ => []) (A := f1) (B := q3) (σs := []) (j := 50) hmal hSr h (by arith_dec) (p := 9)
    (by arith_dec) rfl rfl hA (fun _ _ => blkIn_short (by arith_dec) (by arith_dec)) hm hpc f1_call (by arith_dec)
        (by arith_dec)
    hr1 hr2 (by arith_dec) (by arith_dec) f1_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `q3` to `k3`: a null block stops at `handle_alloc_error`. -/
theorem q3_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 q3 (HMal rt σ0 m0 688 (GA 15) (rL op [(40, col (vA 0) 0)]) [] 50 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 k3
      (Held rt σ0 m0 688 (GA 15) (rL op [(40, col (vA 0) 0)]) [(g' 50, 8)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wQ3 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := q3) (B := k3) hC rfl (by arith_dec) rfl (by arith_dec) (by arith_dec) hA
    ((std_cut h hC hA (by arith_dec)).regsOk) hA.p hnz
    (blkIn_short (by arith_dec) (by arith_dec)) hm hpc q3_edge q3_within (by arith_dec) (fun q hq => nomatch hq)

/-- **The key and `malloc(544)`** for the leaf, from `k3` to `q4`. -/
theorem k3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 k3 (Held rt σ0 m0 688 (GA 15) (rL op [(40, col (vA 0) 0)]) [(g 50, 8)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 q4
      (fun g d => HMal rt σ0 m0 688 (GA 15) (rL op [(40, col (vA 0) 0)]) [(g 50, 8)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wK3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := k3_regs
  exact a_mal (padF := fun g => [(g 50, 8)]) (A := k3) (B := q4) (σs := []) (j := 51) hmal hSr h (by arith_dec)
    (by arith_dec) rfl rfl hA (fun _ hL => mk_blkIn (bl := [(50, 8)]) rfl (by arith_dec)
        (by arith_dec) hL) hm hpc k3_call
    (by arith_dec) (by arith_dec) hr1 hr2 (by arith_dec) (by arith_dec) k3_writes (by arith_dec) (fun _ => rfl)
        (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `q4` to `l4`: a null block stops at `handle_alloc_error`. -/
theorem q4_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 q4 (HMal rt σ0 m0 688 (GA 15) (rL op [(40, col (vA 0) 0)]) [(g 50, 8)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 l4
      (Held rt σ0 m0 688 (GA 15) (rL op [(40, col (vA 0) 0)]) [(g' 50, 8), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wQ4 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := q4) (B := l4) hC rfl (by arith_dec) rfl (by arith_dec) (by arith_dec) hA
    ((std_cut h hC hA (by arith_dec)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 8)]) rfl (by arith_dec) (by arith_dec) fun x hx => hx) hm hpc q4_edge q4_within
        (by arith_dec) (fun q hq => nomatch hq)

/-- **`col` a record at the frame's 144**, from `l4` to `f2`, the edge dropping regions 9 and 10. -/
theorem l4_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 l4 (Held rt σ0 m0 688 (GA 15) (rL op [(40, col (vA 0) 0)]) [(g 50, 8), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 f2
          (Held rt σ0 m0 688 (GA 15) (rL op [(40, col (vA 0) 0), (144, col (vB 0) 0)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wL4 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hks : ([Sym.var 43].map fun s => (s.eval (l4.envAt k g st.data)).toNat) = [colsAll.getD 12 0] := by
    show [(g 43).toNat] = _
    rw [hA.p.2.1 12 (by omega)]
    decide
  have := a_inline (A := l4) (B := f2) (pad0 := []) h hS (by arith_dec) (p := 9) (by arith_dec) rfl rfl hA
    (mk_blkIn (bl := [(50, 8), (51, 544)]) rfl (by arith_dec) (by arith_dec) fun x hx => hx) hm hpc
    l4_edge l4_within (by arith_dec) (by arith_dec) l4_writes (by arith_dec) (o := 144) (rk := 9) (rl := 10) (n := 1)
    (by omega) rfl rfl (by arith_dec) (by arith_dec) (by simp) (ks := [.var 43]) rfl l4_inline l4_len
    (by simpa using List.Perm.swap (g 51, 544) (g 50, 8) [])
  rw [hks, col_term] at this
  exact this

/-- **`add`**, from `f2` to `s1`: lane 0's sum at the frame's 400. -/
theorem f2_step (hp : Placed code k) (hadd : FormAddSpec rt Sr) (hSr : formAddStack Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 f2 (Held rt σ0 m0 688 (GA 15) (rL op [(40, col (vA 0) 0), (144, col (vB 0) 0)]) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 s1
      (Held rt σ0 m0 688 (GA 15) (rL op [(400, sumL 0)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wF2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := f2_regs
  exact a_formAdd (rk := rL op []) (od := 400) (os := 40) (ox := 144) hadd hSr h (A := f2) (B := s1)
    (by arith_dec) (by arith_dec) (p := 9) (by arith_dec) rfl (by arith_dec) (fun _ h => h) (col_sorted _ _) hA
    (blkIn_short (by arith_dec) (by arith_dec)) hm hpc (by arith_dec) (by arith_dec) f2_call (by arith_dec)
        (by arith_dec)
    (by arith_dec) hr1 hr2 hr3 hr4 f2_writes (by arith_dec) (by arith_dec) (by arith_dec)
        (fun _ => ⟨by arith_dec, sumL_len 0⟩)
    fun d2 => hA.p.2.1.gC fun i hi => ⟨by simp [exOf], rfl⟩

/-- **The sum moved to the frame's 216**, from `s1` to `a1`. -/
theorem s1_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 s1 (Held rt σ0 m0 688 (GA 15) (rL op [(400, sumL 0)]) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 a1 (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wS1 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  exact a_move h hS (A := s1) (B := a1) (by arith_dec) (p := 9) (by arith_dec) rfl (by arith_dec)
      (fun _ h => nomatch h) hA
    (blkIn_short (by arith_dec) (by arith_dec)) hm hpc s1_edge s1_within (by arith_dec) (by arith_dec) s1_writes
        (by arith_dec)
    (fun o => if o = 400 then 216 else o) (by simpa [Bool.and_eq_true] using s1_moved) (by arith_dec) (by arith_dec)

/-! ## Lane 1 -/


/-- **`malloc(8)`** for a key's buffer, from `a1` to `q5`. -/
theorem a1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 a1 (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0)]) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 q5 (HMal rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0)]) [] 50 8) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wA1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := a1_regs
  exact a_mal (padF := fun _ => []) (A := a1) (B := q5) (σs := []) (j := 50) hmal hSr h (by arith_dec) (p := 9)
    (by arith_dec) rfl rfl hA (fun _ _ => blkIn_short (by arith_dec) (by arith_dec)) hm hpc a1_call (by arith_dec)
        (by arith_dec)
    hr1 hr2 (by arith_dec) (by arith_dec) a1_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `q5` to `k5`: a null block stops at `handle_alloc_error`. -/
theorem q5_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 q5 (HMal rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0)]) [] 50 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 k5
      (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0)]) [(g' 50, 8)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wQ5 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := q5) (B := k5) hC rfl (by arith_dec) rfl (by arith_dec) (by arith_dec) hA
    ((std_cut h hC hA (by arith_dec)).regsOk) hA.p hnz
    (blkIn_short (by arith_dec) (by arith_dec)) hm hpc q5_edge q5_within (by arith_dec) (fun q hq => nomatch hq)

/-- **The key and `malloc(544)`** for the leaf, from `k5` to `q6`. -/
theorem k5_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 k5 (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0)]) [(g 50, 8)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 q6
      (fun g d => HMal rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0)]) [(g 50, 8)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wK5 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := k5_regs
  exact a_mal (padF := fun g => [(g 50, 8)]) (A := k5) (B := q6) (σs := []) (j := 51) hmal hSr h (by arith_dec)
    (by arith_dec) rfl rfl hA (fun _ hL => mk_blkIn (bl := [(50, 8)]) rfl (by arith_dec)
        (by arith_dec) hL) hm hpc k5_call
    (by arith_dec) (by arith_dec) hr1 hr2 (by arith_dec) (by arith_dec) k5_writes (by arith_dec) (fun _ => rfl)
        (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `q6` to `l6`: a null block stops at `handle_alloc_error`. -/
theorem q6_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 q6 (HMal rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0)]) [(g 50, 8)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 l6
      (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0)]) [(g' 50, 8), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wQ6 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := q6) (B := l6) hC rfl (by arith_dec) rfl (by arith_dec) (by arith_dec) hA
    ((std_cut h hC hA (by arith_dec)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 8)]) rfl (by arith_dec) (by arith_dec) fun x hx => hx) hm hpc q6_edge q6_within
        (by arith_dec) (fun q hq => nomatch hq)

/-- **`col` a record at the frame's 40**, from `l6` to `f3`, the edge dropping regions 9 and 10. -/
theorem l6_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 l6 (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0)]) [(g 50, 8), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 f3
          (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (40, col (vA 1) 0)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wL6 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hks : ([Sym.var 41].map fun s => (s.eval (l6.envAt k g st.data)).toNat) = [colsAll.getD 10 0] := by
    show [(g 41).toNat] = _
    rw [hA.p.2.1 10 (by omega)]
    decide
  have := a_inline (A := l6) (B := f3) (pad0 := []) h hS (by arith_dec) (p := 9) (by arith_dec) rfl rfl hA
    (mk_blkIn (bl := [(50, 8), (51, 544)]) rfl (by arith_dec) (by arith_dec) fun x hx => hx) hm hpc
    l6_edge l6_within (by arith_dec) (by arith_dec) l6_writes (by arith_dec) (o := 40) (rk := 9) (rl := 10) (n := 1)
    (by omega) rfl rfl (by arith_dec) (by arith_dec) (by simp) (ks := [.var 41]) rfl l6_inline l6_len
    (by simpa using List.Perm.swap (g 51, 544) (g 50, 8) [])
  rw [hks, col_term] at this
  exact this

/-- **`malloc(8)`** for a key's buffer, from `f3` to `q7`. -/
theorem f3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 f3 (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (40, col (vA 1) 0)]) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 q7
          (HMal rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (40, col (vA 1) 0)]) [] 50 8) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wF3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := f3_regs
  exact a_mal (padF := fun _ => []) (A := f3) (B := q7) (σs := []) (j := 50) hmal hSr h (by arith_dec) (p := 9)
    (by arith_dec) rfl rfl hA (fun _ _ => blkIn_short (by arith_dec) (by arith_dec)) hm hpc f3_call (by arith_dec)
        (by arith_dec)
    hr1 hr2 (by arith_dec) (by arith_dec) f3_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `q7` to `k7`: a null block stops at `handle_alloc_error`. -/
theorem q7_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 q7 (HMal rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (40, col (vA 1) 0)]) [] 50 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 k7
      (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (40, col (vA 1) 0)]) [(g' 50, 8)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wQ7 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := q7) (B := k7) hC rfl (by arith_dec) rfl (by arith_dec) (by arith_dec) hA
    ((std_cut h hC hA (by arith_dec)).regsOk) hA.p hnz
    (blkIn_short (by arith_dec) (by arith_dec)) hm hpc q7_edge q7_within (by arith_dec) (fun q hq => nomatch hq)

/-- **The key and `malloc(544)`** for the leaf, from `k7` to `q8`. -/
theorem k7_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 k7 (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (40, col (vA 1) 0)]) [(g 50, 8)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 q8
      (fun g d => HMal rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (40, col (vA 1) 0)])
          [(g 50, 8)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wK7 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := k7_regs
  exact a_mal (padF := fun g => [(g 50, 8)]) (A := k7) (B := q8) (σs := []) (j := 51) hmal hSr h (by arith_dec)
    (by arith_dec) rfl rfl hA (fun _ hL => mk_blkIn (bl := [(50, 8)]) rfl (by arith_dec)
        (by arith_dec) hL) hm hpc k7_call
    (by arith_dec) (by arith_dec) hr1 hr2 (by arith_dec) (by arith_dec) k7_writes (by arith_dec) (fun _ => rfl)
        (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `q8` to `l8`: a null block stops at `handle_alloc_error`. -/
theorem q8_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 q8 (HMal rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (40, col (vA 1) 0)])
        [(g 50, 8)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 l8
      (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (40, col (vA 1) 0)]) [(g' 50, 8), (g' 51, 544)]) g' st') st :=
          by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wQ8 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := q8) (B := l8) hC rfl (by arith_dec) rfl (by arith_dec) (by arith_dec) hA
    ((std_cut h hC hA (by arith_dec)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 8)]) rfl (by arith_dec) (by arith_dec) fun x hx => hx) hm hpc q8_edge q8_within
        (by arith_dec) (fun q hq => nomatch hq)

/-- **`col` a record at the frame's 144**, from `l8` to `f4`, the edge dropping regions 9 and 10. -/
theorem l8_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 l8 (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (40, col (vA 1) 0)])
        [(g 50, 8), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 f4
          (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (40, col (vA 1) 0), (144, col (vB 1) 0)]) []) g' st') st :=
              by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wL8 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hks : ([Sym.var 44].map fun s => (s.eval (l8.envAt k g st.data)).toNat) = [colsAll.getD 13 0] := by
    show [(g 44).toNat] = _
    rw [hA.p.2.1 13 (by omega)]
    decide
  have := a_inline (A := l8) (B := f4) (pad0 := []) h hS (by arith_dec) (p := 9) (by arith_dec) rfl rfl hA
    (mk_blkIn (bl := [(50, 8), (51, 544)]) rfl (by arith_dec) (by arith_dec) fun x hx => hx) hm hpc
    l8_edge l8_within (by arith_dec) (by arith_dec) l8_writes (by arith_dec) (o := 144) (rk := 9) (rl := 10) (n := 1)
    (by omega) rfl rfl (by arith_dec) (by arith_dec) (by simp) (ks := [.var 44]) rfl l8_inline l8_len
    (by simpa using List.Perm.swap (g 51, 544) (g 50, 8) [])
  rw [hks, col_term] at this
  exact this

/-- **`add`**, from `f4` to `s2`: lane 1's sum at the frame's 400. -/
theorem f4_step (hp : Placed code k) (hadd : FormAddSpec rt Sr) (hSr : formAddStack Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 f4 (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (40, col (vA 1) 0), (144, col (vB 1) 0)])
        []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 s2
      (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (400, sumL 1)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wF4 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := f4_regs
  exact a_formAdd (rk := rL op [(216, sumL 0)]) (od := 400) (os := 40) (ox := 144) hadd hSr h (A := f4) (B := s2)
    (by arith_dec) (by arith_dec) (p := 9) (by arith_dec) rfl (by arith_dec) (fun _ h => h) (col_sorted _ _) hA
    (blkIn_short (by arith_dec) (by arith_dec)) hm hpc (by arith_dec) (by arith_dec) f4_call (by arith_dec)
        (by arith_dec)
    (by arith_dec) hr1 hr2 hr3 hr4 f4_writes (by arith_dec) (by arith_dec) (by arith_dec)
        (fun _ => ⟨by arith_dec, sumL_len 1⟩)
    fun d2 => hA.p.2.1.gC fun i hi => ⟨by simp [exOf], rfl⟩

/-- **The sum moved to the frame's 240**, from `s2` to `a2`. -/
theorem s2_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 s2 (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (400, sumL 1)]) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 a2
          (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wS2 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  exact a_move h hS (A := s2) (B := a2) (by arith_dec) (p := 9) (by arith_dec) rfl (by arith_dec)
      (fun _ h => nomatch h) hA
    (blkIn_short (by arith_dec) (by arith_dec)) hm hpc s2_edge s2_within (by arith_dec) (by arith_dec) s2_writes
        (by arith_dec)
    (fun o => if o = 400 then 240 else o) (by simpa [Bool.and_eq_true] using s2_moved) (by arith_dec) (by arith_dec)

/-! ## Lane 2 -/


/-- **`malloc(8)`** for a key's buffer, from `a2` to `q9`. -/
theorem a2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 a2 (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1)]) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 q9
          (HMal rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1)]) [] 50 8) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wA2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := a2_regs
  exact a_mal (padF := fun _ => []) (A := a2) (B := q9) (σs := []) (j := 50) hmal hSr h (by arith_dec) (p := 9)
    (by arith_dec) rfl rfl hA (fun _ _ => blkIn_short (by arith_dec) (by arith_dec)) hm hpc a2_call (by arith_dec)
        (by arith_dec)
    hr1 hr2 (by arith_dec) (by arith_dec) a2_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `q9` to `k9`: a null block stops at `handle_alloc_error`. -/
theorem q9_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 q9 (HMal rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1)]) [] 50 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 k9
      (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1)]) [(g' 50, 8)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wQ9 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := q9) (B := k9) hC rfl (by arith_dec) rfl (by arith_dec) (by arith_dec) hA
    ((std_cut h hC hA (by arith_dec)).regsOk) hA.p hnz
    (blkIn_short (by arith_dec) (by arith_dec)) hm hpc q9_edge q9_within (by arith_dec) (fun q hq => nomatch hq)

/-- **The key and `malloc(544)`** for the leaf, from `k9` to `q10`. -/
theorem k9_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 k9 (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1)]) [(g 50, 8)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 q10
      (fun g d => HMal rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1)]) [(g 50, 8)] 51 544 g d) g' st') st :=
          by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wK9 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := k9_regs
  exact a_mal (padF := fun g => [(g 50, 8)]) (A := k9) (B := q10) (σs := []) (j := 51) hmal hSr h (by arith_dec)
    (by arith_dec) rfl rfl hA (fun _ hL => mk_blkIn (bl := [(50, 8)]) rfl (by arith_dec)
        (by arith_dec) hL) hm hpc k9_call
    (by arith_dec) (by arith_dec) hr1 hr2 (by arith_dec) (by arith_dec) k9_writes (by arith_dec) (fun _ => rfl)
        (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `q10` to `l10`: a null block stops at `handle_alloc_error`. -/
theorem q10_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 q10 (HMal rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1)])
        [(g 50, 8)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 l10
      (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1)]) [(g' 50, 8), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wQ10 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := q10) (B := l10) hC rfl (by arith_dec) rfl (by arith_dec) (by arith_dec) hA
    ((std_cut h hC hA (by arith_dec)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 8)]) rfl (by arith_dec) (by arith_dec) fun x hx => hx) hm hpc q10_edge q10_within
        (by arith_dec) (fun q hq => nomatch hq)

/-- **`col` a record at the frame's 40**, from `l10` to `f5`, the edge dropping regions 9 and 10. -/
theorem l10_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 l10 (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1)])
        [(g 50, 8), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 f5
          (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1), (40, col (vA 2) 0)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wL10 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hks : ([Sym.var 42].map fun s => (s.eval (l10.envAt k g st.data)).toNat) = [colsAll.getD 11 0] := by
    show [(g 42).toNat] = _
    rw [hA.p.2.1 11 (by omega)]
    decide
  have := a_inline (A := l10) (B := f5) (pad0 := []) h hS (by arith_dec) (p := 9) (by arith_dec) rfl rfl hA
    (mk_blkIn (bl := [(50, 8), (51, 544)]) rfl (by arith_dec) (by arith_dec) fun x hx => hx) hm hpc
    l10_edge l10_within (by arith_dec) (by arith_dec) l10_writes (by arith_dec) (o := 40) (rk := 9) (rl := 10) (n := 1)
    (by omega) rfl rfl (by arith_dec) (by arith_dec) (by simp) (ks := [.var 42]) rfl l10_inline l10_len
    (by simpa using List.Perm.swap (g 51, 544) (g 50, 8) [])
  rw [hks, col_term] at this
  exact this

/-- **`malloc(8)`** for a key's buffer, from `f5` to `q11`. -/
theorem f5_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 f5 (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1), (40, col (vA 2) 0)])
        []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 q11
          (HMal rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1), (40, col (vA 2) 0)]) [] 50 8) g' st') st :=
              by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wF5 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := f5_regs
  exact a_mal (padF := fun _ => []) (A := f5) (B := q11) (σs := []) (j := 50) hmal hSr h (by arith_dec) (p := 9)
    (by arith_dec) rfl rfl hA (fun _ _ => blkIn_short (by arith_dec) (by arith_dec)) hm hpc f5_call (by arith_dec)
        (by arith_dec)
    hr1 hr2 (by arith_dec) (by arith_dec) f5_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `q11` to `k11`: a null block stops at `handle_alloc_error`. -/
theorem q11_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 q11 (HMal rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1), (40, col (vA 2) 0)])
        [] 50 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 k11
      (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1), (40, col (vA 2) 0)]) [(g' 50, 8)]) g' st') st :=
          by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wQ11 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := q11) (B := k11) hC rfl (by arith_dec) rfl (by arith_dec) (by arith_dec) hA
    ((std_cut h hC hA (by arith_dec)).regsOk) hA.p hnz
    (blkIn_short (by arith_dec) (by arith_dec)) hm hpc q11_edge q11_within (by arith_dec) (fun q hq => nomatch hq)

/-- **The key and `malloc(544)`** for the leaf, from `k11` to `q12`. -/
theorem k11_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 k11 (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1), (40, col (vA 2) 0)])
        [(g 50, 8)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 q12
      (fun g d => HMal rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1), (40, col (vA 2) 0)])
          [(g 50, 8)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wK11 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := k11_regs
  exact a_mal (padF := fun g => [(g 50, 8)]) (A := k11) (B := q12) (σs := []) (j := 51) hmal hSr h (by arith_dec)
    (by arith_dec) rfl rfl hA (fun _ hL => mk_blkIn (bl := [(50, 8)]) rfl (by arith_dec)
        (by arith_dec) hL) hm hpc k11_call
    (by arith_dec) (by arith_dec) hr1 hr2 (by arith_dec) (by arith_dec) k11_writes (by arith_dec) (fun _ => rfl)
        (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `q12` to `l12`: a null block stops at `handle_alloc_error`. -/
theorem q12_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 q12 (HMal rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1), (40, col (vA 2) 0)])
        [(g 50, 8)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 l12
      (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1), (40, col (vA 2) 0)])
          [(g' 50, 8), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wQ12 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := q12) (B := l12) hC rfl (by arith_dec) rfl (by arith_dec) (by arith_dec) hA
    ((std_cut h hC hA (by arith_dec)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 8)]) rfl (by arith_dec) (by arith_dec) fun x hx => hx) hm hpc q12_edge q12_within
        (by arith_dec) (fun q hq => nomatch hq)

/-- **`col` a record at the frame's 144**, from `l12` to `f6`, the edge dropping regions 9 and 10. -/
theorem l12_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 l12 (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1), (40, col (vA 2) 0)])
        [(g 50, 8), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 f6
          (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1), (40, col (vA 2) 0), (144, col (vB 2) 0)])
              []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wL12 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hks : ([Sym.var 45].map fun s => (s.eval (l12.envAt k g st.data)).toNat) = [colsAll.getD 14 0] := by
    show [(g 45).toNat] = _
    rw [hA.p.2.1 14 (by omega)]
    decide
  have := a_inline (A := l12) (B := f6) (pad0 := []) h hS (by arith_dec) (p := 9) (by arith_dec) rfl rfl hA
    (mk_blkIn (bl := [(50, 8), (51, 544)]) rfl (by arith_dec) (by arith_dec) fun x hx => hx) hm hpc
    l12_edge l12_within (by arith_dec) (by arith_dec) l12_writes (by arith_dec) (o := 144) (rk := 9) (rl := 10) (n := 1)
    (by omega) rfl rfl (by arith_dec) (by arith_dec) (by simp) (ks := [.var 45]) rfl l12_inline l12_len
    (by simpa using List.Perm.swap (g 51, 544) (g 50, 8) [])
  rw [hks, col_term] at this
  exact this

/-- **`add`**, from `f6` to `s3`: lane 2's sum at the frame's 400. -/
theorem f6_step (hp : Placed code k) (hadd : FormAddSpec rt Sr) (hSr : formAddStack Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 f6 (Held rt σ0 m0 688 (GA 15)
        (rL op [(216, sumL 0), (240, sumL 1), (40, col (vA 2) 0), (144, col (vB 2) 0)]) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 s3
      (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1), (400, sumL 2)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wF6 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := f6_regs
  exact a_formAdd (rk := rL op [(216, sumL 0), (240, sumL 1)]) (od := 400) (os := 40) (ox := 144) hadd hSr h (A := f6)
      (B := s3)
    (by arith_dec) (by arith_dec) (p := 9) (by arith_dec) rfl (by arith_dec) (fun _ h => h) (col_sorted _ _) hA
    (blkIn_short (by arith_dec) (by arith_dec)) hm hpc (by arith_dec) (by arith_dec) f6_call (by arith_dec)
        (by arith_dec)
    (by arith_dec) hr1 hr2 hr3 hr4 f6_writes (by arith_dec) (by arith_dec) (by arith_dec)
        (fun _ => ⟨by arith_dec, sumL_len 2⟩)
    fun d2 => hA.p.2.1.gC fun i hi => ⟨by simp [exOf], rfl⟩

/-- **The three sums moved to the frame's 40, 64 and 88**, from `s3` to `t0`. -/
theorem s3_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 s3 (Held rt σ0 m0 688 (GA 15) (rL op [(216, sumL 0), (240, sumL 1), (400, sumL 2)]) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 t0
          (Held rt σ0 m0 688 (GA 15) (rL op [(40, sumL 0), (64, sumL 1), (88, sumL 2)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wS3 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  exact a_move h hS (A := s3) (B := t0) (by arith_dec) (p := 9) (by arith_dec) rfl (by arith_dec)
      (fun _ h => nomatch h) hA
    (blkIn_short (by arith_dec) (by arith_dec)) hm hpc s3_edge s3_within (by arith_dec) (by arith_dec) s3_writes
        (by arith_dec)
    (fun o => if o = 216 then 40 else if o = 240 then 64 else if o = 400 then 88 else o)
        (by simpa [Bool.and_eq_true, and_assoc] using s3_moved) (by arith_dec) (by arith_dec)

end

end

end ProverAsm.Bus.X64.LayoutTables.Arith
