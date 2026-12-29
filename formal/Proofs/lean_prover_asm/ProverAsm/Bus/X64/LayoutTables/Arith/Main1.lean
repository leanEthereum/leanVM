module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Col
public import ProverAsm.Bus.X64.LayoutTables.Arith.Kit
public import ProverAsm.Bus.X64.LayoutTables.Arith.W3
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Col2

/-!
# `flushes_arith`: `col(fp, 0)` inline

From `c4`: the key's buffer from `malloc(8)` (`c4_step`, `p1_step`), the key `[fp]` and the leaf from `malloc(544)`
(`n1_step`, `p2_step`), the form at the frame's 216, a record (`n2_step`), at `d5`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs col_term)
open ProverX64V3Clmul.Verifier.LayoutFlushesArith

set_option Elab.async false

@[expose] public section

/-- The records at `d5`: the `Flushes`, empty, and `state_derived`'s two forms at the frame's 144 and 216. -/
abbrev rD5 : GRecs := { rA with fl := some {}, fs := [(144, col cPc 1), (216, col cFp 0)] }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {mul : Bool} {m0 : MachineData}

/-- **`malloc(8)`**, from `c4` to `p1`: `col(fp, 0)`'s key's buffer null or a new block. -/
theorem c4_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 c4 (Held rt σ0 m0 688 (GA 15) rC4 []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 p1 (HMal rt σ0 m0 688 (GA 15) rC4 [] 50 8) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wC4 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := c4_regs
  exact a_mal (padF := fun _ => []) (A := c4) (B := p1) (σs := []) (j := 50) hmal hSr h (by decide) (p := 9)
    (by decide) rfl rfl hA
    (fun _ _ => blkIn_short (by decide) (by decide)) hm hpc c4_call (by decide) (by decide) hr1 hr2 (by decide)
    (le_refl _)
    c4_writes (by decide) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The key's buffer**, from `p1` to `n1`: a null block stops at `handle_alloc_error`; a block is region 9. -/
theorem p1_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 p1 (HMal rt σ0 m0 688 (GA 15) rC4 [] 50 8) g st) :
    Eventually (step1 Host.exe)
      (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 n1 (Held rt σ0 m0 688 (GA 15) rC4 [(g' 50, 8)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wP1 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := p1) (B := n1) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz (blkIn_short (by decide) (by decide)) hm hpc p1_edge p1_within
    (by decide) (fun q hq => nomatch hq)

/-- **The key `[fp]` and `malloc(544)`**, from `n1` to `p2`: the leaf null or a new block. -/
theorem n1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 n1 (Held rt σ0 m0 688 (GA 15) rC4 [(g 50, 8)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 p2
      (fun g d => HMal rt σ0 m0 688 (GA 15) rC4 [(g 50, 8)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wN1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := n1_regs
  exact a_mal (padF := fun g => [(g 50, 8)]) (A := n1) (B := p2) (σs := []) (j := 51) hmal hSr h (by decide)
    (p := 10) (by decide) rfl rfl hA
    (fun _ hL => mk_blkIn (bl := [(50, 8)]) rfl (by decide) (by decide) hL) hm hpc n1_call (by decide) (by decide)
    hr1 hr2
    (by decide) (by decide)
    n1_writes (by decide) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The leaf**, from `p2` to `n2`: a null block stops at `handle_alloc_error`; a block is region 10. -/
theorem p2_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 p2 (HMal rt σ0 m0 688 (GA 15) rC4 [(g 50, 8)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 n2
      (Held rt σ0 m0 688 (GA 15) rC4 [(g' 50, 8), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wP2 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := p2) (B := n2) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 8)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc p2_edge p2_within (by decide)
    (fun q hq => nomatch hq)

/-- **`col(fp, 0)` a record**, from `n2` to `d5`: the leaf writes the form at the frame's 216, the edge drops its
two regions. -/
theorem n2_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtA k S σ0 m0 n2 (Held rt σ0 m0 688 (GA 15) rC4 [(g 50, 8), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 d5 (Held rt σ0 m0 688 (GA 15) rD5 []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wN2 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hks : ([Sym.var 32].map fun s => (s.eval (n2.envAt k g st.data)).toNat) = [cFp] := by
    show [(g 32).toNat] = [cFp]
    rw [hA.p.2.1 1 (by omega)]
    decide
  have := a_inline (A := n2) (B := d5) (pad0 := []) h hS (by decide) (p := 9) (by decide) rfl rfl hA
    (mk_blkIn (bl := [(50, 8), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc
    n2_edge n2_within (by decide) (by decide) n2_writes (by decide) (o := 216) (rk := 9) (rl := 10) (n := 1)
    (by omega) rfl rfl (by decide) (by decide) (by simp) (ks := [.var 32]) rfl n2_inline n2_len
    (by simpa using List.Perm.swap (g 51, 544) (g 50, 8) [])
  rw [hks, col_term] at this
  exact this

end

end

end ProverAsm.Bus.X64.LayoutTables.Arith
