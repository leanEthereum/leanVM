module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Main6
public import ProverAsm.Bus.X64.LayoutTables.Arith.W8
public import ProverAsm.Bus.X64.LayoutTables.Arith.AddS

/-!
# `flushes_arith`: the multiply loop, lane 1

Lane 1, as lane 0 (`Main6`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs usize_has minV maxV)
open ProverX64V3Clmul.Verifier.LayoutFlushesArith

set_option Elab.async false

/-- A side condition of a step: `decide` on a closed one, `simp` through the records on one that mentions the
free `op`. -/
local macro "arith_dec" : tactic =>
  `(tactic| first | decide | simp [RecsIn, Tables.GRecs.recs, Tables.GRecs.HzOk])

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {mul : Bool} {m0 : MachineData}

/-! ## Lane 1 -/

/-- **Lane 1's first `malloc(16)`**, from `lh 1` to `mA 1 0`. -/
theorem lh1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (lh 1) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3)]) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 (mA 1 0)
          (HMal rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3)]) [] 50 16) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wLH1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := lh1_regs
  exact a_mal (padF := fun _ => []) (A := lh 1) (B := mA 1 0) (σs := []) (j := 50) hmal hSr h (by decide) (p := 9)
    (by decide) rfl rfl hA (fun _ _ => blkIn_short (by decide) (by decide)) hm hpc lh1_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) lh1_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-! ### Lane 1, term 0: `prod(va[0], vb[1], 0)` -/

/-- **The key's buffer**, from `mA 1 0` to `kA 1 0`: a null block stops at `handle_alloc_error`. -/
theorem mA10_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mA 1 0) (HMal rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3)]) [] 50 16) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kA 1 0)
      (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3)]) [(g' 50, 16)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMA10 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := mA 1 0) (B := kA 1 0) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (blkIn_short (by decide) (by decide)) hm hpc mA10_edge mA10_within (by decide) (fun q hq => nomatch hq)

/-- **The key `[min, max]` and `malloc(544)`**, from `kA 1 0` to `mB 1 0`: the key's columns the ghosts 55, 56. -/
theorem kA10_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kA 1 0) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3)]) [(g 50, 16)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (mB 1 0)
      (fun g d => HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 0)) (max (vB 1) (vA 0)) g)
          (rK op [(144, pS 0 3)]) [(g 50, 16)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKA10 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := kA10_regs
  have ea : ((kA 1 0).envAt k g st.data).vars 40 = BitVec.ofNat 64 (vA 0) := hA.p.2.1 9 (by omega)
  have eb : ((kA 1 0).envAt k g st.data).vars 44 = BitVec.ofNat 64 (vB 1) := hA.p.2.1 13 (by omega)
  exact a_mal (padF := fun g => [(g 50, 16)]) (A := kA 1 0) (B := mB 1 0)
    (σs := [(55, minV 44 40), (56, maxV 44 40)]) (j := 51) hmal hSr h (by decide) (by decide) rfl rfl hA
    (fun _ hL => mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) hL) hm hpc kA10_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) kA10_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => ⟨hg.gC fun i hi => ⟨by simp [exOf]; omega, by interval_cases i <;> rfl⟩, by
      show (minV 44 40).eval ((kA 1 0).envAt k g st.data) = _
      simp only [minV, Sym.eval, SBool.eval, ea, eb]
      decide, by
      show (maxV 44 40).eval ((kA 1 0).envAt k g st.data) = _
      simp only [maxV, Sym.eval, SBool.eval, ea, eb]
      decide⟩)

/-- **The leaf's block**, from `mB 1 0` to `kB 1 0`: a null block stops at `handle_alloc_error`. -/
theorem mB10_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mB 1 0) (HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 0)) (max (vB 1) (vA 0)) g)
        (rK op [(144, pS 0 3)]) [(g 50, 16)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kB 1 0)
      (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 0)) (max (vB 1) (vA 0)) g) (rK op [(144, pS 0 3)])
          [(g' 50, 16), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMB10 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := mB 1 0) (B := kB 1 0) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc mB10_edge mB10_within
    (by decide) (fun q hq => nomatch hq)

/-- **The product and `add_scaled`**, from `kB 1 0` to `aS 1 0`: the accumulator lane 1's first 1 products. -/
theorem kB10_step (hp : Placed code k) (hads : AddScaledSpec rt Sr) (hSr : addScaledStack Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kB 1 0) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 0)) (max (vB 1) (vA 0)) g)
        (rK op [(144, pS 0 3)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (aS 1 0)
      (fun g2 d => Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 0)) (max (vB 1) (vA 0)) g)
          (rK op [(144, pS 0 3), (40, pS 1 1)]) [(g2 50, 16), (g2 51, 544)] g2 d) g' st') st := by
  have hS : 688 ≤ S := by unfold addScaledStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKB10 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := kB10_regs
  have hks : ([Sym.var 55, .var 56].map fun s => (s.eval ((kB 1 0).envAt k g st.data)).toNat) =
      [min (vB 1) (vA 0), max (vB 1) (vA 0)] := by
    show [(g 55).toNat, (g 56).toNat] = _
    rw [hA.p.2.1.2.1, hA.p.2.1.2.2]
    decide
  have hb0 := ((std_cut h (ctx h hS) hA (by decide)).regsOk).frame' (k := k) (d := st.data)
  have hz0 := List.all_eq_true.mp kB10_acc0
  have u40 := usize_has hA hm (hz0 ⟨0, 40, 8, .lit 0⟩ (by decide)) hb0 (by decide)
  have u56 := usize_has hA hm (hz0 ⟨0, 56, 8, .lit 0⟩ (by decide)) hb0 (by decide)
  have := a_prod (r := (rK op [(144, pS 0 3)])) (rk := (rK op [(144, pS 0 3)])) (f := pS 1 0)
      (ks := [.var 55, .var 56]) hads hSr h (A := kB 1 0)
    (B := aS 1 0) (by decide) (by decide) (p := 11) (by decide) rfl rfl (FormRs.sum_sorted _) hA
    (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx) rfl rfl hm hpc
    kB10_call (by decide) (by decide) (by decide) hr1 hr2 hr3 kB10_un (by arith_dec) kB10_mv (by arith_dec) rfl
    kB10_inline kB10_len (acc_empty u40 u56 (pS_add_len 1 0 (by decide)))
    (by arith_dec) (by arith_dec) (fun _ => ⟨rfl, rfl⟩)
    (fun d2 hg => ⟨hg.1.gC fun i hi => ⟨by simp [exOf, accM]; omega, rfl⟩, hg.2⟩)
  rw [hks, term_prod, prod_comm (vB 1) (vA 0), pS_succ 1 0 (f := prod (vA 0) (vB 1) 0) rfl] at this
  exact this

/-- **`free` of the key's buffer**, from `aS 1 0` to `fK 1 0`; the product's root is its leaf, not null. -/
theorem aS10_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (aS 1 0) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 0)) (max (vB 1) (vA 0)) g)
        (rK op [(144, pS 0 3), (40, pS 1 1)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (fK 1 0)
      (fun g2 d => Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 1)]) [(g2 51, 544)] g2 d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wAS10 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => absurd ((zero_test (.ptr 10 0) hc.1).mp rfl) ?_,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · show ((aS 1 0).envAt k g st.data).base 10 + BitVec.ofInt 64 0 ≠ 0
    rw [Env.base_eq (n := 544) (show ((aS 1 0).regions g)[10]? = some (g 51, 544) from rfl), BitVec.ofInt_ofNat,
      BitVec.add_zero]
    exact (hA.p.2.2.1 (g 51, 544) (by simp)).1
  obtain ⟨hr1, hr2⟩ := aS10_regs
  exact a_free (padF := fun g => [(g 51, 544)]) hfree hSr h (A := aS 1 0) (B := fK 1 0) (by decide) (p0 := 10)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) aS10_call aS10_free (by decide) (by decide) hr1 hr2 aS10_writes
        (by arith_dec)
    (fun d2 hg => hg.1.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`free` of the product's leaf**, from `fK 1 0` to `nx 1 0`. -/
theorem fK10_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (fK 1 0) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 1)]) [(g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (nx 1 0)
        (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 1)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wFK10 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fK10_regs
  exact a_free (padF := fun _ => []) hfree hSr h (A := fK 1 0) (B := nx 1 0) (by decide) (p0 := 9)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) fK10_call fK10_free (by decide) (by decide) hr1 hr2 fK10_writes
        (by arith_dec)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`malloc(16)`** for the next term's key, from `nx 1 0` to `mA 1 1`. -/
theorem nx10_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (nx 1 0) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 1)]) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 (mA 1 1)
          (HMal rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 1)]) [] 50 16) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wNX10 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := nx10_regs
  exact a_mal (padF := fun _ => []) (A := nx 1 0) (B := mA 1 1) (σs := []) (j := 50) hmal hSr h (by decide)
    (p := 9) (by decide) rfl rfl hA (fun _ _ => blkIn_short (by decide) (by decide)) hm hpc nx10_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) nx10_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-! ### Lane 1, term 1: `prod(va[1], vb[0], 0)` -/

/-- **The key's buffer**, from `mA 1 1` to `kA 1 1`: a null block stops at `handle_alloc_error`. -/
theorem mA11_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mA 1 1) (HMal rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 1)]) [] 50 16) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kA 1 1)
      (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 1)]) [(g' 50, 16)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMA11 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := mA 1 1) (B := kA 1 1) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (blkIn_short (by decide) (by decide)) hm hpc mA11_edge mA11_within (by decide) (fun q hq => nomatch hq)

/-- **The key `[min, max]` and `malloc(544)`**, from `kA 1 1` to `mB 1 1`: the key's columns the ghosts 55, 56. -/
theorem kA11_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kA 1 1) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 1)]) [(g 50, 16)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (mB 1 1)
      (fun g d => HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 0) (vA 1)) (max (vB 0) (vA 1)) g)
          (rK op [(144, pS 0 3), (40, pS 1 1)]) [(g 50, 16)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKA11 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := kA11_regs
  have ea : ((kA 1 1).envAt k g st.data).vars 41 = BitVec.ofNat 64 (vA 1) := hA.p.2.1 10 (by omega)
  have eb : ((kA 1 1).envAt k g st.data).vars 43 = BitVec.ofNat 64 (vB 0) := hA.p.2.1 12 (by omega)
  exact a_mal (padF := fun g => [(g 50, 16)]) (A := kA 1 1) (B := mB 1 1)
    (σs := [(55, minV 43 41), (56, maxV 43 41)]) (j := 51) hmal hSr h (by decide) (by decide) rfl rfl hA
    (fun _ hL => mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) hL) hm hpc kA11_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) kA11_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => ⟨hg.gC fun i hi => ⟨by simp [exOf]; omega, by interval_cases i <;> rfl⟩, by
      show (minV 43 41).eval ((kA 1 1).envAt k g st.data) = _
      simp only [minV, Sym.eval, SBool.eval, ea, eb]
      decide, by
      show (maxV 43 41).eval ((kA 1 1).envAt k g st.data) = _
      simp only [maxV, Sym.eval, SBool.eval, ea, eb]
      decide⟩)

/-- **The leaf's block**, from `mB 1 1` to `kB 1 1`: a null block stops at `handle_alloc_error`. -/
theorem mB11_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mB 1 1) (HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 0) (vA 1)) (max (vB 0) (vA 1)) g)
        (rK op [(144, pS 0 3), (40, pS 1 1)]) [(g 50, 16)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kB 1 1)
      (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 0) (vA 1)) (max (vB 0) (vA 1)) g)
          (rK op [(144, pS 0 3), (40, pS 1 1)]) [(g' 50, 16), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMB11 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := mB 1 1) (B := kB 1 1) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc mB11_edge mB11_within
    (by decide) (fun q hq => nomatch hq)

/-- **The product and `add_scaled`**, from `kB 1 1` to `aS 1 1`: the accumulator lane 1's first 2 products. -/
theorem kB11_step (hp : Placed code k) (hads : AddScaledSpec rt Sr) (hSr : addScaledStack Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kB 1 1) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 0) (vA 1)) (max (vB 0) (vA 1)) g)
        (rK op [(144, pS 0 3), (40, pS 1 1)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (aS 1 1)
      (fun g2 d => Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 0) (vA 1)) (max (vB 0) (vA 1)) g)
          (rK op [(144, pS 0 3), (40, pS 1 2)]) [(g2 50, 16), (g2 51, 544)] g2 d) g' st') st := by
  have hS : 688 ≤ S := by unfold addScaledStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKB11 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := kB11_regs
  have hks : ([Sym.var 55, .var 56].map fun s => (s.eval ((kB 1 1).envAt k g st.data)).toNat) =
      [min (vB 0) (vA 1), max (vB 0) (vA 1)] := by
    show [(g 55).toNat, (g 56).toNat] = _
    rw [hA.p.2.1.2.1, hA.p.2.1.2.2]
    decide
  have := a_prod (r := (rK op [(144, pS 0 3), (40, pS 1 1)])) (rk := (rK op [(144, pS 0 3)])) (f := pS 1 1)
      (ks := [.var 55, .var 56]) hads hSr h
    (A := kB 1 1) (B := aS 1 1) (by decide) (by decide) (p := 11) (by decide) rfl rfl (FormRs.sum_sorted _) hA
    (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx) rfl rfl hm hpc
    kB11_call (by decide) (by decide) (by decide) hr1 hr2 hr3 kB11_un (by arith_dec) kB11_mv (by arith_dec) rfl
    kB11_inline kB11_len (acc_last (rk := (rK op [(144, pS 0 3)])) (pS_add_len 1 1 (by decide)))
    (by arith_dec) (by arith_dec) (fun _ => ⟨rfl, rfl⟩)
    (fun d2 hg => ⟨hg.1.gC fun i hi => ⟨by simp [exOf, accM]; omega, rfl⟩, hg.2⟩)
  rw [hks, term_prod, prod_comm (vB 0) (vA 1), pS_succ 1 1 (f := prod (vA 1) (vB 0) 0) rfl] at this
  exact this

/-- **`free` of the key's buffer**, from `aS 1 1` to `fK 1 1`; the product's root is its leaf, not null. -/
theorem aS11_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (aS 1 1) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 0) (vA 1)) (max (vB 0) (vA 1)) g)
        (rK op [(144, pS 0 3), (40, pS 1 2)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (fK 1 1)
      (fun g2 d => Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 2)]) [(g2 51, 544)] g2 d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wAS11 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => absurd ((zero_test (.ptr 10 0) hc.1).mp rfl) ?_,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · show ((aS 1 1).envAt k g st.data).base 10 + BitVec.ofInt 64 0 ≠ 0
    rw [Env.base_eq (n := 544) (show ((aS 1 1).regions g)[10]? = some (g 51, 544) from rfl), BitVec.ofInt_ofNat,
      BitVec.add_zero]
    exact (hA.p.2.2.1 (g 51, 544) (by simp)).1
  obtain ⟨hr1, hr2⟩ := aS11_regs
  exact a_free (padF := fun g => [(g 51, 544)]) hfree hSr h (A := aS 1 1) (B := fK 1 1) (by decide) (p0 := 10)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) aS11_call aS11_free (by decide) (by decide) hr1 hr2 aS11_writes
        (by arith_dec)
    (fun d2 hg => hg.1.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`free` of the product's leaf**, from `fK 1 1` to `nx 1 1`. -/
theorem fK11_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (fK 1 1) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 2)]) [(g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (nx 1 1)
        (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 2)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wFK11 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fK11_regs
  exact a_free (padF := fun _ => []) hfree hSr h (A := fK 1 1) (B := nx 1 1) (by decide) (p0 := 9)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) fK11_call fK11_free (by decide) (by decide) hr1 hr2 fK11_writes
        (by arith_dec)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`malloc(16)`** for the next term's key, from `nx 1 1` to `mA 1 2`. -/
theorem nx11_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (nx 1 1) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 2)]) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 (mA 1 2)
          (HMal rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 2)]) [] 50 16) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wNX11 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := nx11_regs
  exact a_mal (padF := fun _ => []) (A := nx 1 1) (B := mA 1 2) (σs := []) (j := 50) hmal hSr h (by decide)
    (p := 9) (by decide) rfl rfl hA (fun _ _ => blkIn_short (by decide) (by decide)) hm hpc nx11_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) nx11_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-! ### Lane 1, term 2: `prod(va[1], vb[2], 0)` -/

/-- **The key's buffer**, from `mA 1 2` to `kA 1 2`: a null block stops at `handle_alloc_error`. -/
theorem mA12_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mA 1 2) (HMal rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 2)]) [] 50 16) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kA 1 2)
      (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 2)]) [(g' 50, 16)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMA12 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := mA 1 2) (B := kA 1 2) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (blkIn_short (by decide) (by decide)) hm hpc mA12_edge mA12_within (by decide) (fun q hq => nomatch hq)

/-- **The key `[min, max]` and `malloc(544)`**, from `kA 1 2` to `mB 1 2`: the key's columns the ghosts 55, 56. -/
theorem kA12_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kA 1 2) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 2)]) [(g 50, 16)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (mB 1 2)
      (fun g d => HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 1)) (max (vB 2) (vA 1)) g)
          (rK op [(144, pS 0 3), (40, pS 1 2)]) [(g 50, 16)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKA12 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := kA12_regs
  have ea : ((kA 1 2).envAt k g st.data).vars 41 = BitVec.ofNat 64 (vA 1) := hA.p.2.1 10 (by omega)
  have eb : ((kA 1 2).envAt k g st.data).vars 45 = BitVec.ofNat 64 (vB 2) := hA.p.2.1 14 (by omega)
  exact a_mal (padF := fun g => [(g 50, 16)]) (A := kA 1 2) (B := mB 1 2)
    (σs := [(55, minV 45 41), (56, maxV 45 41)]) (j := 51) hmal hSr h (by decide) (by decide) rfl rfl hA
    (fun _ hL => mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) hL) hm hpc kA12_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) kA12_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => ⟨hg.gC fun i hi => ⟨by simp [exOf]; omega, by interval_cases i <;> rfl⟩, by
      show (minV 45 41).eval ((kA 1 2).envAt k g st.data) = _
      simp only [minV, Sym.eval, SBool.eval, ea, eb]
      decide, by
      show (maxV 45 41).eval ((kA 1 2).envAt k g st.data) = _
      simp only [maxV, Sym.eval, SBool.eval, ea, eb]
      decide⟩)

/-- **The leaf's block**, from `mB 1 2` to `kB 1 2`: a null block stops at `handle_alloc_error`. -/
theorem mB12_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mB 1 2) (HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 1)) (max (vB 2) (vA 1)) g)
        (rK op [(144, pS 0 3), (40, pS 1 2)]) [(g 50, 16)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kB 1 2)
      (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 1)) (max (vB 2) (vA 1)) g)
          (rK op [(144, pS 0 3), (40, pS 1 2)]) [(g' 50, 16), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMB12 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := mB 1 2) (B := kB 1 2) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc mB12_edge mB12_within
    (by decide) (fun q hq => nomatch hq)

/-- **The product and `add_scaled`**, from `kB 1 2` to `aS 1 2`: the accumulator lane 1's first 3 products. -/
theorem kB12_step (hp : Placed code k) (hads : AddScaledSpec rt Sr) (hSr : addScaledStack Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kB 1 2) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 1)) (max (vB 2) (vA 1)) g)
        (rK op [(144, pS 0 3), (40, pS 1 2)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (aS 1 2)
      (fun g2 d => Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 1)) (max (vB 2) (vA 1)) g)
          (rK op [(144, pS 0 3), (40, pS 1 3)]) [(g2 50, 16), (g2 51, 544)] g2 d) g' st') st := by
  have hS : 688 ≤ S := by unfold addScaledStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKB12 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := kB12_regs
  have hks : ([Sym.var 55, .var 56].map fun s => (s.eval ((kB 1 2).envAt k g st.data)).toNat) =
      [min (vB 2) (vA 1), max (vB 2) (vA 1)] := by
    show [(g 55).toNat, (g 56).toNat] = _
    rw [hA.p.2.1.2.1, hA.p.2.1.2.2]
    decide
  have := a_prod (r := (rK op [(144, pS 0 3), (40, pS 1 2)])) (rk := (rK op [(144, pS 0 3)])) (f := pS 1 2)
      (ks := [.var 55, .var 56]) hads hSr h
    (A := kB 1 2) (B := aS 1 2) (by decide) (by decide) (p := 11) (by decide) rfl rfl (FormRs.sum_sorted _) hA
    (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx) rfl rfl hm hpc
    kB12_call (by decide) (by decide) (by decide) hr1 hr2 hr3 kB12_un (by arith_dec) kB12_mv (by arith_dec) rfl
    kB12_inline kB12_len (acc_last (rk := (rK op [(144, pS 0 3)])) (pS_add_len 1 2 (by decide)))
    (by arith_dec) (by arith_dec) (fun _ => ⟨rfl, rfl⟩)
    (fun d2 hg => ⟨hg.1.gC fun i hi => ⟨by simp [exOf, accM]; omega, rfl⟩, hg.2⟩)
  rw [hks, term_prod, prod_comm (vB 2) (vA 1), pS_succ 1 2 (f := prod (vA 1) (vB 2) 0) rfl] at this
  exact this

/-- **`free` of the key's buffer**, from `aS 1 2` to `fK 1 2`; the product's root is its leaf, not null. -/
theorem aS12_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (aS 1 2) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 1)) (max (vB 2) (vA 1)) g)
        (rK op [(144, pS 0 3), (40, pS 1 3)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (fK 1 2)
      (fun g2 d => Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 3)]) [(g2 51, 544)] g2 d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wAS12 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => absurd ((zero_test (.ptr 10 0) hc.1).mp rfl) ?_,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · show ((aS 1 2).envAt k g st.data).base 10 + BitVec.ofInt 64 0 ≠ 0
    rw [Env.base_eq (n := 544) (show ((aS 1 2).regions g)[10]? = some (g 51, 544) from rfl), BitVec.ofInt_ofNat,
      BitVec.add_zero]
    exact (hA.p.2.2.1 (g 51, 544) (by simp)).1
  obtain ⟨hr1, hr2⟩ := aS12_regs
  exact a_free (padF := fun g => [(g 51, 544)]) hfree hSr h (A := aS 1 2) (B := fK 1 2) (by decide) (p0 := 10)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) aS12_call aS12_free (by decide) (by decide) hr1 hr2 aS12_writes
        (by arith_dec)
    (fun d2 hg => hg.1.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`free` of the product's leaf**, from `fK 1 2` to `nx 1 2`. -/
theorem fK12_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (fK 1 2) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 3)]) [(g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (nx 1 2)
        (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 3)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wFK12 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fK12_regs
  exact a_free (padF := fun _ => []) hfree hSr h (A := fK 1 2) (B := nx 1 2) (by decide) (p0 := 9)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) fK12_call fK12_free (by decide) (by decide) hr1 hr2 fK12_writes
        (by arith_dec)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`malloc(16)`** for the next term's key, from `nx 1 2` to `mA 1 3`. -/
theorem nx12_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (nx 1 2) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 3)]) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 (mA 1 3)
          (HMal rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 3)]) [] 50 16) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wNX12 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := nx12_regs
  exact a_mal (padF := fun _ => []) (A := nx 1 2) (B := mA 1 3) (σs := []) (j := 50) hmal hSr h (by decide)
    (p := 9) (by decide) rfl rfl hA (fun _ _ => blkIn_short (by decide) (by decide)) hm hpc nx12_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) nx12_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-! ### Lane 1, term 3: `prod(va[2], vb[1], 0)` -/

/-- **The key's buffer**, from `mA 1 3` to `kA 1 3`: a null block stops at `handle_alloc_error`. -/
theorem mA13_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mA 1 3) (HMal rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 3)]) [] 50 16) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kA 1 3)
      (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 3)]) [(g' 50, 16)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMA13 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := mA 1 3) (B := kA 1 3) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (blkIn_short (by decide) (by decide)) hm hpc mA13_edge mA13_within (by decide) (fun q hq => nomatch hq)

/-- **The key `[min, max]` and `malloc(544)`**, from `kA 1 3` to `mB 1 3`: the key's columns the ghosts 55, 56. -/
theorem kA13_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kA 1 3) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 3)]) [(g 50, 16)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (mB 1 3)
      (fun g d => HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 2)) (max (vB 1) (vA 2)) g)
          (rK op [(144, pS 0 3), (40, pS 1 3)]) [(g 50, 16)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKA13 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := kA13_regs
  have ea : ((kA 1 3).envAt k g st.data).vars 42 = BitVec.ofNat 64 (vA 2) := hA.p.2.1 11 (by omega)
  have eb : ((kA 1 3).envAt k g st.data).vars 44 = BitVec.ofNat 64 (vB 1) := hA.p.2.1 13 (by omega)
  exact a_mal (padF := fun g => [(g 50, 16)]) (A := kA 1 3) (B := mB 1 3)
    (σs := [(55, minV 44 42), (56, maxV 44 42)]) (j := 51) hmal hSr h (by decide) (by decide) rfl rfl hA
    (fun _ hL => mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) hL) hm hpc kA13_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) kA13_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => ⟨hg.gC fun i hi => ⟨by simp [exOf]; omega, by interval_cases i <;> rfl⟩, by
      show (minV 44 42).eval ((kA 1 3).envAt k g st.data) = _
      simp only [minV, Sym.eval, SBool.eval, ea, eb]
      decide, by
      show (maxV 44 42).eval ((kA 1 3).envAt k g st.data) = _
      simp only [maxV, Sym.eval, SBool.eval, ea, eb]
      decide⟩)

/-- **The leaf's block**, from `mB 1 3` to `kB 1 3`: a null block stops at `handle_alloc_error`. -/
theorem mB13_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mB 1 3) (HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 2)) (max (vB 1) (vA 2)) g)
        (rK op [(144, pS 0 3), (40, pS 1 3)]) [(g 50, 16)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kB 1 3)
      (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 2)) (max (vB 1) (vA 2)) g)
          (rK op [(144, pS 0 3), (40, pS 1 3)]) [(g' 50, 16), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMB13 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := mB 1 3) (B := kB 1 3) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc mB13_edge mB13_within
    (by decide) (fun q hq => nomatch hq)

/-- **The product and `add_scaled`**, from `kB 1 3` to `aS 1 3`: the accumulator lane 1's first 4 products. -/
theorem kB13_step (hp : Placed code k) (hads : AddScaledSpec rt Sr) (hSr : addScaledStack Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kB 1 3) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 2)) (max (vB 1) (vA 2)) g)
        (rK op [(144, pS 0 3), (40, pS 1 3)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (aS 1 3)
      (fun g2 d => Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 2)) (max (vB 1) (vA 2)) g)
          (rK op [(144, pS 0 3), (40, pS 1 4)]) [(g2 50, 16), (g2 51, 544)] g2 d) g' st') st := by
  have hS : 688 ≤ S := by unfold addScaledStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKB13 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := kB13_regs
  have hks : ([Sym.var 55, .var 56].map fun s => (s.eval ((kB 1 3).envAt k g st.data)).toNat) =
      [min (vB 1) (vA 2), max (vB 1) (vA 2)] := by
    show [(g 55).toNat, (g 56).toNat] = _
    rw [hA.p.2.1.2.1, hA.p.2.1.2.2]
    decide
  have := a_prod (r := (rK op [(144, pS 0 3), (40, pS 1 3)])) (rk := (rK op [(144, pS 0 3)])) (f := pS 1 3)
      (ks := [.var 55, .var 56]) hads hSr h
    (A := kB 1 3) (B := aS 1 3) (by decide) (by decide) (p := 11) (by decide) rfl rfl (FormRs.sum_sorted _) hA
    (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx) rfl rfl hm hpc
    kB13_call (by decide) (by decide) (by decide) hr1 hr2 hr3 kB13_un (by arith_dec) kB13_mv (by arith_dec) rfl
    kB13_inline kB13_len (acc_last (rk := (rK op [(144, pS 0 3)])) (pS_add_len 1 3 (by decide)))
    (by arith_dec) (by arith_dec) (fun _ => ⟨rfl, rfl⟩)
    (fun d2 hg => ⟨hg.1.gC fun i hi => ⟨by simp [exOf, accM]; omega, rfl⟩, hg.2⟩)
  rw [hks, term_prod, prod_comm (vB 1) (vA 2), pS_succ 1 3 (f := prod (vA 2) (vB 1) 0) rfl] at this
  exact this

/-- **`free` of the key's buffer**, from `aS 1 3` to `fK 1 3`; the product's root is its leaf, not null. -/
theorem aS13_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (aS 1 3) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 2)) (max (vB 1) (vA 2)) g)
        (rK op [(144, pS 0 3), (40, pS 1 4)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (fK 1 3)
      (fun g2 d => Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 4)]) [(g2 51, 544)] g2 d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wAS13 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => absurd ((zero_test (.ptr 10 0) hc.1).mp rfl) ?_,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · show ((aS 1 3).envAt k g st.data).base 10 + BitVec.ofInt 64 0 ≠ 0
    rw [Env.base_eq (n := 544) (show ((aS 1 3).regions g)[10]? = some (g 51, 544) from rfl), BitVec.ofInt_ofNat,
      BitVec.add_zero]
    exact (hA.p.2.2.1 (g 51, 544) (by simp)).1
  obtain ⟨hr1, hr2⟩ := aS13_regs
  exact a_free (padF := fun g => [(g 51, 544)]) hfree hSr h (A := aS 1 3) (B := fK 1 3) (by decide) (p0 := 10)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) aS13_call aS13_free (by decide) (by decide) hr1 hr2 aS13_writes
        (by arith_dec)
    (fun d2 hg => hg.1.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`free` of the product's leaf**, from `fK 1 3` to `nx 1 3`. -/
theorem fK13_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (fK 1 3) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 4)]) [(g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (nx 1 3)
        (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 4)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wFK13 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fK13_regs
  exact a_free (padF := fun _ => []) hfree hSr h (A := fK 1 3) (B := nx 1 3) (by decide) (p0 := 9)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) fK13_call fK13_free (by decide) (by decide) hr1 hr2 fK13_writes
        (by arith_dec)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`malloc(16)`** for the next term's key, from `nx 1 3` to `mA 1 4`. -/
theorem nx13_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (nx 1 3) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 4)]) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 (mA 1 4)
          (HMal rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 4)]) [] 50 16) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wNX13 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := nx13_regs
  exact a_mal (padF := fun _ => []) (A := nx 1 3) (B := mA 1 4) (σs := []) (j := 50) hmal hSr h (by decide)
    (p := 9) (by decide) rfl rfl hA (fun _ _ => blkIn_short (by decide) (by decide)) hm hpc nx13_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) nx13_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-! ### Lane 1, term 4: `prod(va[2], vb[2], 0)` -/

/-- **The key's buffer**, from `mA 1 4` to `kA 1 4`: a null block stops at `handle_alloc_error`. -/
theorem mA14_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mA 1 4) (HMal rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 4)]) [] 50 16) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kA 1 4)
      (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 4)]) [(g' 50, 16)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMA14 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := mA 1 4) (B := kA 1 4) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (blkIn_short (by decide) (by decide)) hm hpc mA14_edge mA14_within (by decide) (fun q hq => nomatch hq)

/-- **The key `[min, max]` and `malloc(544)`**, from `kA 1 4` to `mB 1 4`: the key's columns the ghosts 55, 56. -/
theorem kA14_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kA 1 4) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 4)]) [(g 50, 16)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (mB 1 4)
      (fun g d => HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 2)) (max (vB 2) (vA 2)) g)
          (rK op [(144, pS 0 3), (40, pS 1 4)]) [(g 50, 16)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKA14 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := kA14_regs
  have ea : ((kA 1 4).envAt k g st.data).vars 42 = BitVec.ofNat 64 (vA 2) := hA.p.2.1 11 (by omega)
  have eb : ((kA 1 4).envAt k g st.data).vars 45 = BitVec.ofNat 64 (vB 2) := hA.p.2.1 14 (by omega)
  exact a_mal (padF := fun g => [(g 50, 16)]) (A := kA 1 4) (B := mB 1 4)
    (σs := [(55, minV 45 42), (56, maxV 45 42)]) (j := 51) hmal hSr h (by decide) (by decide) rfl rfl hA
    (fun _ hL => mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) hL) hm hpc kA14_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) kA14_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => ⟨hg.gC fun i hi => ⟨by simp [exOf]; omega, by interval_cases i <;> rfl⟩, by
      show (minV 45 42).eval ((kA 1 4).envAt k g st.data) = _
      simp only [minV, Sym.eval, SBool.eval, ea, eb]
      decide, by
      show (maxV 45 42).eval ((kA 1 4).envAt k g st.data) = _
      simp only [maxV, Sym.eval, SBool.eval, ea, eb]
      decide⟩)

/-- **The leaf's block**, from `mB 1 4` to `kB 1 4`: a null block stops at `handle_alloc_error`. -/
theorem mB14_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mB 1 4) (HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 2)) (max (vB 2) (vA 2)) g)
        (rK op [(144, pS 0 3), (40, pS 1 4)]) [(g 50, 16)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kB 1 4)
      (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 2)) (max (vB 2) (vA 2)) g)
          (rK op [(144, pS 0 3), (40, pS 1 4)]) [(g' 50, 16), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMB14 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := mB 1 4) (B := kB 1 4) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc mB14_edge mB14_within
    (by decide) (fun q hq => nomatch hq)

/-- **The product and `add_scaled`**, from `kB 1 4` to `aS 1 4`: the accumulator lane 1's first 5 products. -/
theorem kB14_step (hp : Placed code k) (hads : AddScaledSpec rt Sr) (hSr : addScaledStack Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kB 1 4) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 2)) (max (vB 2) (vA 2)) g)
        (rK op [(144, pS 0 3), (40, pS 1 4)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (aS 1 4)
      (fun g2 d => Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 2)) (max (vB 2) (vA 2)) g)
          (rK op [(144, pS 0 3), (40, pS 1 5)]) [(g2 50, 16), (g2 51, 544)] g2 d) g' st') st := by
  have hS : 688 ≤ S := by unfold addScaledStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKB14 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := kB14_regs
  have hks : ([Sym.var 55, .var 56].map fun s => (s.eval ((kB 1 4).envAt k g st.data)).toNat) =
      [min (vB 2) (vA 2), max (vB 2) (vA 2)] := by
    show [(g 55).toNat, (g 56).toNat] = _
    rw [hA.p.2.1.2.1, hA.p.2.1.2.2]
    decide
  have := a_prod (r := (rK op [(144, pS 0 3), (40, pS 1 4)])) (rk := (rK op [(144, pS 0 3)])) (f := pS 1 4)
      (ks := [.var 55, .var 56]) hads hSr h
    (A := kB 1 4) (B := aS 1 4) (by decide) (by decide) (p := 11) (by decide) rfl rfl (FormRs.sum_sorted _) hA
    (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx) rfl rfl hm hpc
    kB14_call (by decide) (by decide) (by decide) hr1 hr2 hr3 kB14_un (by arith_dec) kB14_mv (by arith_dec) rfl
    kB14_inline kB14_len (acc_last (rk := (rK op [(144, pS 0 3)])) (pS_add_len 1 4 (by decide)))
    (by arith_dec) (by arith_dec) (fun _ => ⟨rfl, rfl⟩)
    (fun d2 hg => ⟨hg.1.gC fun i hi => ⟨by simp [exOf, accM]; omega, rfl⟩, hg.2⟩)
  rw [hks, term_prod, prod_comm (vB 2) (vA 2), pS_succ 1 4 (f := prod (vA 2) (vB 2) 0) rfl] at this
  exact this

/-- **`free` of the key's buffer**, from `aS 1 4` to `fK 1 4`; the product's root is its leaf, not null. -/
theorem aS14_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (aS 1 4) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 2)) (max (vB 2) (vA 2)) g)
        (rK op [(144, pS 0 3), (40, pS 1 5)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (fK 1 4)
      (fun g2 d => Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 5)]) [(g2 51, 544)] g2 d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wAS14 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => absurd ((zero_test (.ptr 10 0) hc.1).mp rfl) ?_,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · show ((aS 1 4).envAt k g st.data).base 10 + BitVec.ofInt 64 0 ≠ 0
    rw [Env.base_eq (n := 544) (show ((aS 1 4).regions g)[10]? = some (g 51, 544) from rfl), BitVec.ofInt_ofNat,
      BitVec.add_zero]
    exact (hA.p.2.2.1 (g 51, 544) (by simp)).1
  obtain ⟨hr1, hr2⟩ := aS14_regs
  exact a_free (padF := fun g => [(g 51, 544)]) hfree hSr h (A := aS 1 4) (B := fK 1 4) (by decide) (p0 := 10)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) aS14_call aS14_free (by decide) (by decide) hr1 hr2 aS14_writes
        (by arith_dec)
    (fun d2 hg => hg.1.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`free` of the product's leaf**, from `fK 1 4` to `nx 1 4`. -/
theorem fK14_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (fK 1 4) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 5)]) [(g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (nx 1 4)
        (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 5)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wFK14 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fK14_regs
  exact a_free (padF := fun _ => []) hfree hSr h (A := fK 1 4) (B := nx 1 4) (by decide) (p0 := 9)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) fK14_call fK14_free (by decide) (by decide) hr1 hr2 fK14_writes
        (by arith_dec)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **Lane 1's sum moved**, from `nx 1 4` to `(lh 2)`. -/
theorem nx14_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (nx 1 4) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (40, pS 1 5)]) []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (lh 2)
        (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wNX14 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have := a_moveRe h hS (A := nx 1 4) (B := (lh 2)) (by decide) (p := 9) (by decide) rfl (by decide)
    (fun _ h => nomatch h) hA (blkIn_short (by decide) (by decide)) hm hpc nx14_edge nx14_within (by decide)
    (by decide) nx14_writes (by arith_dec) (ρL 1) nx14_moved (by simp [ρL]) (by simp [ρL])
  simpa [ρL, Tables.GRecs.reloc] using this

end

end

end ProverAsm.Bus.X64.LayoutTables.Arith
