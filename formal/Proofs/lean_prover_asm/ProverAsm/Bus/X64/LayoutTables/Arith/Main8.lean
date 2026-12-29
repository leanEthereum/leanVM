module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Main7
public import ProverAsm.Bus.X64.LayoutTables.Arith.W9
public import ProverAsm.Bus.X64.LayoutTables.Arith.AddS

/-!
# `flushes_arith`: the multiply loop, lane 2

Lane 2, as lane 0 (`Main6`); its last leaf moves the three sums to the frame's 40, 64 and 88 (`t0`).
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

/-! ## Lane 2 -/

/-- **Lane 2's first `malloc(16)`**, from `lh 2` to `mA 2 0`. -/
theorem lh2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (lh 2) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5)]) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 (mA 2 0)
          (HMal rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5)]) [] 50 16) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wLH2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := lh2_regs
  exact a_mal (padF := fun _ => []) (A := lh 2) (B := mA 2 0) (σs := []) (j := 50) hmal hSr h (by decide) (p := 9)
    (by decide) rfl rfl hA (fun _ _ => blkIn_short (by decide) (by decide)) hm hpc lh2_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) lh2_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-! ### Lane 2, term 0: `prod(va[0], vb[2], 0)` -/

/-- **The key's buffer**, from `mA 2 0` to `kA 2 0`: a null block stops at `handle_alloc_error`. -/
theorem mA20_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mA 2 0) (HMal rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5)]) [] 50 16) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kA 2 0)
      (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5)]) [(g' 50, 16)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMA20 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := mA 2 0) (B := kA 2 0) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (blkIn_short (by decide) (by decide)) hm hpc mA20_edge mA20_within (by decide) (fun q hq => nomatch hq)

/-- **The key `[min, max]` and `malloc(544)`**, from `kA 2 0` to `mB 2 0`: the key's columns the ghosts 55, 56. -/
theorem kA20_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kA 2 0) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5)]) [(g 50, 16)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (mB 2 0)
      (fun g d => HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 0)) (max (vB 2) (vA 0)) g)
          (rK op [(144, pS 0 3), (168, pS 1 5)]) [(g 50, 16)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKA20 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := kA20_regs
  have ea : ((kA 2 0).envAt k g st.data).vars 40 = BitVec.ofNat 64 (vA 0) := hA.p.2.1 9 (by omega)
  have eb : ((kA 2 0).envAt k g st.data).vars 45 = BitVec.ofNat 64 (vB 2) := hA.p.2.1 14 (by omega)
  exact a_mal (padF := fun g => [(g 50, 16)]) (A := kA 2 0) (B := mB 2 0)
    (σs := [(55, minV 45 40), (56, maxV 45 40)]) (j := 51) hmal hSr h (by decide) (by decide) rfl rfl hA
    (fun _ hL => mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) hL) hm hpc kA20_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) kA20_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => ⟨hg.gC fun i hi => ⟨by simp [exOf]; omega, by interval_cases i <;> rfl⟩, by
      show (minV 45 40).eval ((kA 2 0).envAt k g st.data) = _
      simp only [minV, Sym.eval, SBool.eval, ea, eb]
      decide, by
      show (maxV 45 40).eval ((kA 2 0).envAt k g st.data) = _
      simp only [maxV, Sym.eval, SBool.eval, ea, eb]
      decide⟩)

/-- **The leaf's block**, from `mB 2 0` to `kB 2 0`: a null block stops at `handle_alloc_error`. -/
theorem mB20_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mB 2 0) (HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 0)) (max (vB 2) (vA 0)) g)
        (rK op [(144, pS 0 3), (168, pS 1 5)]) [(g 50, 16)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kB 2 0)
      (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 0)) (max (vB 2) (vA 0)) g)
          (rK op [(144, pS 0 3), (168, pS 1 5)]) [(g' 50, 16), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMB20 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := mB 2 0) (B := kB 2 0) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc mB20_edge mB20_within
    (by decide) (fun q hq => nomatch hq)

/-- **The product and `add_scaled`**, from `kB 2 0` to `aS 2 0`: the accumulator lane 2's first 1 products. -/
theorem kB20_step (hp : Placed code k) (hads : AddScaledSpec rt Sr) (hSr : addScaledStack Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kB 2 0) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 0)) (max (vB 2) (vA 0)) g)
        (rK op [(144, pS 0 3), (168, pS 1 5)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (aS 2 0)
      (fun g2 d => Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 0)) (max (vB 2) (vA 0)) g)
          (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 1)]) [(g2 50, 16), (g2 51, 544)] g2 d) g' st') st := by
  have hS : 688 ≤ S := by unfold addScaledStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKB20 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := kB20_regs
  have hks : ([Sym.var 55, .var 56].map fun s => (s.eval ((kB 2 0).envAt k g st.data)).toNat) =
      [min (vB 2) (vA 0), max (vB 2) (vA 0)] := by
    show [(g 55).toNat, (g 56).toNat] = _
    rw [hA.p.2.1.2.1, hA.p.2.1.2.2]
    decide
  have hb0 := ((std_cut h (ctx h hS) hA (by decide)).regsOk).frame' (k := k) (d := st.data)
  have hz0 := List.all_eq_true.mp kB20_acc0
  have u40 := usize_has hA hm (hz0 ⟨0, 40, 8, .lit 0⟩ (by decide)) hb0 (by decide)
  have u56 := usize_has hA hm (hz0 ⟨0, 56, 8, .lit 0⟩ (by decide)) hb0 (by decide)
  have := a_prod (r := (rK op [(144, pS 0 3), (168, pS 1 5)])) (rk := (rK op [(144, pS 0 3), (168, pS 1 5)]))
      (f := pS 2 0) (ks := [.var 55, .var 56]) hads hSr h (A := kB 2 0)
    (B := aS 2 0) (by decide) (by decide) (p := 11) (by decide) rfl rfl (FormRs.sum_sorted _) hA
    (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx) rfl rfl hm hpc
    kB20_call (by decide) (by decide) (by decide) hr1 hr2 hr3 kB20_un (by arith_dec) kB20_mv (by arith_dec) rfl
    kB20_inline kB20_len (acc_empty u40 u56 (pS_add_len 2 0 (by decide)))
    (by arith_dec) (by arith_dec) (fun _ => ⟨rfl, rfl⟩)
    (fun d2 hg => ⟨hg.1.gC fun i hi => ⟨by simp [exOf, accM]; omega, rfl⟩, hg.2⟩)
  rw [hks, term_prod, prod_comm (vB 2) (vA 0), pS_succ 2 0 (f := prod (vA 0) (vB 2) 0) rfl] at this
  exact this

/-- **`free` of the key's buffer**, from `aS 2 0` to `fK 2 0`; the product's root is its leaf, not null. -/
theorem aS20_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (aS 2 0) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 0)) (max (vB 2) (vA 0)) g)
        (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 1)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (fK 2 0)
      (fun g2 d => Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 1)])
          [(g2 51, 544)] g2 d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wAS20 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => absurd ((zero_test (.ptr 10 0) hc.1).mp rfl) ?_,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · show ((aS 2 0).envAt k g st.data).base 10 + BitVec.ofInt 64 0 ≠ 0
    rw [Env.base_eq (n := 544) (show ((aS 2 0).regions g)[10]? = some (g 51, 544) from rfl), BitVec.ofInt_ofNat,
      BitVec.add_zero]
    exact (hA.p.2.2.1 (g 51, 544) (by simp)).1
  obtain ⟨hr1, hr2⟩ := aS20_regs
  exact a_free (padF := fun g => [(g 51, 544)]) hfree hSr h (A := aS 2 0) (B := fK 2 0) (by decide) (p0 := 10)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) aS20_call aS20_free (by decide) (by decide) hr1 hr2 aS20_writes
        (by arith_dec)
    (fun d2 hg => hg.1.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`free` of the product's leaf**, from `fK 2 0` to `nx 2 0`. -/
theorem fK20_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (fK 2 0) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 1)])
        [(g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (nx 2 0)
        (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 1)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wFK20 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fK20_regs
  exact a_free (padF := fun _ => []) hfree hSr h (A := fK 2 0) (B := nx 2 0) (by decide) (p0 := 9)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) fK20_call fK20_free (by decide) (by decide) hr1 hr2 fK20_writes
        (by arith_dec)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`malloc(16)`** for the next term's key, from `nx 2 0` to `mA 2 1`. -/
theorem nx20_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (nx 2 0) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 1)])
        []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 (mA 2 1)
          (HMal rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 1)]) [] 50 16) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wNX20 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := nx20_regs
  exact a_mal (padF := fun _ => []) (A := nx 2 0) (B := mA 2 1) (σs := []) (j := 50) hmal hSr h (by decide)
    (p := 9) (by decide) rfl rfl hA (fun _ _ => blkIn_short (by decide) (by decide)) hm hpc nx20_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) nx20_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-! ### Lane 2, term 1: `prod(va[1], vb[1], 0)` -/

/-- **The key's buffer**, from `mA 2 1` to `kA 2 1`: a null block stops at `handle_alloc_error`. -/
theorem mA21_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mA 2 1) (HMal rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 1)])
        [] 50 16) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kA 2 1)
      (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 1)]) [(g' 50, 16)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMA21 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := mA 2 1) (B := kA 2 1) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (blkIn_short (by decide) (by decide)) hm hpc mA21_edge mA21_within (by decide) (fun q hq => nomatch hq)

/-- **The key `[min, max]` and `malloc(544)`**, from `kA 2 1` to `mB 2 1`: the key's columns the ghosts 55, 56. -/
theorem kA21_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kA 2 1) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 1)])
        [(g 50, 16)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (mB 2 1)
      (fun g d => HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 1)) (max (vB 1) (vA 1)) g)
          (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 1)]) [(g 50, 16)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKA21 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := kA21_regs
  have ea : ((kA 2 1).envAt k g st.data).vars 41 = BitVec.ofNat 64 (vA 1) := hA.p.2.1 10 (by omega)
  have eb : ((kA 2 1).envAt k g st.data).vars 44 = BitVec.ofNat 64 (vB 1) := hA.p.2.1 13 (by omega)
  exact a_mal (padF := fun g => [(g 50, 16)]) (A := kA 2 1) (B := mB 2 1)
    (σs := [(55, minV 44 41), (56, maxV 44 41)]) (j := 51) hmal hSr h (by decide) (by decide) rfl rfl hA
    (fun _ hL => mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) hL) hm hpc kA21_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) kA21_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => ⟨hg.gC fun i hi => ⟨by simp [exOf]; omega, by interval_cases i <;> rfl⟩, by
      show (minV 44 41).eval ((kA 2 1).envAt k g st.data) = _
      simp only [minV, Sym.eval, SBool.eval, ea, eb]
      decide, by
      show (maxV 44 41).eval ((kA 2 1).envAt k g st.data) = _
      simp only [maxV, Sym.eval, SBool.eval, ea, eb]
      decide⟩)

/-- **The leaf's block**, from `mB 2 1` to `kB 2 1`: a null block stops at `handle_alloc_error`. -/
theorem mB21_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mB 2 1) (HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 1)) (max (vB 1) (vA 1)) g)
        (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 1)]) [(g 50, 16)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kB 2 1)
      (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 1)) (max (vB 1) (vA 1)) g)
          (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 1)]) [(g' 50, 16), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMB21 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := mB 2 1) (B := kB 2 1) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc mB21_edge mB21_within
    (by decide) (fun q hq => nomatch hq)

/-- **The product and `add_scaled`**, from `kB 2 1` to `aS 2 1`: the accumulator lane 2's first 2 products. -/
theorem kB21_step (hp : Placed code k) (hads : AddScaledSpec rt Sr) (hSr : addScaledStack Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kB 2 1) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 1)) (max (vB 1) (vA 1)) g)
        (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 1)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (aS 2 1)
      (fun g2 d => Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 1)) (max (vB 1) (vA 1)) g)
          (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 2)]) [(g2 50, 16), (g2 51, 544)] g2 d) g' st') st := by
  have hS : 688 ≤ S := by unfold addScaledStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKB21 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := kB21_regs
  have hks : ([Sym.var 55, .var 56].map fun s => (s.eval ((kB 2 1).envAt k g st.data)).toNat) =
      [min (vB 1) (vA 1), max (vB 1) (vA 1)] := by
    show [(g 55).toNat, (g 56).toNat] = _
    rw [hA.p.2.1.2.1, hA.p.2.1.2.2]
    decide
  have := a_prod (r := (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 1)]))
      (rk := (rK op [(144, pS 0 3), (168, pS 1 5)])) (f := pS 2 1) (ks := [.var 55, .var 56]) hads hSr h
    (A := kB 2 1) (B := aS 2 1) (by decide) (by decide) (p := 11) (by decide) rfl rfl (FormRs.sum_sorted _) hA
    (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx) rfl rfl hm hpc
    kB21_call (by decide) (by decide) (by decide) hr1 hr2 hr3 kB21_un (by arith_dec) kB21_mv (by arith_dec) rfl
    kB21_inline kB21_len (acc_last (rk := (rK op [(144, pS 0 3), (168, pS 1 5)])) (pS_add_len 2 1 (by decide)))
    (by arith_dec) (by arith_dec) (fun _ => ⟨rfl, rfl⟩)
    (fun d2 hg => ⟨hg.1.gC fun i hi => ⟨by simp [exOf, accM]; omega, rfl⟩, hg.2⟩)
  rw [hks, term_prod, prod_comm (vB 1) (vA 1), pS_succ 2 1 (f := prod (vA 1) (vB 1) 0) rfl] at this
  exact this

/-- **`free` of the key's buffer**, from `aS 2 1` to `fK 2 1`; the product's root is its leaf, not null. -/
theorem aS21_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (aS 2 1) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 1)) (max (vB 1) (vA 1)) g)
        (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 2)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (fK 2 1)
      (fun g2 d => Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 2)])
          [(g2 51, 544)] g2 d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wAS21 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => absurd ((zero_test (.ptr 10 0) hc.1).mp rfl) ?_,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · show ((aS 2 1).envAt k g st.data).base 10 + BitVec.ofInt 64 0 ≠ 0
    rw [Env.base_eq (n := 544) (show ((aS 2 1).regions g)[10]? = some (g 51, 544) from rfl), BitVec.ofInt_ofNat,
      BitVec.add_zero]
    exact (hA.p.2.2.1 (g 51, 544) (by simp)).1
  obtain ⟨hr1, hr2⟩ := aS21_regs
  exact a_free (padF := fun g => [(g 51, 544)]) hfree hSr h (A := aS 2 1) (B := fK 2 1) (by decide) (p0 := 10)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) aS21_call aS21_free (by decide) (by decide) hr1 hr2 aS21_writes
        (by arith_dec)
    (fun d2 hg => hg.1.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`free` of the product's leaf**, from `fK 2 1` to `nx 2 1`. -/
theorem fK21_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (fK 2 1) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 2)])
        [(g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (nx 2 1)
        (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 2)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wFK21 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fK21_regs
  exact a_free (padF := fun _ => []) hfree hSr h (A := fK 2 1) (B := nx 2 1) (by decide) (p0 := 9)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) fK21_call fK21_free (by decide) (by decide) hr1 hr2 fK21_writes
        (by arith_dec)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`malloc(16)`** for the next term's key, from `nx 2 1` to `mA 2 2`. -/
theorem nx21_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (nx 2 1) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 2)])
        []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 (mA 2 2)
          (HMal rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 2)]) [] 50 16) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wNX21 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := nx21_regs
  exact a_mal (padF := fun _ => []) (A := nx 2 1) (B := mA 2 2) (σs := []) (j := 50) hmal hSr h (by decide)
    (p := 9) (by decide) rfl rfl hA (fun _ _ => blkIn_short (by decide) (by decide)) hm hpc nx21_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) nx21_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-! ### Lane 2, term 2: `prod(va[2], vb[0], 0)` -/

/-- **The key's buffer**, from `mA 2 2` to `kA 2 2`: a null block stops at `handle_alloc_error`. -/
theorem mA22_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mA 2 2) (HMal rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 2)])
        [] 50 16) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kA 2 2)
      (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 2)]) [(g' 50, 16)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMA22 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := mA 2 2) (B := kA 2 2) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (blkIn_short (by decide) (by decide)) hm hpc mA22_edge mA22_within (by decide) (fun q hq => nomatch hq)

/-- **The key `[min, max]` and `malloc(544)`**, from `kA 2 2` to `mB 2 2`: the key's columns the ghosts 55, 56. -/
theorem kA22_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kA 2 2) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 2)])
        [(g 50, 16)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (mB 2 2)
      (fun g d => HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 0) (vA 2)) (max (vB 0) (vA 2)) g)
          (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 2)]) [(g 50, 16)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKA22 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := kA22_regs
  have ea : ((kA 2 2).envAt k g st.data).vars 42 = BitVec.ofNat 64 (vA 2) := hA.p.2.1 11 (by omega)
  have eb : ((kA 2 2).envAt k g st.data).vars 43 = BitVec.ofNat 64 (vB 0) := hA.p.2.1 12 (by omega)
  exact a_mal (padF := fun g => [(g 50, 16)]) (A := kA 2 2) (B := mB 2 2)
    (σs := [(55, minV 43 42), (56, maxV 43 42)]) (j := 51) hmal hSr h (by decide) (by decide) rfl rfl hA
    (fun _ hL => mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) hL) hm hpc kA22_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) kA22_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => ⟨hg.gC fun i hi => ⟨by simp [exOf]; omega, by interval_cases i <;> rfl⟩, by
      show (minV 43 42).eval ((kA 2 2).envAt k g st.data) = _
      simp only [minV, Sym.eval, SBool.eval, ea, eb]
      decide, by
      show (maxV 43 42).eval ((kA 2 2).envAt k g st.data) = _
      simp only [maxV, Sym.eval, SBool.eval, ea, eb]
      decide⟩)

/-- **The leaf's block**, from `mB 2 2` to `kB 2 2`: a null block stops at `handle_alloc_error`. -/
theorem mB22_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mB 2 2) (HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 0) (vA 2)) (max (vB 0) (vA 2)) g)
        (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 2)]) [(g 50, 16)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kB 2 2)
      (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 0) (vA 2)) (max (vB 0) (vA 2)) g)
          (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 2)]) [(g' 50, 16), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMB22 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := mB 2 2) (B := kB 2 2) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc mB22_edge mB22_within
    (by decide) (fun q hq => nomatch hq)

/-- **The product and `add_scaled`**, from `kB 2 2` to `aS 2 2`: the accumulator lane 2's first 3 products. -/
theorem kB22_step (hp : Placed code k) (hads : AddScaledSpec rt Sr) (hSr : addScaledStack Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kB 2 2) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 0) (vA 2)) (max (vB 0) (vA 2)) g)
        (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 2)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (aS 2 2)
      (fun g2 d => Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 0) (vA 2)) (max (vB 0) (vA 2)) g)
          (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 3)]) [(g2 50, 16), (g2 51, 544)] g2 d) g' st') st := by
  have hS : 688 ≤ S := by unfold addScaledStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKB22 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := kB22_regs
  have hks : ([Sym.var 55, .var 56].map fun s => (s.eval ((kB 2 2).envAt k g st.data)).toNat) =
      [min (vB 0) (vA 2), max (vB 0) (vA 2)] := by
    show [(g 55).toNat, (g 56).toNat] = _
    rw [hA.p.2.1.2.1, hA.p.2.1.2.2]
    decide
  have := a_prod (r := (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 2)]))
      (rk := (rK op [(144, pS 0 3), (168, pS 1 5)])) (f := pS 2 2) (ks := [.var 55, .var 56]) hads hSr h
    (A := kB 2 2) (B := aS 2 2) (by decide) (by decide) (p := 11) (by decide) rfl rfl (FormRs.sum_sorted _) hA
    (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx) rfl rfl hm hpc
    kB22_call (by decide) (by decide) (by decide) hr1 hr2 hr3 kB22_un (by arith_dec) kB22_mv (by arith_dec) rfl
    kB22_inline kB22_len (acc_last (rk := (rK op [(144, pS 0 3), (168, pS 1 5)])) (pS_add_len 2 2 (by decide)))
    (by arith_dec) (by arith_dec) (fun _ => ⟨rfl, rfl⟩)
    (fun d2 hg => ⟨hg.1.gC fun i hi => ⟨by simp [exOf, accM]; omega, rfl⟩, hg.2⟩)
  rw [hks, term_prod, prod_comm (vB 0) (vA 2), pS_succ 2 2 (f := prod (vA 2) (vB 0) 0) rfl] at this
  exact this

/-- **`free` of the key's buffer**, from `aS 2 2` to `fK 2 2`; the product's root is its leaf, not null. -/
theorem aS22_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (aS 2 2) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 0) (vA 2)) (max (vB 0) (vA 2)) g)
        (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 3)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (fK 2 2)
      (fun g2 d => Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 3)])
          [(g2 51, 544)] g2 d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wAS22 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => absurd ((zero_test (.ptr 10 0) hc.1).mp rfl) ?_,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · show ((aS 2 2).envAt k g st.data).base 10 + BitVec.ofInt 64 0 ≠ 0
    rw [Env.base_eq (n := 544) (show ((aS 2 2).regions g)[10]? = some (g 51, 544) from rfl), BitVec.ofInt_ofNat,
      BitVec.add_zero]
    exact (hA.p.2.2.1 (g 51, 544) (by simp)).1
  obtain ⟨hr1, hr2⟩ := aS22_regs
  exact a_free (padF := fun g => [(g 51, 544)]) hfree hSr h (A := aS 2 2) (B := fK 2 2) (by decide) (p0 := 10)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) aS22_call aS22_free (by decide) (by decide) hr1 hr2 aS22_writes
        (by arith_dec)
    (fun d2 hg => hg.1.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`free` of the product's leaf**, from `fK 2 2` to `nx 2 2`. -/
theorem fK22_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (fK 2 2) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 3)])
        [(g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (nx 2 2)
        (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 3)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wFK22 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fK22_regs
  exact a_free (padF := fun _ => []) hfree hSr h (A := fK 2 2) (B := nx 2 2) (by decide) (p0 := 9)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) fK22_call fK22_free (by decide) (by decide) hr1 hr2 fK22_writes
        (by arith_dec)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`malloc(16)`** for the next term's key, from `nx 2 2` to `mA 2 3`. -/
theorem nx22_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (nx 2 2) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 3)])
        []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 (mA 2 3)
          (HMal rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 3)]) [] 50 16) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wNX22 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := nx22_regs
  exact a_mal (padF := fun _ => []) (A := nx 2 2) (B := mA 2 3) (σs := []) (j := 50) hmal hSr h (by decide)
    (p := 9) (by decide) rfl rfl hA (fun _ _ => blkIn_short (by decide) (by decide)) hm hpc nx22_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) nx22_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-! ### Lane 2, term 3: `prod(va[2], vb[2], 0)` -/

/-- **The key's buffer**, from `mA 2 3` to `kA 2 3`: a null block stops at `handle_alloc_error`. -/
theorem mA23_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mA 2 3) (HMal rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 3)])
        [] 50 16) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kA 2 3)
      (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 3)]) [(g' 50, 16)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMA23 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := mA 2 3) (B := kA 2 3) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (blkIn_short (by decide) (by decide)) hm hpc mA23_edge mA23_within (by decide) (fun q hq => nomatch hq)

/-- **The key `[min, max]` and `malloc(544)`**, from `kA 2 3` to `mB 2 3`: the key's columns the ghosts 55, 56. -/
theorem kA23_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kA 2 3) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 3)])
        [(g 50, 16)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (mB 2 3)
      (fun g d => HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 2)) (max (vB 2) (vA 2)) g)
          (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 3)]) [(g 50, 16)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKA23 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := kA23_regs
  have ea : ((kA 2 3).envAt k g st.data).vars 42 = BitVec.ofNat 64 (vA 2) := hA.p.2.1 11 (by omega)
  have eb : ((kA 2 3).envAt k g st.data).vars 45 = BitVec.ofNat 64 (vB 2) := hA.p.2.1 14 (by omega)
  exact a_mal (padF := fun g => [(g 50, 16)]) (A := kA 2 3) (B := mB 2 3)
    (σs := [(55, minV 45 42), (56, maxV 45 42)]) (j := 51) hmal hSr h (by decide) (by decide) rfl rfl hA
    (fun _ hL => mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) hL) hm hpc kA23_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) kA23_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => ⟨hg.gC fun i hi => ⟨by simp [exOf]; omega, by interval_cases i <;> rfl⟩, by
      show (minV 45 42).eval ((kA 2 3).envAt k g st.data) = _
      simp only [minV, Sym.eval, SBool.eval, ea, eb]
      decide, by
      show (maxV 45 42).eval ((kA 2 3).envAt k g st.data) = _
      simp only [maxV, Sym.eval, SBool.eval, ea, eb]
      decide⟩)

/-- **The leaf's block**, from `mB 2 3` to `kB 2 3`: a null block stops at `handle_alloc_error`. -/
theorem mB23_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mB 2 3) (HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 2)) (max (vB 2) (vA 2)) g)
        (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 3)]) [(g 50, 16)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kB 2 3)
      (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 2)) (max (vB 2) (vA 2)) g)
          (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 3)]) [(g' 50, 16), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMB23 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := mB 2 3) (B := kB 2 3) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc mB23_edge mB23_within
    (by decide) (fun q hq => nomatch hq)

/-- **The product and `add_scaled`**, from `kB 2 3` to `aS 2 3`: the accumulator lane 2's first 4 products. -/
theorem kB23_step (hp : Placed code k) (hads : AddScaledSpec rt Sr) (hSr : addScaledStack Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kB 2 3) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 2)) (max (vB 2) (vA 2)) g)
        (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 3)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (aS 2 3)
      (fun g2 d => Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 2)) (max (vB 2) (vA 2)) g)
          (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 4)]) [(g2 50, 16), (g2 51, 544)] g2 d) g' st') st := by
  have hS : 688 ≤ S := by unfold addScaledStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKB23 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := kB23_regs
  have hks : ([Sym.var 55, .var 56].map fun s => (s.eval ((kB 2 3).envAt k g st.data)).toNat) =
      [min (vB 2) (vA 2), max (vB 2) (vA 2)] := by
    show [(g 55).toNat, (g 56).toNat] = _
    rw [hA.p.2.1.2.1, hA.p.2.1.2.2]
    decide
  have := a_prod (r := (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 3)]))
      (rk := (rK op [(144, pS 0 3), (168, pS 1 5)])) (f := pS 2 3) (ks := [.var 55, .var 56]) hads hSr h
    (A := kB 2 3) (B := aS 2 3) (by decide) (by decide) (p := 11) (by decide) rfl rfl (FormRs.sum_sorted _) hA
    (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx) rfl rfl hm hpc
    kB23_call (by decide) (by decide) (by decide) hr1 hr2 hr3 kB23_un (by arith_dec) kB23_mv (by arith_dec) rfl
    kB23_inline kB23_len (acc_last (rk := (rK op [(144, pS 0 3), (168, pS 1 5)])) (pS_add_len 2 3 (by decide)))
    (by arith_dec) (by arith_dec) (fun _ => ⟨rfl, rfl⟩)
    (fun d2 hg => ⟨hg.1.gC fun i hi => ⟨by simp [exOf, accM]; omega, rfl⟩, hg.2⟩)
  rw [hks, term_prod, prod_comm (vB 2) (vA 2), pS_succ 2 3 (f := prod (vA 2) (vB 2) 0) rfl] at this
  exact this

/-- **`free` of the key's buffer**, from `aS 2 3` to `fK 2 3`; the product's root is its leaf, not null. -/
theorem aS23_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (aS 2 3) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 2)) (max (vB 2) (vA 2)) g)
        (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 4)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (fK 2 3)
      (fun g2 d => Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 4)])
          [(g2 51, 544)] g2 d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wAS23 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => absurd ((zero_test (.ptr 10 0) hc.1).mp rfl) ?_,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · show ((aS 2 3).envAt k g st.data).base 10 + BitVec.ofInt 64 0 ≠ 0
    rw [Env.base_eq (n := 544) (show ((aS 2 3).regions g)[10]? = some (g 51, 544) from rfl), BitVec.ofInt_ofNat,
      BitVec.add_zero]
    exact (hA.p.2.2.1 (g 51, 544) (by simp)).1
  obtain ⟨hr1, hr2⟩ := aS23_regs
  exact a_free (padF := fun g => [(g 51, 544)]) hfree hSr h (A := aS 2 3) (B := fK 2 3) (by decide) (p0 := 10)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) aS23_call aS23_free (by decide) (by decide) hr1 hr2 aS23_writes
        (by arith_dec)
    (fun d2 hg => hg.1.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`free` of the product's leaf**, from `fK 2 3` to `nx 2 3`. -/
theorem fK23_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (fK 2 3) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 4)])
        [(g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (nx 2 3)
        (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 4)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wFK23 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fK23_regs
  exact a_free (padF := fun _ => []) hfree hSr h (A := fK 2 3) (B := nx 2 3) (by decide) (p0 := 9)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) fK23_call fK23_free (by decide) (by decide) hr1 hr2 fK23_writes
        (by arith_dec)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **Lane 2's sum moved**, from `nx 2 3` to `t0`. -/
theorem nx23_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (nx 2 3) (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3), (168, pS 1 5), (40, pS 2 4)])
        []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 t0
        (Held rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 3), (64, pS 1 5), (88, pS 2 4)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wNX23 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have := a_moveRe h hS (A := nx 2 3) (B := t0) (by decide) (p := 9) (by decide) rfl (by decide)
    (fun _ h => nomatch h) hA (blkIn_short (by decide) (by decide)) hm hpc nx23_edge nx23_within (by decide)
    (by decide) nx23_writes (by arith_dec) (ρL 2) nx23_moved (by simp [ρL]) (by simp [ρL])
  simpa [ρL, Tables.GRecs.reloc] using this

end

end

end ProverAsm.Bus.X64.LayoutTables.Arith
