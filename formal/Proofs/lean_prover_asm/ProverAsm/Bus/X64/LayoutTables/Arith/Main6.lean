module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Main5
public import ProverAsm.Bus.X64.LayoutTables.Arith.W7
public import ProverAsm.Bus.X64.LayoutTables.Arith.AddS

/-!
# `flushes_arith`: the multiply loop, lane 0

The multiply loop's records (`rK`: the `Flushes`, the finished lanes' sums at the frame's 144, 168, 192 and the
accumulator at 40, `pS i t` lane `i`'s first `t` products, of height `0`), the branch on `multiply` (`c8_step`) and
lane 0: per term, `malloc(16)` (`lh`, `nx`), its null test (`mA`), the key and `malloc(544)` (`kA`), the null test
(`mB`), the product and `add_scaled` (`kB`, `a_prod`), `free` of the key (`aS`) and of the leaf (`fK`). No walk
has a leaf at `panic_bounds_check` or `unwrap_failed`: the lanes' indices are the literal words of `TOWER_LANES`,
and the product dropped is a single leaf, its parent null.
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
/-- Lane `i`'s products, in `TOWER_LANES`' order. -/
def laneF (i : Nat) : List FormRs :=
  (towerLanesRs.getD i []).map fun (j, k) => prod (vaC.getD j 0) (vbC.getD k 0) 0

/-- Lane `i`'s first `t` products summed, as `Form::sum` adds them. -/
def pS (i t : Nat) : FormRs := FormRs.sum ((laneF i).take t)

/-- The offsets of height `0` in the multiply loop: the accumulator, the lanes' sums, `memory`'s `values`. -/
abbrev hzM : List Nat := [40, 144, 168, 192, 64, 88]

/-- The multiply loop's records: the `Flushes` after the two `memory_cols`, the forms `fs`. -/
abbrev rK (op : Nat) (fs : List (Nat × FormRs)) : GRecs := { rC8 op with fs := fs, hz := hzM }

/-- One more product. -/
theorem pS_succ (i t : Nat) {f : FormRs} (h : (laneF i)[t]? = some f) : (pS i t).add f = pS i (t + 1) := by
  unfold pS
  rw [List.take_add_one, h]
  simp [FormRs.sum, List.foldl_append]

/-- A sum of products has at most as many terms as products. -/
theorem pS_len (i t : Nat) : (pS i t).terms.length ≤ t := by
  have hall : ∀ f ∈ (laneF i).take t, f.terms.length ≤ 1 := fun f hf => by
    have hf' := List.mem_of_mem_take hf
    simp only [laneF, List.mem_map] at hf'
    obtain ⟨_, _, rfl⟩ := hf'
    simp [prod, FormRs.term]
  have key : ∀ (l : List FormRs) (acc : FormRs), (∀ f ∈ l, f.terms.length ≤ 1) →
      (l.foldl FormRs.add acc).terms.length ≤ acc.terms.length + l.length := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons x xs ih =>
      intro acc hl
      have h1 := ih (acc.add x) fun f hf => hl f (List.mem_cons_of_mem _ hf)
      have h2 := Tables.FormRs.add_length_le acc x
      have h3 := hl x List.mem_cons_self
      simp only [List.foldl_cons, List.length_cons]
      omega
  unfold pS FormRs.sum
  have := key _ {} hall
  have hl := List.length_take_le t (laneF i)
  have h0 : ({} : FormRs).terms.length = 0 := rfl
  omega

/-- The accumulator and one more product: at most eleven terms. -/
theorem pS_add_len (i t : Nat) (ht : t ≤ 5) {x : List Nat} {e : E} :
    ((pS i t).add (FormRs.term x e)).terms.length ≤ 11 :=
  le_trans (Tables.FormRs.add_length_le _ _) (by have := pS_len i t; simp [FormRs.term]; omega)

/-- `layout::prod` sorts its two columns. -/
theorem prod_comm (a b e : Nat) : prod a b e = prod b a e := by
  unfold prod
  rw [Nat.min_comm, Nat.max_comm]

/-- `cmpb $0, multiply` (the entry's DL, ghost 3): the branch on `multiply`. -/
theorem byte0_test [Kraken.Labels] (env : Env) {b : Bool}
    (h : (SBool.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.un .trunc .W32 (.var 3))) (.lit 0)).eval env = b) :
    b = ((env.vars 3).toNat % 256 == 0) := by
  rw [← h]
  show CmpOp.apply .eq .W8 (UnOp.apply (.bytes 0 1) .W64 (UnOp.apply .trunc .W32 (env.vars 3)))
    (BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, UnOp.apply, Sym.bytesOf, low, ext, Width.bits]
  have h1 : ∀ x y : BitVec 8, (x == y) = decide (x.toNat = y.toNat) := fun x y => by
    rw [beq_eq_decide]; exact decide_eq_decide.mpr ⟨fun h => h ▸ rfl, BitVec.eq_of_toNat_eq⟩
  rw [h1, beq_eq_decide]
  congr 1
  apply propext
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.pow_zero, Nat.mul_zero, Nat.div_one, Nat.zero_mod]
  constructor <;> intro hh <;> omega

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {mul : Bool} {m0 : MachineData}

/-- **The branch on `multiply`**, from `c8`: to `b0` without it, to the multiply loop (`lh 0`) with it. -/
theorem c8_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 c8 (Held rt σ0 m0 688 (GA 15) (rC8 op) []) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (mul = false ∧ ∃ g', AtA k S σ0 m0 b0 (Held rt σ0 m0 688 (GA 15) (rC8 op) []) g' st') ∨
      (mul = true ∧ ∃ g', AtA k S σ0 m0 (lh 0) (Held rt σ0 m0 688 (GA 15) (rC8 op) []) g' st')) st := by
  have e3 : ((c8.envAt k g st.data).vars 3).toNat % 256 = mul.toNat := by
    show (g 3).toNat % 256 = _
    rw [show g 3 = _ from hA.fixed.regs .rdx]
    exact h.2.1
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wC8 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨?_, g, ?_⟩),
      fun st1 ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨?_, g, ?_⟩), trivial⟩
  · have := byte0_test _ hc.1
    rw [e3] at this
    cases mul <;> simp_all
  · have := a_move h hS (A := c8) (B := b0) (by decide) (p := 9) (by decide) rfl (by decide)
      (fun _ h => nomatch h) hA (blkIn_short (by decide) (by decide)) hm hpc c8B_edge c8B_within (by decide)
      (by decide) c8B_writes (by arith_dec) id rfl (by simp) (by simp)
    rwa [reloc_id] at this
  · have := byte0_test _ hc.1
    rw [e3] at this
    cases mul <;> simp_all
  · have := a_move h hS (A := c8) (B := lh 0) (by decide) (p := 9) (by decide) rfl (by decide)
      (fun _ h => nomatch h) hA (blkIn_short (by decide) (by decide)) hm hpc c8L_edge c8L_within (by decide)
      (by decide) c8L_writes (by arith_dec) id rfl (by simp) (by simp)
    rwa [reloc_id] at this

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {mul : Bool} {m0 : MachineData}

/-! ## Lane 0 -/

/-- **Lane 0's first `malloc(16)`**, from `lh 0` to `mA 0 0`, the offsets of height `0` set (`hzM`). -/
theorem lh0_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (lh 0) (Held rt σ0 m0 688 (GA 15) (rC8 op) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 (mA 0 0) (HMal rt σ0 m0 688 (GA 15) (rK op []) [] 50 16) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wLH0 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := lh0_regs
  exact a_mal (padF := fun _ => []) (A := lh 0) (B := mA 0 0) (σs := []) (j := 50) hmal hSr h (by decide) (p := 9)
    (by decide) rfl rfl (hA.reP (hA.p.setHz (by simp [Tables.GRecs.HzOk])))
        (fun _ _ => blkIn_short (by decide) (by decide)) hm hpc lh0_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) lh0_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-! ### Lane 0, term 0: `prod(va[0], vb[0], 0)` -/

/-- **The key's buffer**, from `mA 0 0` to `kA 0 0`: a null block stops at `handle_alloc_error`. -/
theorem mA00_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mA 0 0) (HMal rt σ0 m0 688 (GA 15) (rK op []) [] 50 16) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kA 0 0)
      (Held rt σ0 m0 688 (GA 15) (rK op []) [(g' 50, 16)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMA00 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := mA 0 0) (B := kA 0 0) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (blkIn_short (by decide) (by decide)) hm hpc mA00_edge mA00_within (by decide) (fun q hq => nomatch hq)

/-- **The key `[min, max]` and `malloc(544)`**, from `kA 0 0` to `mB 0 0`: the key's columns the ghosts 55, 56. -/
theorem kA00_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kA 0 0) (Held rt σ0 m0 688 (GA 15) (rK op []) [(g 50, 16)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (mB 0 0)
      (fun g d => HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 0) (vA 0)) (max (vB 0) (vA 0)) g) (rK op [])
          [(g 50, 16)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKA00 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := kA00_regs
  have ea : ((kA 0 0).envAt k g st.data).vars 40 = BitVec.ofNat 64 (vA 0) := hA.p.2.1 9 (by omega)
  have eb : ((kA 0 0).envAt k g st.data).vars 43 = BitVec.ofNat 64 (vB 0) := hA.p.2.1 12 (by omega)
  exact a_mal (padF := fun g => [(g 50, 16)]) (A := kA 0 0) (B := mB 0 0)
    (σs := [(55, minV 43 40), (56, maxV 43 40)]) (j := 51) hmal hSr h (by decide) (by decide) rfl rfl hA
    (fun _ hL => mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) hL) hm hpc kA00_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) kA00_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => ⟨hg.gC fun i hi => ⟨by simp [exOf]; omega, by interval_cases i <;> rfl⟩, by
      show (minV 43 40).eval ((kA 0 0).envAt k g st.data) = _
      simp only [minV, Sym.eval, SBool.eval, ea, eb]
      decide, by
      show (maxV 43 40).eval ((kA 0 0).envAt k g st.data) = _
      simp only [maxV, Sym.eval, SBool.eval, ea, eb]
      decide⟩)

/-- **The leaf's block**, from `mB 0 0` to `kB 0 0`: a null block stops at `handle_alloc_error`. -/
theorem mB00_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mB 0 0) (HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 0) (vA 0)) (max (vB 0) (vA 0)) g)
        (rK op []) [(g 50, 16)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kB 0 0)
      (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 0) (vA 0)) (max (vB 0) (vA 0)) g) (rK op [])
          [(g' 50, 16), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMB00 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := mB 0 0) (B := kB 0 0) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc mB00_edge mB00_within
    (by decide) (fun q hq => nomatch hq)

/-- **The product and `add_scaled`**, from `kB 0 0` to `aS 0 0`: the accumulator lane 0's first 1 products. -/
theorem kB00_step (hp : Placed code k) (hads : AddScaledSpec rt Sr) (hSr : addScaledStack Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kB 0 0) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 0) (vA 0)) (max (vB 0) (vA 0)) g)
        (rK op []) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (aS 0 0)
      (fun g2 d => Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 0) (vA 0)) (max (vB 0) (vA 0)) g)
          (rK op [(40, pS 0 1)]) [(g2 50, 16), (g2 51, 544)] g2 d) g' st') st := by
  have hS : 688 ≤ S := by unfold addScaledStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKB00 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := kB00_regs
  have hks : ([Sym.var 55, .var 56].map fun s => (s.eval ((kB 0 0).envAt k g st.data)).toNat) =
      [min (vB 0) (vA 0), max (vB 0) (vA 0)] := by
    show [(g 55).toNat, (g 56).toNat] = _
    rw [hA.p.2.1.2.1, hA.p.2.1.2.2]
    decide
  have hb0 := ((std_cut h (ctx h hS) hA (by decide)).regsOk).frame' (k := k) (d := st.data)
  have hz0 := List.all_eq_true.mp kB00_acc0
  have u40 := usize_has hA hm (hz0 ⟨0, 40, 8, .lit 0⟩ (by decide)) hb0 (by decide)
  have u56 := usize_has hA hm (hz0 ⟨0, 56, 8, .lit 0⟩ (by decide)) hb0 (by decide)
  have := a_prod (r := (rK op [])) (rk := (rK op [])) (f := pS 0 0) (ks := [.var 55, .var 56]) hads hSr h (A := kB 0 0)
    (B := aS 0 0) (by decide) (by decide) (p := 11) (by decide) rfl rfl (FormRs.sum_sorted _) hA
    (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx) rfl rfl hm hpc
    kB00_call (by decide) (by decide) (by decide) hr1 hr2 hr3 kB00_un (by arith_dec) kB00_mv (by arith_dec) rfl
    kB00_inline kB00_len (acc_empty u40 u56 (pS_add_len 0 0 (by decide)))
    (by arith_dec) (by arith_dec) (fun _ => ⟨rfl, rfl⟩)
    (fun d2 hg => ⟨hg.1.gC fun i hi => ⟨by simp [exOf, accM]; omega, rfl⟩, hg.2⟩)
  rw [hks, term_prod, prod_comm (vB 0) (vA 0), pS_succ 0 0 (f := prod (vA 0) (vB 0) 0) rfl] at this
  exact this

/-- **`free` of the key's buffer**, from `aS 0 0` to `fK 0 0`; the product's root is its leaf, not null. -/
theorem aS00_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (aS 0 0) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 0) (vA 0)) (max (vB 0) (vA 0)) g)
        (rK op [(40, pS 0 1)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (fK 0 0)
      (fun g2 d => Held rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 1)]) [(g2 51, 544)] g2 d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wAS00 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => absurd ((zero_test (.ptr 10 0) hc.1).mp rfl) ?_,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · show ((aS 0 0).envAt k g st.data).base 10 + BitVec.ofInt 64 0 ≠ 0
    rw [Env.base_eq (n := 544) (show ((aS 0 0).regions g)[10]? = some (g 51, 544) from rfl), BitVec.ofInt_ofNat,
      BitVec.add_zero]
    exact (hA.p.2.2.1 (g 51, 544) (by simp)).1
  obtain ⟨hr1, hr2⟩ := aS00_regs
  exact a_free (padF := fun g => [(g 51, 544)]) hfree hSr h (A := aS 0 0) (B := fK 0 0) (by decide) (p0 := 10)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) aS00_call aS00_free (by decide) (by decide) hr1 hr2 aS00_writes
        (by arith_dec)
    (fun d2 hg => hg.1.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`free` of the product's leaf**, from `fK 0 0` to `nx 0 0`. -/
theorem fK00_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (fK 0 0) (Held rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 1)]) [(g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (nx 0 0)
        (Held rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 1)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wFK00 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fK00_regs
  exact a_free (padF := fun _ => []) hfree hSr h (A := fK 0 0) (B := nx 0 0) (by decide) (p0 := 9)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) fK00_call fK00_free (by decide) (by decide) hr1 hr2 fK00_writes
        (by arith_dec)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`malloc(16)`** for the next term's key, from `nx 0 0` to `mA 0 1`. -/
theorem nx00_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (nx 0 0) (Held rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 1)]) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 (mA 0 1) (HMal rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 1)]) [] 50 16) g' st') st :=
          by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wNX00 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := nx00_regs
  exact a_mal (padF := fun _ => []) (A := nx 0 0) (B := mA 0 1) (σs := []) (j := 50) hmal hSr h (by decide)
    (p := 9) (by decide) rfl rfl hA (fun _ _ => blkIn_short (by decide) (by decide)) hm hpc nx00_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) nx00_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-! ### Lane 0, term 1: `prod(va[1], vb[2], 0)` -/

/-- **The key's buffer**, from `mA 0 1` to `kA 0 1`: a null block stops at `handle_alloc_error`. -/
theorem mA01_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mA 0 1) (HMal rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 1)]) [] 50 16) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kA 0 1)
      (Held rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 1)]) [(g' 50, 16)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMA01 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := mA 0 1) (B := kA 0 1) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (blkIn_short (by decide) (by decide)) hm hpc mA01_edge mA01_within (by decide) (fun q hq => nomatch hq)

/-- **The key `[min, max]` and `malloc(544)`**, from `kA 0 1` to `mB 0 1`: the key's columns the ghosts 55, 56. -/
theorem kA01_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kA 0 1) (Held rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 1)]) [(g 50, 16)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (mB 0 1)
      (fun g d => HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 1)) (max (vB 2) (vA 1)) g)
          (rK op [(40, pS 0 1)]) [(g 50, 16)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKA01 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := kA01_regs
  have ea : ((kA 0 1).envAt k g st.data).vars 41 = BitVec.ofNat 64 (vA 1) := hA.p.2.1 10 (by omega)
  have eb : ((kA 0 1).envAt k g st.data).vars 45 = BitVec.ofNat 64 (vB 2) := hA.p.2.1 14 (by omega)
  exact a_mal (padF := fun g => [(g 50, 16)]) (A := kA 0 1) (B := mB 0 1)
    (σs := [(55, minV 45 41), (56, maxV 45 41)]) (j := 51) hmal hSr h (by decide) (by decide) rfl rfl hA
    (fun _ hL => mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) hL) hm hpc kA01_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) kA01_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => ⟨hg.gC fun i hi => ⟨by simp [exOf]; omega, by interval_cases i <;> rfl⟩, by
      show (minV 45 41).eval ((kA 0 1).envAt k g st.data) = _
      simp only [minV, Sym.eval, SBool.eval, ea, eb]
      decide, by
      show (maxV 45 41).eval ((kA 0 1).envAt k g st.data) = _
      simp only [maxV, Sym.eval, SBool.eval, ea, eb]
      decide⟩)

/-- **The leaf's block**, from `mB 0 1` to `kB 0 1`: a null block stops at `handle_alloc_error`. -/
theorem mB01_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mB 0 1) (HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 1)) (max (vB 2) (vA 1)) g)
        (rK op [(40, pS 0 1)]) [(g 50, 16)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kB 0 1)
      (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 1)) (max (vB 2) (vA 1)) g) (rK op [(40, pS 0 1)])
          [(g' 50, 16), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMB01 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := mB 0 1) (B := kB 0 1) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc mB01_edge mB01_within
    (by decide) (fun q hq => nomatch hq)

/-- **The product and `add_scaled`**, from `kB 0 1` to `aS 0 1`: the accumulator lane 0's first 2 products. -/
theorem kB01_step (hp : Placed code k) (hads : AddScaledSpec rt Sr) (hSr : addScaledStack Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kB 0 1) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 1)) (max (vB 2) (vA 1)) g)
        (rK op [(40, pS 0 1)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (aS 0 1)
      (fun g2 d => Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 1)) (max (vB 2) (vA 1)) g)
          (rK op [(40, pS 0 2)]) [(g2 50, 16), (g2 51, 544)] g2 d) g' st') st := by
  have hS : 688 ≤ S := by unfold addScaledStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKB01 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := kB01_regs
  have hks : ([Sym.var 55, .var 56].map fun s => (s.eval ((kB 0 1).envAt k g st.data)).toNat) =
      [min (vB 2) (vA 1), max (vB 2) (vA 1)] := by
    show [(g 55).toNat, (g 56).toNat] = _
    rw [hA.p.2.1.2.1, hA.p.2.1.2.2]
    decide
  have := a_prod (r := (rK op [(40, pS 0 1)])) (rk := (rK op [])) (f := pS 0 1) (ks := [.var 55, .var 56]) hads hSr h
    (A := kB 0 1) (B := aS 0 1) (by decide) (by decide) (p := 11) (by decide) rfl rfl (FormRs.sum_sorted _) hA
    (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx) rfl rfl hm hpc
    kB01_call (by decide) (by decide) (by decide) hr1 hr2 hr3 kB01_un (by arith_dec) kB01_mv (by arith_dec) rfl
    kB01_inline kB01_len (acc_last (rk := (rK op [])) (pS_add_len 0 1 (by decide)))
    (by arith_dec) (by arith_dec) (fun _ => ⟨rfl, rfl⟩)
    (fun d2 hg => ⟨hg.1.gC fun i hi => ⟨by simp [exOf, accM]; omega, rfl⟩, hg.2⟩)
  rw [hks, term_prod, prod_comm (vB 2) (vA 1), pS_succ 0 1 (f := prod (vA 1) (vB 2) 0) rfl] at this
  exact this

/-- **`free` of the key's buffer**, from `aS 0 1` to `fK 0 1`; the product's root is its leaf, not null. -/
theorem aS01_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (aS 0 1) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 2) (vA 1)) (max (vB 2) (vA 1)) g)
        (rK op [(40, pS 0 2)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (fK 0 1)
      (fun g2 d => Held rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 2)]) [(g2 51, 544)] g2 d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wAS01 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => absurd ((zero_test (.ptr 10 0) hc.1).mp rfl) ?_,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · show ((aS 0 1).envAt k g st.data).base 10 + BitVec.ofInt 64 0 ≠ 0
    rw [Env.base_eq (n := 544) (show ((aS 0 1).regions g)[10]? = some (g 51, 544) from rfl), BitVec.ofInt_ofNat,
      BitVec.add_zero]
    exact (hA.p.2.2.1 (g 51, 544) (by simp)).1
  obtain ⟨hr1, hr2⟩ := aS01_regs
  exact a_free (padF := fun g => [(g 51, 544)]) hfree hSr h (A := aS 0 1) (B := fK 0 1) (by decide) (p0 := 10)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) aS01_call aS01_free (by decide) (by decide) hr1 hr2 aS01_writes
        (by arith_dec)
    (fun d2 hg => hg.1.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`free` of the product's leaf**, from `fK 0 1` to `nx 0 1`. -/
theorem fK01_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (fK 0 1) (Held rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 2)]) [(g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (nx 0 1)
        (Held rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 2)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wFK01 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fK01_regs
  exact a_free (padF := fun _ => []) hfree hSr h (A := fK 0 1) (B := nx 0 1) (by decide) (p0 := 9)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) fK01_call fK01_free (by decide) (by decide) hr1 hr2 fK01_writes
        (by arith_dec)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`malloc(16)`** for the next term's key, from `nx 0 1` to `mA 0 2`. -/
theorem nx01_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (nx 0 1) (Held rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 2)]) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 (mA 0 2) (HMal rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 2)]) [] 50 16) g' st') st :=
          by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wNX01 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := nx01_regs
  exact a_mal (padF := fun _ => []) (A := nx 0 1) (B := mA 0 2) (σs := []) (j := 50) hmal hSr h (by decide)
    (p := 9) (by decide) rfl rfl hA (fun _ _ => blkIn_short (by decide) (by decide)) hm hpc nx01_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) nx01_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-! ### Lane 0, term 2: `prod(va[2], vb[1], 0)` -/

/-- **The key's buffer**, from `mA 0 2` to `kA 0 2`: a null block stops at `handle_alloc_error`. -/
theorem mA02_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mA 0 2) (HMal rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 2)]) [] 50 16) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kA 0 2)
      (Held rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 2)]) [(g' 50, 16)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMA02 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := mA 0 2) (B := kA 0 2) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (blkIn_short (by decide) (by decide)) hm hpc mA02_edge mA02_within (by decide) (fun q hq => nomatch hq)

/-- **The key `[min, max]` and `malloc(544)`**, from `kA 0 2` to `mB 0 2`: the key's columns the ghosts 55, 56. -/
theorem kA02_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kA 0 2) (Held rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 2)]) [(g 50, 16)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (mB 0 2)
      (fun g d => HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 2)) (max (vB 1) (vA 2)) g)
          (rK op [(40, pS 0 2)]) [(g 50, 16)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKA02 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := kA02_regs
  have ea : ((kA 0 2).envAt k g st.data).vars 42 = BitVec.ofNat 64 (vA 2) := hA.p.2.1 11 (by omega)
  have eb : ((kA 0 2).envAt k g st.data).vars 44 = BitVec.ofNat 64 (vB 1) := hA.p.2.1 13 (by omega)
  exact a_mal (padF := fun g => [(g 50, 16)]) (A := kA 0 2) (B := mB 0 2)
    (σs := [(55, minV 44 42), (56, maxV 44 42)]) (j := 51) hmal hSr h (by decide) (by decide) rfl rfl hA
    (fun _ hL => mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) hL) hm hpc kA02_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) kA02_writes (by arith_dec) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => ⟨hg.gC fun i hi => ⟨by simp [exOf]; omega, by interval_cases i <;> rfl⟩, by
      show (minV 44 42).eval ((kA 0 2).envAt k g st.data) = _
      simp only [minV, Sym.eval, SBool.eval, ea, eb]
      decide, by
      show (maxV 44 42).eval ((kA 0 2).envAt k g st.data) = _
      simp only [maxV, Sym.eval, SBool.eval, ea, eb]
      decide⟩)

/-- **The leaf's block**, from `mB 0 2` to `kB 0 2`: a null block stops at `handle_alloc_error`. -/
theorem mB02_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (mB 0 2) (HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 2)) (max (vB 1) (vA 2)) g)
        (rK op [(40, pS 0 2)]) [(g 50, 16)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (kB 0 2)
      (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 2)) (max (vB 1) (vA 2)) g) (rK op [(40, pS 0 2)])
          [(g' 50, 16), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wMB02 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := mB 0 2) (B := kB 0 2) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc mB02_edge mB02_within
    (by decide) (fun q hq => nomatch hq)

/-- **The product and `add_scaled`**, from `kB 0 2` to `aS 0 2`: the accumulator lane 0's first 3 products. -/
theorem kB02_step (hp : Placed code k) (hads : AddScaledSpec rt Sr) (hSr : addScaledStack Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (kB 0 2) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 2)) (max (vB 1) (vA 2)) g)
        (rK op [(40, pS 0 2)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 (aS 0 2)
      (fun g2 d => Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 2)) (max (vB 1) (vA 2)) g)
          (rK op [(40, pS 0 3)]) [(g2 50, 16), (g2 51, 544)] g2 d) g' st') st := by
  have hS : 688 ≤ S := by unfold addScaledStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wKB02 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3⟩ := kB02_regs
  have hks : ([Sym.var 55, .var 56].map fun s => (s.eval ((kB 0 2).envAt k g st.data)).toNat) =
      [min (vB 1) (vA 2), max (vB 1) (vA 2)] := by
    show [(g 55).toNat, (g 56).toNat] = _
    rw [hA.p.2.1.2.1, hA.p.2.1.2.2]
    decide
  have := a_prod (r := (rK op [(40, pS 0 2)])) (rk := (rK op [])) (f := pS 0 2) (ks := [.var 55, .var 56]) hads hSr h
    (A := kB 0 2) (B := aS 0 2) (by decide) (by decide) (p := 11) (by decide) rfl rfl (FormRs.sum_sorted _) hA
    (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx) rfl rfl hm hpc
    kB02_call (by decide) (by decide) (by decide) hr1 hr2 hr3 kB02_un (by arith_dec) kB02_mv (by arith_dec) rfl
    kB02_inline kB02_len (acc_last (rk := (rK op [])) (pS_add_len 0 2 (by decide)))
    (by arith_dec) (by arith_dec) (fun _ => ⟨rfl, rfl⟩)
    (fun d2 hg => ⟨hg.1.gC fun i hi => ⟨by simp [exOf, accM]; omega, rfl⟩, hg.2⟩)
  rw [hks, term_prod, prod_comm (vB 1) (vA 2), pS_succ 0 2 (f := prod (vA 2) (vB 1) 0) rfl] at this
  exact this

/-- **`free` of the key's buffer**, from `aS 0 2` to `fK 0 2`; the product's root is its leaf, not null. -/
theorem aS02_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (aS 0 2) (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min (vB 1) (vA 2)) (max (vB 1) (vA 2)) g)
        (rK op [(40, pS 0 3)]) [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (fK 0 2)
      (fun g2 d => Held rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 3)]) [(g2 51, 544)] g2 d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wAS02 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => absurd ((zero_test (.ptr 10 0) hc.1).mp rfl) ?_,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · show ((aS 0 2).envAt k g st.data).base 10 + BitVec.ofInt 64 0 ≠ 0
    rw [Env.base_eq (n := 544) (show ((aS 0 2).regions g)[10]? = some (g 51, 544) from rfl), BitVec.ofInt_ofNat,
      BitVec.add_zero]
    exact (hA.p.2.2.1 (g 51, 544) (by simp)).1
  obtain ⟨hr1, hr2⟩ := aS02_regs
  exact a_free (padF := fun g => [(g 51, 544)]) hfree hSr h (A := aS 0 2) (B := fK 0 2) (by decide) (p0 := 10)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) aS02_call aS02_free (by decide) (by decide) hr1 hr2 aS02_writes
        (by arith_dec)
    (fun d2 hg => hg.1.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **`free` of the product's leaf**, from `fK 0 2` to `nx 0 2`. -/
theorem fK02_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (fK 0 2) (Held rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 3)]) [(g 51, 544)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (nx 0 2)
        (Held rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 3)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wFK02 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := fK02_regs
  exact a_free (padF := fun _ => []) hfree hSr h (A := fK 0 2) (B := nx 0 2) (by decide) (p0 := 9)
    (by decide) rfl rfl hA (mk_blkIn (bl := [(51, 544)]) rfl (by decide) (by decide) fun x hx => hx)
    hm hpc (rb := 9) rfl (by simp) fK02_call fK02_free (by decide) (by decide) hr1 hr2 fK02_writes
        (by arith_dec)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf], rfl⟩) (fun _ => (List.erase_cons_head _ _).symm)

/-- **Lane 0's sum moved**, from `nx 0 2` to `(lh 1)`. -/
theorem nx02_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 (nx 0 2) (Held rt σ0 m0 688 (GA 15) (rK op [(40, pS 0 3)]) []) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 (lh 1)
        (Held rt σ0 m0 688 (GA 15) (rK op [(144, pS 0 3)]) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wNX02 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have := a_moveRe h hS (A := nx 0 2) (B := (lh 1)) (by decide) (p := 9) (by decide) rfl (by decide)
    (fun _ h => nomatch h) hA (blkIn_short (by decide) (by decide)) hm hpc nx02_edge nx02_within (by decide)
    (by decide) nx02_writes (by arith_dec) (ρL 0) nx02_moved (by simp [ρL]) (by simp [ρL])
  simpa [ρL, Tables.GRecs.reloc] using this

end

end

end ProverAsm.Bus.X64.LayoutTables.Arith
