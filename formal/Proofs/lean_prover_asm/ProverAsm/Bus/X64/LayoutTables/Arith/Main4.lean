module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Main3
public import ProverAsm.Bus.X64.LayoutTables.Arith.W5
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Prod1

/-!
# `flushes_arith`: the two `memory_cols`

From `c6`: each `memory_cols(prod(fp, o, 0), cnt, &v)` (`o` `o_a` then `o_b`, `v` `va` then `vb`): the address's
key's buffer from `malloc(16)` (`c6_step`, `p12_step`), the key `[min(o, fp), max(o, fp)]` (the ghosts 55 and 56,
`KA`) and the leaf from `malloc(544)` (`n12_step`, `p13_step`), the address a record at the frame's 216
(`n13_step`), and the call (`d13_step`, `a_memCols`), at `c7`; then the same to `c8`, the branch on `multiply`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs usize_has minV)
open ProverX64V3Clmul.Verifier.LayoutFlushesArith

set_option Elab.async false

@[expose] public section

/-- The columns' indices. -/
abbrev cCa : Nat := colsAll.getD 5 0
abbrev cCb : Nat := colsAll.getD 6 0
abbrev cCc : Nat := colsAll.getD 7 0

/-- `va`'s and `vb`'s columns. -/
abbrev vaC : List Nat := [colsAll.getD 9 0, colsAll.getD 10 0, colsAll.getD 11 0]
abbrev vbC : List Nat := [colsAll.getD 12 0, colsAll.getD 13 0, colsAll.getD 14 0]

/-- The `Flushes` after each `memory_cols`, `op` the opcode. -/
abbrev flM1 (op : Nat) : FlushesRs := (flB op).memoryCols (prod cFp cOa 0) cCa vaC
abbrev flM2 (op : Nat) : FlushesRs := (flM1 op).memoryCols (prod cFp cOb 0) cCb vbC

/-- The records: the address a record at the frame's 216 (`rD13`, `rD15`), after each `memory_cols` (`rC7`, `rC8`). -/
abbrev rD13 (op : Nat) : GRecs := { rC6 op with fs := [(216, prod cFp cOa 0)] }
abbrev rC7 (op : Nat) : GRecs := { rA with fl := some (flM1 op) }
abbrev rD15 (op : Nat) : GRecs := { rC7 op with fs := [(216, prod cFp cOb 0)] }
abbrev rC8 (op : Nat) : GRecs := { rA with fl := some (flM2 op) }

/-- A two-column key's columns in the ghosts 55 and 56. -/
def KA (x y : Nat) (g : Nat → BitVec 64) : Prop := g 55 = BitVec.ofNat 64 x ∧ g 56 = BitVec.ofNat 64 y

/-- The columns' indices are words. -/
theorem colsAll_lt (n : Nat) : colsAll.getD n 0 < 2 ^ 64 := by
  have hall : ∀ x ∈ colsAll, x < 2 ^ 64 := by decide
  rw [List.getD_eq_getElem?_getD]
  cases h : colsAll[n]? with
  | none => simp
  | some x => exact hall x (List.mem_of_getElem? h)

/-- A one-entry form's term, the monomial `[min(a, b), max(a, b)]` with value `E::ONE`: `prod(a, b, 0)`. -/
theorem term_prod (a b : Nat) : FormRs.term [min a b, max a b] (eNew 1 0 0) = prod a b 0 := by
  show _ = FormRs.term [min a b, max a b] (gpowRs 0)
  rw [← Term.one_eq_gpow0]
  rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {mul : Bool} {m0 : MachineData}

/-- **`memory_cols`' columns and address height after a leaf**: the cut's words at the frame's `o` (ghosts from `j`)
the columns `xs`, the address's height word at the frame's 224 `0`. -/
theorem mc_args (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 A P g st) (hAs : Std A = true) {Sy : SState} {d1 : MachineData}
    (hm : Match (A.envAt k g st.data) Sy d1) {o j : Nat} (ho : o + 24 ≤ 696)
    (hw : (mcW o j).all (Tables.hasWord A Sy) = true) {xs : List Nat} (hxs : xs.length = 3)
    (hg : ∀ i (hi : i < 3), (g (j + i)).toNat = xs[i]) :
    NatsAt d1.dmem (off (frB 688 m0) o) xs ∧ UsizeAt d1.dmem (off (frB 688 m0) (216 + 8)) 0 := by
  have hb0 := ((std_cut h (ctx h hS) hA hAs).regsOk).frame' (k := k) (d := st.data)
  have hW := List.all_eq_true.mp hw
  refine ⟨fun i hi => ?_, usize_has hA hm (hW ⟨0, 224, 8, .lit 0⟩
    (List.mem_append_left _ (List.mem_singleton_self _))) hb0 (by show 224 + 8 ≤ 696; omega)⟩
  have hi3 : i < 3 := hxs ▸ hi
  have := usize_has hA hm (hW ⟨0, o + 8 * i, 8, .var (j + i)⟩
    (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi3, rfl⟩))) hb0
    (by show o + 8 * i + 8 ≤ 696; omega)
  rw [show (Sym.var (j + i)).eval (A.envAt k g st.data) = g (j + i) from rfl, hg i hi3] at this
  rw [Term.off_add]
  exact this

/-! ## `memory_cols(prod(fp, o_a, 0), cnt_a, &va)` -/

/-- **`malloc(16)`** for the address's key's buffer, from `c6` to `p12`. -/
theorem c6_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 c6 (Held rt σ0 m0 688 (GA 15) (rC6 op) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 p12 (HMal rt σ0 m0 688 (GA 15) (rC6 op) [] 50 16) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wC6 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := c6_regs
  exact a_mal (padF := fun _ => []) (A := c6) (B := p12) (σs := []) (j := 50) hmal hSr h (by decide) (p := 9)
    (by decide) rfl rfl hA (fun _ _ => blkIn_short (by decide) (by decide)) hm hpc c6_call (by decide) (by decide)
    hr1 hr2 (by decide) (by decide) c6_writes
    (fun q hq => (show ∀ q ∈ [(424, 48)], q.1 + q.2 ≤ 696 by decide) q hq) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `p12` to `n12`: a null block stops at `handle_alloc_error`. -/
theorem p12_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 p12 (HMal rt σ0 m0 688 (GA 15) (rC6 op) [] 50 16) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 n12
      (Held rt σ0 m0 688 (GA 15) (rC6 op) [(g' 50, 16)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wP12 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := p12) (B := n12) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := []) rfl (by decide) (by decide) fun x hx => hx) hm hpc p12_edge p12_within (by decide)
    (fun q hq => nomatch hq)

/-- **The key `[min(o, fp), max(o, fp)]` and `malloc(544)`**, from `n12` to `p13`: the key's columns the ghosts 55,
56. -/
theorem n12_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 n12 (Held rt σ0 m0 688 (GA 15) (rC6 op) [(g 50, 16)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 p13
      (fun g d => HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min cFp cOa) (max cFp cOa) g) (rC6 op)
          [(g 50, 16)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wN12 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := n12_regs
  have e32 : (n12.envAt k g st.data).vars 32 = BitVec.ofNat 64 cFp := hA.p.2.1 1 (by omega)
  have ex : (n12.envAt k g st.data).vars 33 = BitVec.ofNat 64 cOa := hA.p.2.1 2 (by omega)
  exact a_mal (padF := fun g => [(g 50, 16)]) (A := n12) (B := p13) (σs := [(55, minV 33 32), (56, maxA 33 32)])
    (j := 51) hmal hSr h (by decide) (by decide) rfl rfl hA
    (fun _ hL => mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) hL) hm hpc n12_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) n12_writes
    (fun q hq => (show ∀ q ∈ [(424, 48)], q.1 + q.2 ≤ 696 by decide) q hq) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => ⟨hg.gC fun i hi => ⟨by simp [exOf]; omega, by interval_cases i <;> rfl⟩, by
      show (minV 33 32).eval (n12.envAt k g st.data) = _
      simp only [minV, Sym.eval, SBool.eval, e32, ex]
      decide, by
      show (maxA 33 32).eval (n12.envAt k g st.data) = _
      simp only [maxA, Sym.eval, SBool.eval, e32, ex]
      decide⟩)

/-- **The block**, from `p13` to `n13`: a null block stops at `handle_alloc_error`. -/
theorem p13_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 p13 (HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min cFp cOa) (max cFp cOa) g) (rC6 op)
        [(g 50, 16)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 n13
      (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min cFp cOa) (max cFp cOa) g) (rC6 op)
          [(g' 50, 16), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wP13 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := p13) (B := n13) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc p13_edge p13_within (by decide)
    (fun q hq => nomatch hq)

/-- **The address `prod(fp, o, 0)` a record**, from `n13` to `d13`: the leaf writes the form at the frame's 216, the
edge drops regions 9 and 10. -/
theorem n13_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 n13 (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min cFp cOa) (max cFp cOa) g) (rC6 op)
        [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 d13
          (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min cFp cOa) (max cFp cOa) g) (rD13 op) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wN13 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hks : ([Sym.var 55, .var 56].map fun s => (s.eval (n13.envAt k g st.data)).toNat) =
      [min cFp cOa, max cFp cOa] := by
    show [(g 55).toNat, (g 56).toNat] = _
    rw [hA.p.2.1.2.1, hA.p.2.1.2.2]
    decide
  have := a_inline (A := n13) (B := d13) (pad0 := []) h hS (by decide) (p := 9) (by decide) rfl rfl hA
    (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc
    n13_edge n13_within (by decide) (by decide) n13_writes
        (fun q hq => (show ∀ q ∈ [(424, 48)], q.1 + q.2 ≤ 696 by decide) q hq)
    (o := 216) (rk := 9) (rl := 10) (n := 2)
    (by omega) rfl rfl (by decide) (by decide) (by simp) (ks := [.var 55, .var 56]) rfl n13_inline n13_len
    (by simpa using List.Perm.swap (g 51, 544) (g 50, 16) [])
  rw [hks, term_prod] at this
  exact this

/-- **`memory_cols(prod(fp, o_a, 0), cnt_a, &va)`**, from `d13` to `c7` (`a_memCols`). -/
theorem d13_step (hp : Placed code k) (hmc : MemoryColsSpec rt Sr) (hSr : memoryColsStack Sr 0 + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 d13 (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min cFp cOa) (max cFp cOa) g) (rD13 op)
        []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 c7
      (Held rt σ0 m0 688 (GA 15) (rC7 op) []) g' st') st := by
  have hS : 688 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wD13 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := d13_regs
  obtain ⟨hv, hH⟩ := mc_args h hS hA (by decide) hm (o := 512) (j := 40) (by omega) d13_words (xs := vaC) rfl
    fun i hi => by
      have := hA.p.2.1.1 (9 + i) (by omega)
      rw [show 31 + (9 + i) = 40 + i by omega] at this
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (colsAll_lt _)]
      interval_cases i <;> rfl
  have hrdx : (reg st1.data .rdx).toNat = cCa := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    show (g 36).toNat = _
    rw [hA.p.2.1.1 5 (by omega)]
    decide
  have hr8 : (reg st1.data .r8).toNat = (vaC).length := by
    rw [show reg st1.data .r8 = _ from hm.regs .r8 _ hr6]
    rfl
  exact a_memCols (r0 := rC6 op) (fs0 := []) (oa := 216) (oc := 512) (cs := vaC) hmc hSr h (A := d13) (B := c7)
    (by decide) (by decide) (p := 9) (by decide) rfl rfl rfl hA (blkIn_short (by decide) (by decide)) hm hpc
    (show ∀ w ∈ [(424, 48), (216, 24), (512, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 696 ∧ 0 < w.2 by decide)
    (show [(424, 48), (216, 24), (512, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1 by decide)
    d13_call (by decide) (by decide) d13_cov hr1 hr2 hr3 hr5 hrdx hr8 hv hH d13_writes
    (fun q hq => (show ∀ q ∈ [(424, 48), (216, 24)], q.1 + q.2 ≤ 696 by decide) q hq)
    (fun q hq => absurd hq List.not_mem_nil) (fun q hq => absurd hq List.not_mem_nil)
    fun d2 => hA.p.2.1.1.gC fun i hi => ⟨by simp [exOf], rfl⟩

/-! ## `memory_cols(prod(fp, o_b, 0), cnt_b, &vb)` -/

/-- **`malloc(16)`** for the address's key's buffer, from `c7` to `p14`. -/
theorem c7_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 c7 (Held rt σ0 m0 688 (GA 15) (rC7 op) []) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 p14 (HMal rt σ0 m0 688 (GA 15) (rC7 op) [] 50 16) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wC7 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := c7_regs
  exact a_mal (padF := fun _ => []) (A := c7) (B := p14) (σs := []) (j := 50) hmal hSr h (by decide) (p := 9)
    (by decide) rfl rfl hA (fun _ _ => blkIn_short (by decide) (by decide)) hm hpc c7_call (by decide) (by decide)
    hr1 hr2 (by decide) (by decide) c7_writes
    (fun q hq => (show ∀ q ∈ [(424, 48)], q.1 + q.2 ≤ 696 by decide) q hq) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => hg.gC fun i hi => ⟨by simp [exOf]; omega, rfl⟩)

/-- **The block**, from `p14` to `n14`: a null block stops at `handle_alloc_error`. -/
theorem p14_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 p14 (HMal rt σ0 m0 688 (GA 15) (rC7 op) [] 50 16) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 n14
      (Held rt σ0 m0 688 (GA 15) (rC7 op) [(g' 50, 16)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wP14 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  exact held_blk (A := p14) (B := n14) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := []) rfl (by decide) (by decide) fun x hx => hx) hm hpc p14_edge p14_within (by decide)
    (fun q hq => nomatch hq)

/-- **The key `[min(o, fp), max(o, fp)]` and `malloc(544)`**, from `n14` to `p15`: the key's columns the ghosts 55,
56. -/
theorem n14_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 n14 (Held rt σ0 m0 688 (GA 15) (rC7 op) [(g 50, 16)]) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k S σ0 m0 p15
      (fun g d => HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min cFp cOb) (max cFp cOb) g) (rC7 op)
          [(g 50, 16)] 51 544 g d) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wN14 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := n14_regs
  have e32 : (n14.envAt k g st.data).vars 32 = BitVec.ofNat 64 cFp := hA.p.2.1 1 (by omega)
  have ex : (n14.envAt k g st.data).vars 34 = BitVec.ofNat 64 cOb := hA.p.2.1 3 (by omega)
  exact a_mal (padF := fun g => [(g 50, 16)]) (A := n14) (B := p15) (σs := [(55, minV 34 32), (56, maxA 34 32)])
    (j := 51) hmal hSr h (by decide) (by decide) rfl rfl hA
    (fun _ hL => mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) hL) hm hpc n14_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) n14_writes
    (fun q hq => (show ∀ q ∈ [(424, 48)], q.1 + q.2 ≤ 696 by decide) q hq) (fun _ => rfl) (fun _ => rfl)
    (fun d2 hg => ⟨hg.gC fun i hi => ⟨by simp [exOf]; omega, by interval_cases i <;> rfl⟩, by
      show (minV 34 32).eval (n14.envAt k g st.data) = _
      simp only [minV, Sym.eval, SBool.eval, e32, ex]
      decide, by
      show (maxA 34 32).eval (n14.envAt k g st.data) = _
      simp only [maxA, Sym.eval, SBool.eval, e32, ex]
      decide⟩)

/-- **The block**, from `p15` to `n15`: a null block stops at `handle_alloc_error`. -/
theorem p15_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 p15 (HMal rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min cFp cOb) (max cFp cOb) g) (rC7 op)
        [(g 50, 16)] 51 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 n15
      (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min cFp cOb) (max cFp cOb) g) (rC7 op)
          [(g' 50, 16), (g' 51, 544)]) g' st') st := by
  have hC := ctx h hS
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wP15 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  exact held_blk (A := p15) (B := n15) hC rfl (by decide) rfl (by decide) (by decide) hA
    ((std_cut h hC hA (by decide)).regsOk) hA.p hnz
    (mk_blkIn (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc p15_edge p15_within (by decide)
    (fun q hq => nomatch hq)

/-- **The address `prod(fp, o, 0)` a record**, from `n15` to `d15`: the leaf writes the form at the frame's 216, the
edge drops regions 9 and 10. -/
theorem n15_step (hp : Placed code k) (h : FlushesArithPre rt S σ0 mul m0) (hS : 688 ≤ S) {op : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 n15 (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min cFp cOb) (max cFp cOb) g) (rC7 op)
        [(g 50, 16), (g 51, 544)]) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', AtA k S σ0 m0 d15
          (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min cFp cOb) (max cFp cOb) g) (rD15 op) []) g' st') st := by
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wN15 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hks : ([Sym.var 55, .var 56].map fun s => (s.eval (n15.envAt k g st.data)).toNat) =
      [min cFp cOb, max cFp cOb] := by
    show [(g 55).toNat, (g 56).toNat] = _
    rw [hA.p.2.1.2.1, hA.p.2.1.2.2]
    decide
  have := a_inline (A := n15) (B := d15) (pad0 := []) h hS (by decide) (p := 9) (by decide) rfl rfl hA
    (mk_blkIn (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => hx) hm hpc
    n15_edge n15_within (by decide) (by decide) n15_writes
        (fun q hq => (show ∀ q ∈ [(424, 48)], q.1 + q.2 ≤ 696 by decide) q hq)
    (o := 216) (rk := 9) (rl := 10) (n := 2)
    (by omega) rfl rfl (by decide) (by decide) (by simp) (ks := [.var 55, .var 56]) rfl n15_inline n15_len
    (by simpa using List.Perm.swap (g 51, 544) (g 50, 16) [])
  rw [hks, term_prod] at this
  exact this

/-- **`memory_cols(prod(fp, o_b, 0), cnt_b, &vb)`**, from `d15` to `c8` (`a_memCols`). -/
theorem d15_step (hp : Placed code k) (hmc : MemoryColsSpec rt Sr) (hSr : memoryColsStack Sr 0 + 688 ≤ S)
    (h : FlushesArithPre rt S σ0 mul m0) {op : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k S σ0 m0 d15 (Held rt σ0 m0 688 (fun g => GA 15 g ∧ KA (min cFp cOb) (max cFp cOb) g) (rD15 op)
        []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtA k S σ0 m0 c8
      (Held rt σ0 m0 688 (GA 15) (rC8 op) []) g' st') st := by
  have hS : 688 ≤ S := le_trans (Nat.le_add_left _ _) hSr
  refine At2.walk hp hA (cuts := cutsA) (jt := jt) wD15 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6⟩ := d15_regs
  obtain ⟨hv, hH⟩ := mc_args h hS hA (by decide) hm (o := 536) (j := 43) (by omega) d15_words (xs := vbC) rfl
    fun i hi => by
      have := hA.p.2.1.1 (12 + i) (by omega)
      rw [show 31 + (12 + i) = 43 + i by omega] at this
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (colsAll_lt _)]
      interval_cases i <;> rfl
  have hrdx : (reg st1.data .rdx).toNat = cCb := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]
    show (g 37).toNat = _
    rw [hA.p.2.1.1 6 (by omega)]
    decide
  have hr8 : (reg st1.data .r8).toNat = (vbC).length := by
    rw [show reg st1.data .r8 = _ from hm.regs .r8 _ hr6]
    rfl
  exact a_memCols (r0 := rC7 op) (fs0 := []) (oa := 216) (oc := 536) (cs := vbC) hmc hSr h (A := d15) (B := c8)
    (by decide) (by decide) (p := 9) (by decide) rfl rfl rfl hA (blkIn_short (by decide) (by decide)) hm hpc
    (show ∀ w ∈ [(424, 48), (216, 24), (536, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 696 ∧ 0 < w.2 by decide)
    (show [(424, 48), (216, 24), (536, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1 by decide)
    d15_call (by decide) (by decide) d15_cov hr1 hr2 hr3 hr5 hrdx hr8 hv hH d15_writes
    (fun q hq => (show ∀ q ∈ [(424, 48), (216, 24)], q.1 + q.2 ≤ 696 by decide) q hq)
    (fun q hq => absurd hq List.not_mem_nil) (fun q hq => absurd hq List.not_mem_nil)
    fun d2 => hA.p.2.1.1.gC fun i hi => ⟨by simp [exOf], rfl⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Arith
