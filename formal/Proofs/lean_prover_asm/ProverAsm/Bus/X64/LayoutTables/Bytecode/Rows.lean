module

public import ProverAsm.Bus.X64.LayoutTables.Bytecode.Vecs
public import ProverAsm.Bus.X64.LayoutTables.Bytecode.W3
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Col2

/-!
# `Flushes::bytecode`: the two rows

From `d0`, the suffix the only record: `prefix` at the frame's 40 and 64 (`d0_step` to `d7_step`), `col(count, 1)` at
208 (`d8_step`), the push row at 184 (`f1_step`), `col(count, 0)` at 8 (`f2_step` to `f6_step`), the pull row at 232
(`f7_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Bytecode

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Memory
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP hasWord wroteLen usize_has col_term formW leafW
  keyW inline_form)
open ProverAsm.Statement.TranscriptTier (stackRegion)
open ProverX64V3Clmul.Verifier.FlushesBytecode

set_option Elab.async false

@[expose] public section

/-- The records' bytes on the frame, whatever the forms. -/
local macro "recsIn" : term => `(by simp [RecsIn, Tables.GRecs.recs])

/-- `prefix`'s two records. -/
abbrev pfx (m0 : MachineData) : List (Nat × FormRs) :=
  [(40, constant (eNew 4 0 0)), (64, col (reg m0 .rsi).toNat 0)]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F N H : Nat} {σ0 σ : RtState} {bP bL : Buf} {lP lL : Nat}
  {ops : List FormRs} {so : FormsShape} {m0 : MachineData}

/-- **A one-term form built inline made a record, the form records moved** by the same leaf (`a_inline`, `ρ` where each
goes). -/
theorem a_inline_mv (hC : Ctx F S [] σ0 m0) {A B : Cut2} {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    (hBb : B.bounds = []) {P : (Nat → BitVec 64) → Prop} {r : GRecs} {pad pad0 : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k F S σ0 m0 A (Held rt σ0 m0 F P r pad) g st)
    (hstd : RegsOk F N σ0 S m0 A g) (hbl : BlkIn N A g pad)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 [] A B p Sy lim = true)
    (hwo : WriteOk N [] A lim = true) (hcv : (A.dirty ++ lim).all (coveredP [] [] A B N) = true)
    (hun : (({ r with fs := [] } : GRecs).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec : RecsIn F { r with fs := [] }) (ρ : Nat → Nat)
    (hmv : ((r.fs.map Prod.fst).all fun o => movedRe A Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ r.fs, q.1 + 24 ≤ F + 8 ∧ ρ q.1 + 24 ≤ F + 8) (hz : ∀ q ∈ r.fs, ρ q.1 ∈ r.hz → q.1 ∈ r.hz)
    {o rk rl n : Nat} {bk bl : BitVec 64} (ho : o + 24 ≤ F + 8) (hbk : (A.regions g)[rk]? = some (bk, 8 * n))
    (hblr : (A.regions g)[rl]? = some (bl, 544)) (hn : n < 2 ^ 63) (hn0 : n ≠ 0) (hpk : (bk, 8 * n) ∈ pad)
    {ks : List Sym} (hks : ks.length = n)
    (hwr : (formW o rl ++ (leafW rl rk n).take 7 ++ keyW rk ks).all (hasWord A Sy) = true)
    (hlen : wroteLen Sy rl = true) (hp : pad.Perm ([(bl, 544), (bk, 8 * n)] ++ pad0)) :
    AtF k F S σ0 m0 B (Held rt σ0 m0 F P
      { r.reloc ρ with fs := (r.fs.map fun q => (ρ q.1, q.2)) ++
        [(o, .term (ks.map fun s => (s.eval (A.envAt k g st.data)).toNat) (eNew 1 0 0))] } pad0) g st' := by
  have hF := Held.leafRe hC hA hA.p hstd hbl hm (edgeOk2_within hok) hwo hun hrec ρ hmv hfr hz
  obtain ⟨hbk0, hbk8⟩ := hF.2.2.1 _ hpk
  have hform := inline_form hA hm (hstd.frame' (k := k) (d := st.data)) (o := o) ho (rk := rk) (rl := rl) (n := n) hbk
    hblr hn hbk0 hbk8 hks hwr hlen
  have hfb : formBlocks (some (Node.mk bl [(⟨n, bk⟩, ks.map fun s => (s.eval (A.envAt k g st.data)).toNat,
      eNew 1 0 0)] [])) = [(bl, 544), (bk, 8 * n)] := Term.leaf_blocks _ _ hn0 _
  have hF2 := hF.addForm (o := o) (by rw [hfb]; exact hp) hform fun _ => height0 hA hm hstd ho
    (List.all_eq_true.mp hwr ⟨0, o + 8, 8, .lit 0⟩
      (List.mem_append_left _ (List.mem_append_left _ (by simp [formW]))))
  obtain ⟨-, -, -, σ, s, -, -, hnb, -⟩ := hA.p
  exact held_edge hBl hBal hA hnb (Arith.blkIn_mono hbl fun x hx => List.mem_append_left _ hx) hm hpc hok hcv
    (fun q hq => by rw [hBb] at hq; cases hq) hF2

/-- The records' facts at a cut of the second part, no block being filled. -/
abbrev HR (rt : Runtime) (σ0 : RtState) (so : FormsShape) (m0 : MachineData) (r : GRecs) :
    (Nat → BitVec 64) → MachineData → Prop := Held rt (σC σ0 so) m0 304 (fun _ => True) r []

/-! ## `prefix` -/

/-- **`malloc(544)`**, from `d0` to `d1`: the constant's leaf null or a new block. -/
theorem d0_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 304 ≤ S)
    (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S (σC σ0 so) m0 d0 (HR rt σ0 so m0 (r3 m0 ops [])) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 304 S (σC σ0 so) m0 d1
      (HMal rt (σC σ0 so) m0 304 (fun _ => True) (r3 m0 ops []) [] 52 544) g' st') st := by
  have hS : 304 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wD0 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := d0_regs
  exact a_mal (padF := fun _ => []) (A := d0) (B := d1) (σs := []) (j := 52) (N := 7) (p := 7) hmal (ctxC h hS) hSr
    (by decide) rfl rfl hA (regsC h hS hA (by decide)) (fun _ _ => blkIn_none (by decide) rfl) hm hpc d0_call
    (by decide) (by decide) hr1 hr2 (by decide) (by decide) d0_writes recsIn (fun _ => rfl) (fun _ => rfl)
    (fun _ hg => hg)

/-- **The constant's leaf**, from `d1` to `d2`: a null block stops at `handle_alloc_error`; a block is region 7. -/
theorem d1_step (hp : Placed code k) (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k 304 S (σC σ0 so) m0 d1
      (HMal rt (σC σ0 so) m0 304 (fun _ => True) (r3 m0 ops []) [] 52 544) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 304 S (σC σ0 so) m0 d2
      (fun g d => Held rt (σC σ0 so) m0 304 (fun _ => True) (r3 m0 ops []) [(g 52, 544)] g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wD1 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  have hnz : g 52 ≠ 0 := fun h0 => by
    have := (zero_test (.var 52) hc.1).mpr h0
    cases this
  have hB := held_blk (A := d1) (B := d2) (ctxC h hS) rfl (by decide) rfl (by decide) (by decide) hA
    (regsC h hS hA (by decide)) hA.p hnz (blkIn_none (by decide) rfl) hm hpc d1_edge d1_within
    (by decide) (lcpi_ok h hA (by decide) (by decide))
  exact ⟨_, hB.reP hB.p⟩

/-- **`constant(SEP_BYTECODE)` a record** at the frame's 8, from `d2` to `d3`. -/
theorem d2_step (hp : Placed code k) (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k 304 S (σC σ0 so) m0 d2
      (fun g d => Held rt (σC σ0 so) m0 304 (fun _ => True) (r3 m0 ops []) [(g 52, 544)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 304 S (σC σ0 so) m0 d3
      (HR rt σ0 so m0 (r3 m0 ops [(8, constant (eNew 4 0 0))])) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wD2 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨gOf [] (d2.envAt k g st.data), ?_⟩, trivial⟩
  exact a_const (A := d2) (B := d3) (N := 7) (p := 7) (P := fun _ => True) (r := r3 m0 ops [])
    (pad := [(g 52, 544)]) (pad0 := []) (ctxC h hS) (by decide) rfl rfl
    (hA.reP hA.p) (regsC h hS hA (by decide))
    (mk_blkIn (rs0 := rs1) (bl := [(52, 544)]) rfl rfl (by decide) (by decide) fun x hx => hx) hm hpc
    (σs := []) d2_edge (edgeOk2_within d2_edge) (by decide) (by decide +kernel) d2_writes recsIn (o := 8) (rl := 7)
    (by decide) rfl (eNew 4 0 0) (4, 0, 0) (by decide) (by decide) (by decide) d2_const d2_len (by simp)
    fun _ => trivial

/-- The records from `d3` to `d7`. -/
abbrev r4 (m0 : MachineData) (ops : List FormRs) : GRecs := r3 m0 ops [(8, constant (eNew 4 0 0))]

/-- **`malloc(8)`**, from `d3` to `d4`: `col(pc, 0)`'s key's buffer null or a new block. -/
theorem d3_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 304 ≤ S)
    (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S (σC σ0 so) m0 d3 (HR rt σ0 so m0 (r4 m0 ops)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 304 S (σC σ0 so) m0 d4
      (HMal rt (σC σ0 so) m0 304 (fun _ => True) (r4 m0 ops) [] 53 8) g' st') st := by
  have hS : 304 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wD3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := d3_regs
  exact a_mal (padF := fun _ => []) (A := d3) (B := d4) (σs := []) (j := 53) (N := 7) (p := 7) hmal (ctxC h hS) hSr
    (by decide) rfl rfl hA (regsC h hS hA (by decide)) (fun _ _ => blkIn_none (by decide) rfl) hm hpc d3_call
    (by decide) (by decide) hr1 hr2 (by decide) (by decide) d3_writes recsIn (fun _ => rfl) (fun _ => rfl)
    (fun _ hg => hg)

/-- **The key's buffer**, from `d4` to `d5`: a null block stops; a block is region 7. -/
theorem d4_step (hp : Placed code k) (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k 304 S (σC σ0 so) m0 d4
      (HMal rt (σC σ0 so) m0 304 (fun _ => True) (r4 m0 ops) [] 53 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 304 S (σC σ0 so) m0 d5
      (fun g d => Held rt (σC σ0 so) m0 304 (fun _ => True) (r4 m0 ops) [(g 53, 8)] g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wD4 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  have hnz : g 53 ≠ 0 := fun h0 => by
    have := (zero_test (.var 53) hc.1).mpr h0
    cases this
  have hB := held_blk (A := d4) (B := d5) (ctxC h hS) rfl (by decide) rfl (by decide) (by decide) hA
    (regsC h hS hA (by decide)) hA.p hnz (blkIn_none (by decide) rfl) hm hpc d4_edge d4_within
    (by decide) nofun
  exact ⟨_, hB.reP hB.p⟩

/-- **The key `[pc]` and `malloc(544)`**, from `d5` to `d6`: the leaf null or a new block. -/
theorem d5_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 304 ≤ S)
    (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S (σC σ0 so) m0 d5
      (fun g d => Held rt (σC σ0 so) m0 304 (fun _ => True) (r4 m0 ops) [(g 53, 8)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 304 S (σC σ0 so) m0 d6
      (fun g d => HMal rt (σC σ0 so) m0 304 (fun _ => True) (r4 m0 ops) [(g 53, 8)] 54 544 g d) g' st') st := by
  have hS : 304 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wD5 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := d5_regs
  exact a_mal (padF := fun g => [(g 53, 8)]) (A := d5) (B := d6) (σs := []) (j := 54) (N := 7) (p := 8)
    (P := fun _ => True) (r := r4 m0 ops) hmal (ctxC h hS) hSr
    (by decide) rfl rfl (hA.reP hA.p) (regsC h hS hA (by decide))
    (fun _ hL => mk_blkIn (rs0 := rs1) (bl := [(53, 8)]) rfl rfl (by decide) (by decide) hL) hm hpc d5_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) d5_writes recsIn (fun _ => rfl) (fun _ => rfl) (fun _ hg => hg)

/-- **The leaf**, from `d6` to `d7`: a null block stops; a block is region 8. -/
theorem d6_step (hp : Placed code k) (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k 304 S (σC σ0 so) m0 d6
      (fun g d => HMal rt (σC σ0 so) m0 304 (fun _ => True) (r4 m0 ops) [(g 53, 8)] 54 544 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 304 S (σC σ0 so) m0 d7
      (fun g d => Held rt (σC σ0 so) m0 304 (fun _ => True) (r4 m0 ops) [(g 53, 8), (g 54, 544)] g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wD6 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  have hnz : g 54 ≠ 0 := fun h0 => by
    have := (zero_test (.var 54) hc.1).mpr h0
    cases this
  have hB := held_blk (A := d6) (B := d7) (ctxC h hS) rfl (by decide) rfl (by decide) (by decide) hA
    (regsC h hS hA (by decide)) hA.p hnz
    (mk_blkIn (rs0 := rs1) (bl := [(53, 8)]) rfl rfl (by decide) (by decide) fun x hx => hx) hm hpc d6_edge d6_within
    (by decide) (alignB h hS (c := d7) (g := gOf [] (d6.envAt k g st.data)) (show g 17 = _ from base17 hA) rfl
      (os := [40]) (by simp))
  exact ⟨_, hB.reP hB.p⟩

/-- **`prefix`**, from `d7` to `d8`: `col(pc, 0)` a record at the frame's 64, the constant moved to 40. -/
theorem d7_step (hp : Placed code k) (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k 304 S (σC σ0 so) m0 d7
      (fun g d => Held rt (σC σ0 so) m0 304 (fun _ => True) (r4 m0 ops) [(g 53, 8), (g 54, 544)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 304 S (σC σ0 so) m0 d8
      (HR rt σ0 so m0 (r3 m0 ops (pfx m0))) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wD7 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hks : ([Sym.var 4].map fun s => (s.eval (d7.envAt k g st.data)).toNat) = [(reg m0 .rsi).toNat] := by
    show [(g Reg64.rsi.idx).toNat] = _
    rw [hA.fixed.regs .rsi]
  have := a_inline_mv (A := d7) (B := d8) (N := 7) (p := 7) (P := fun _ => True) (r := r4 m0 ops)
    (pad := [(g 53, 8), (g 54, 544)]) (pad0 := []) (ctxC h hS) (by decide) rfl rfl
    (hA.reP hA.p) (regsC h hS hA (by decide))
    (mk_blkIn (rs0 := rs1) (bl := [(53, 8), (54, 544)]) rfl rfl (by decide) (by decide) fun x hx => hx) hm hpc
    d7_edge (by decide) (by decide +kernel) d7_writes recsIn (fun _ => 40) (by simpa using d7_moved) (by simp)
    (by simp) (o := 64) (rk := 7) (rl := 8) (n := 1) (by decide) rfl rfl (by decide) (by decide) (by simp)
    (ks := [.var 4]) rfl d7_inline d7_len (by simpa using List.Perm.swap (g 54, 544) (g 53, 8) [])
  rw [hks, col_term] at this
  exact this

/-! ## `counted` -/

/-- **`col(count, 1)`**, from `d8` to `f1`: a record at the frame's 208, of height `0`. -/
theorem d8_step (hp : Placed code k) (hcol : ColSpec rt Sr) (hSr : Sr + 304 ≤ S)
    (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S (σC σ0 so) m0 d8 (HR rt σ0 so m0 (r3 m0 ops (pfx m0))) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 304 S (σC σ0 so) m0 f1
      (HR rt σ0 so m0 (r3 m0 ops (pfx m0 ++ [(208, col (reg m0 .rdx).toNat 1)]))) g' st') st := by
  have hS : 304 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wD8 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := d8_regs
  exact a_col (A := d8) (B := f1) (N := 7) (p := 7) (o := 208) (r := r3 m0 ops (pfx m0)) (e := 1)
    (c := (reg m0 .rdx).toNat) hcol (ctxC h hS) hSr h.1.2.2.1 (by decide) (constsC h) (by decide) rfl rfl hA
    (regsC h hS hA (by decide)) (fun _ => blkIn_none (by decide) rfl) (by decide) hm hpc (by decide) (by decide) d8_call
    (by decide) (by decide) (by decide +kernel) hr1 hr2
    (congrArg BitVec.toNat ((hm.regs .rsi _ hr3).trans (hA.fixed.regs .rdx)))
    (by rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hr4]; rfl) (le_refl _) d8_writes recsIn recsIn

/-- **`counted`'s closure's precondition**: `prefix` at the frame's 40, the suffix in its buffer, the closure at 160,
the counter at `oc`, the result at `o`. -/
theorem row_pre {dR : MachineData} (hC : Ctx 304 S [] σ0 m0) (hSr : Sr + 304 ≤ S) (h16 : (rspOf m0).toNat % 16 = 8)
    (hrsp : rspOf dR = frB 304 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem dR.dmem) (hrt : RtOk rt σ0 m0 σ dR)
    (hdf : dR.df = false) {o oc : Nat}
    (hws : ∀ w ∈ [(o, 24), (160, 24), (oc, 24), (40, 48)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 304 + 8 ∧ 0 < w.2)
    (hwp : [(o, 24), (160, 24), (oc, 24), (40, 48)].Pairwise fun w w' : Nat × Nat =>
      w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hrdi : reg dR .rdi = frB 304 m0 + BitVec.ofNat 64 o) (hrsi : reg dR .rsi = frB 304 m0 + BitVec.ofNat 64 160)
    (hrdx : reg dR .rdx = frB 304 m0 + BitVec.ofNat 64 oc) {sh : FormsShape}
    (henv : UsizeAt dR.dmem (frB 304 m0 + BitVec.ofNat 64 160) (frB 304 m0 + BitVec.ofNat 64 40).toNat ∧
      UsizeAt dR.dmem (off (frB 304 m0 + BitVec.ofNat 64 160) 8) sh.buf.ptr.toNat ∧
      UsizeAt dR.dmem (off (frB 304 m0 + BitVec.ofNat 64 160) 16) (sufB m0 ops).length)
    {f0 f1 fc : FormRs} {t0 t1 tc : Option Node} (hf0 : FormAt dR.dmem (frB 304 m0 + BitVec.ofNat 64 40) f0 t0)
    (hh0 : HeightsAt dR.dmem (frB 304 m0 + BitVec.ofNat 64 40) 1 0)
    (hf1 : FormAt dR.dmem (frB 304 m0 + BitVec.ofNat 64 64) f1 t1)
    (hh1 : HeightsAt dR.dmem (frB 304 m0 + BitVec.ofNat 64 64) 1 0)
    (hfc : FormAt dR.dmem (frB 304 m0 + BitVec.ofNat 64 oc) fc tc)
    (hfcH : HeightsAt dR.dmem (frB 304 m0 + BitVec.ofNat 64 oc) 1 0) (hX : XS m0 ops sh dR)
    (hN : ∀ x ∈ sh.blocks ++ (formBlocks t0 ++ formBlocks t1 ++ formBlocks tc),
      x ∈ σ.live ∧ NewBlk σ0 m0 σ dR x.1 x.2)
    (hNp : (sh.blocks ++ (formBlocks t0 ++ formBlocks t1 ++ formBlocks tc)).Pairwise fun b b' =>
      Apart b.1 b.2 b'.1 b'.2) :
    CountedClosurePre rt Sr 0 σ (frB 304 m0 + BitVec.ofNat 64 40) sh.buf.ptr [f0, f1] (sufB m0 ops) [t0, t1] sh.forms fc
      tc dR := by
  obtain ⟨h16', hret⟩ := ret_callee hC h16 (by decide) hrt hrsp
  obtain ⟨hb, hle, -⟩ := buf_block hX.1 (List.cons_ne_nil _ _)
  have hNpos : ∀ x ∈ sh.blocks ++ (formBlocks t0 ++ formBlocks t1 ++ formBlocks tc),
      x ∈ σ.live ∧ NewBlk σ0 m0 σ dR x.1 x.2 ∧ 0 < x.2 := fun x hx => ⟨(hN x hx).1, (hN x hx).2, by
    rcases List.mem_append.mp hx with hx | hx
    · exact blocks_pos sh x hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx <;> exact Tables.formBlocks_pos hx
      · exact Tables.formBlocks_pos hx⟩
  obtain ⟨hmapG, hno, hlv, hD⟩ := callee_env hC hSr hrsp hrt hk0 hws hwp hNpos (Kept.refl _) hNp
  have hfa : frameAreas 304 m0 [(o, 24), (160, 24), (oc, 24), (40, 48)] = [(reg dR .rdi, 24), (reg dR .rsi, 24),
      (reg dR .rdx, 24), (frB 304 m0 + BitVec.ofNat 64 40, 48)] := by
    rw [hrdi, hrsi, hrdx]; rfl
  rw [hfa] at hmapG hno hD
  have hbm : (sh.buf.ptr, 24 * sh.buf.cap) ∈ sh.blocks ++ (formBlocks t0 ++ formBlocks t1 ++ formBlocks tc) :=
    List.mem_append_left _ (List.mem_append_left _ (by rw [hb]; exact List.mem_singleton_self _))
  have hD2 := disj_shrink (disjoint_perm (L' := (sh.buf.ptr, 24 * sh.buf.cap) :: ([(reg dR .rdi, 24),
    (reg dR .rsi, 24), (reg dR .rdx, 24), (frB 304 m0 + BitVec.ofNat 64 40, 48)] ++ stackRegion dR Sr ::
      (sh.forms.flatMap formBlocks ++ (formBlocks t0 ++ formBlocks t1 ++ formBlocks tc)))) hD (by
    rw [FormsShape.blocks, hb]
    refine List.perm_iff_count.mpr fun a => ?_
    simp only [List.cons_append, List.nil_append, List.count_cons, List.count_append]
    omega)) hle
  unfold CountedClosurePre
  refine ⟨callee_rtPre_rt hC hSr hrsp hk0 hrt, hdf, h16', hret, (hmapG _ (List.mem_cons_self ..)).1,
    by rw [hrsi]; exact henv.1, by rw [hrsi]; exact henv.2.1, by rw [hrsi]; exact henv.2.2, rfl,
    ⟨rfl, fun i hi hi' => ?_⟩, ⟨hX.1.2.1, hX.1.2.2⟩, by rw [hrdx]; exact hfc, Tables.HeightsAt.of_ones fun i hi => ?_,
    hX.2, by rw [hrdx]; exact hfcH, fun x hx => ?_, ?_, fun a ha => ?_,
    (hmapG _ (List.mem_cons_self ..)).2⟩
  · match i, hi with
    | 0, _ => simpa [off] using hf0
    | 1, _ =>
      show FormAt dR.dmem (off (frB 304 m0 + BitVec.ofNat 64 40) 24) f1 t1
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hf1
  · match i, hi with
    | 0, _ => simpa [off] using hh0
    | 1, _ =>
      show HeightsAt dR.dmem (off (frB 304 m0 + BitVec.ofNat 64 40) 24) 1 0
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hh1
  · refine hlv x ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, FormsShape.blocks] at hx ⊢
    tauto
  · refine disjoint_perm hD2 (List.perm_iff_count.mpr fun a => ?_)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
      List.count_cons, List.count_append]
    omega
  · obtain ⟨r, hr, hin⟩ := ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hno _ ⟨_, List.mem_cons_self .., hin⟩
    · exact hno _ ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hin⟩
    · exact hno _ ⟨_, by simp, hin⟩
    · exact hno _ ⟨_, by simp, hin⟩
    · have hnb := (hN _ hbm).2
      have hnw := hnb.2.1
      unfold NoWrap at hnw
      rw [inRange_iff (by show sh.buf.ptr.toNat + 24 * (sufB m0 ops).length ≤ _; simp only at hnw; omega)] at hin
      obtain ⟨i, hi, rfl⟩ := addr_of_range hin.1 hin.2
      exact (hnb.2.2 i (Nat.lt_of_lt_of_le hi hle)).2

/-- **`side(counter)`**, from a cut `A` of the rows to `B`: the row with the counter `fc`, the record at `oc`, becomes a
record at `o`. -/
theorem row_call (hcnt : CountedClosureSpec rt Sr) (hSc : countedClosureStack Sr 0 + 304 ≤ S)
    (h : BytecodePre rt S 0 σ0 bP bL lP lL ops so m0) {A B : Cut2} (hAs : Std2 A = true) (hAl : A.rs.length ≤ 7)
    (hAb : A.born = []) {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBb : B.bounds = [])
    {vs0 : List (Nat × List FormRs)} {o oc : Nat} {fc : FormRs}
    (hws : ∀ w ∈ [(o, 24), (160, 24), (oc, 24), (40, 48)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 304 + 8 ∧ 0 < w.2)
    (hwp : [(o, 24), (160, 24), (oc, 24), (40, 48)].Pairwise fun w w' : Nat × Nat =>
      w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1) (hoz : o ∉ [8, 40, 64, 136, 208]) (hocz : oc ∈ [8, 40, 64, 136, 208])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S (σC σ0 so) m0 A (HR rt σ0 so m0 (r3 m0 ops (pfx m0 ++ [(oc, fc)]) vs0)) g st) {Sy : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call countedClosureLabel B.i))
    (hok : callOk2 [] [] [] A B p Sy [(0, 0, 304)] [(0, o, o + 24)] [] = true)
    (hwo : WriteOk 7 [] A [(0, 0, 304)] = true)
    (hcv : (A.dirty ++ [(0, 0, 304)] ++ [(0, o, o + 24)]).all (coveredP [] (exOf [] []) A B 7) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o))
    (hrsi : Sy.reg .rsi = some (.ptr 0 160)) (hrdx : Sy.reg .rdx = some (.ptr 0 oc))
    (hun : ((r3 m0 ops (pfx m0 ++ [(oc, fc)]) vs0).recs.all fun q => untouched Sy 0 q.1 q.2) = true)
    (hrec : RecsIn 304 (r3 m0 ops (pfx m0 ++ [(oc, fc)]) vs0))
    (hrecK : ∀ q ∈ (r3 m0 ops (pfx m0) vs0).recs, q.1 + q.2 ≤ o ∨ o + 24 ≤ q.1)
    (hrecK2 : RecsIn 304 (r3 m0 ops (pfx m0) vs0)) (hw : (envW ++ sufW).all (hasWord A Sy) = true) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtF k 304 S (σC σ0 so) m0 B
      (HR rt σ0 so m0 (r3 m0 ops (pfx m0) (vs0 ++ [(o, preB m0 ++ fc :: sufB m0 ops)]))) g' st2) st1 := by
  have hS : 304 ≤ S := by omega
  have hC := ctxC h hS
  have hstd := regsC h hS hA hAs
  have hr : ∀ (r : Reg64) (q : Nat), Sy.reg r = some (.ptr 0 q) → reg st1.data r = frB 304 m0 + BitVec.ofNat 64 q :=
    fun r q hr => (hm.regs r _ hr).trans (hstd.ptr q)
  have hu : ∀ {q : Nat} {v : Sym}, (⟨0, q, 8, v⟩ : Write) ∈ envW ++ sufW → q + 8 ≤ 304 + 8 →
      UsizeAt st1.data.dmem (frB 304 m0 + BitVec.ofNat 64 q) (v.eval (A.envAt k g st.data)).toNat := fun hw' ho =>
    usize_has hA hm (List.all_eq_true.mp hw _ hw') (hstd.frame' (k := k) (d := st.data)) ho
  have hoff : ∀ a b, off (frB 304 m0 + BitVec.ofNat 64 a) b = frB 304 m0 + BitVec.ofNat 64 (a + b) := fun a b => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine counted_call (rk := r3 m0 ops (pfx m0) vs0) (N := 7) (o := o) (oc := oc) (fc := fc)
    (pp := frB 304 m0 + BitVec.ofNat 64 40) (ps := g 40) (tp := fun s => s.forms.take 2) (ts := fun s => (v0 s).forms)
    (pre := preB m0) (suf := sufB m0 ops) hcnt (le_refl _) hC hSc hBl hBal hBb (hws (o, 24) (by simp)).2.1 hoz hA hstd
    (fun _ => blkIn_none hAl hAb) hm hpc hok hwo hcv hrsp hrdi hun hrec hrecK hrecK2
    fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_
  -- the shapes
  obtain ⟨t0, t1, tc, hsf⟩ : ∃ t0 t1 tc, s.forms = [t0, t1, tc] := by
    have hfl : s.forms.length = 3 := hat.2.2.2.1
    match hv : s.forms, hfl with
    | [t0, t1, tc], _ => exact ⟨t0, t1, tc, rfl⟩
  obtain ⟨sh, sr, hsv⟩ : ∃ sh sr, s.vecs = sh :: sr := by
    have hvl : s.vecs.length = vs0.length + 1 := hat.1.2.1.trans (by simp)
    match hv : s.vecs, hvl with
    | sh :: sr, _ => exact ⟨sh, sr, rfl⟩
  have h0 := hat.2.2.2.2 0 (by simp) (by rw [hsf]; simp)
  have h1 := hat.2.2.2.2 1 (by simp) (by rw [hsf]; simp)
  have h2 := hat.2.2.2.2 2 (by simp) (by rw [hsf]; simp)
  have hv := hat.1.2.2 0 (by simp) (by rw [hsv]; simp)
  simp only [hsf, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2
  simp only [hsv, List.cons_append, List.nil_append, List.getElem_cons_zero] at hv
  have hX : XS m0 ops sh st1.data := ⟨hv.1, hv.2 (by simp)⟩
  -- the closure's words
  obtain ⟨-, hp8, hp16, -⟩ := hX.1.1
  rw [hoff] at hp8 hp16
  have e40 : g 40 = sh.buf.ptr :=
    BitVec.eq_of_toNat_eq (Tables.UsizeAt.unique (hu (q := 144) (v := .var 40) (by simp [sufW]) (by decide)) hp8)
  have e41 : (g 41).toNat = (sufB m0 ops).length :=
    Tables.UsizeAt.unique (hu (q := 152) (v := .var 41) (by simp [sufW]) (by decide)) hp16
  have w0 := hu (q := 160) (v := .ptr 0 40) (by simp [envW]) (by decide)
  rw [show (Sym.ptr 0 40).eval (A.envAt k g st.data) = _ from hstd.ptr 40] at w0
  have w1 := hu (q := 168) (v := .var 40) (by simp [envW]) (by decide)
  have w2 := hu (q := 176) (v := .var 41) (by simp [envW]) (by decide)
  have w2' : UsizeAt st1.data.dmem (frB 304 m0 + BitVec.ofNat 64 176) (sufB m0 ops).length := e41 ▸ w2
  have w1' : UsizeAt st1.data.dmem (frB 304 m0 + BitVec.ofNat 64 168) sh.buf.ptr.toNat := e40 ▸ w1
  -- the blocks
  have hsub : (sh.blocks ++ (formBlocks t0 ++ formBlocks t1 ++ formBlocks tc)).Sublist (s.blocks
      { r3 m0 ops (pfx m0) vs0 with fs := (r3 m0 ops (pfx m0) vs0).fs ++ [(oc, fc)] }) := by
    have e : formBlocks t0 ++ formBlocks t1 ++ formBlocks tc = s.forms.flatMap formBlocks := by simp [hsf]
    rw [e]
    simp only [GShape.blocks, hsv, List.flatMap_cons]
    refine List.Sublist.append ?_ (List.Sublist.refl _)
    simp only [List.append_assoc]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  show CountedClosurePre rt _ 0 σ _ (g 40) _ _ (s.forms.take 2) (s.vecs.headD _).forms fc
    ((s.forms.drop (pfx m0).length).headD none) st1.data
  rw [hsf, hsv, e40]
  exact row_pre (o := o) (oc := oc) hC hSc h.1.2.2.1 hrsp1 hk0 hrt hdf hws hwp (hr .rdi o hrdi) (hr .rsi 160 hrsi)
    (hr .rdx oc hrdx) ⟨w0, by rw [hoff]; exact w1', by rw [hoff]; exact w2'⟩ h0.1 (h0.2 (by simp)) h1.1
    (h1.2 (by simp)) h2.1 (h2.2 hocz) hX
    (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub.subset hx)), hnb x (hsub.subset hx)⟩)
    ((Tables.live_pairwise hrt hperm).sublist hsub)

/-- The records from `f2` to `f6`. -/
abbrev r5 (m0 : MachineData) (ops : List FormRs) : GRecs := r3 m0 ops (pfx m0) [(184, rowB m0 ops 1)]

/-- **The first `counted`**, from `f1` to `f2`: the push row a record at the frame's 184. -/
theorem f1_step (hp : Placed code k) (hcnt : CountedClosureSpec rt Sr) (hSc : countedClosureStack Sr 0 + 304 ≤ S)
    (h : BytecodePre rt S 0 σ0 bP bL lP lL ops so m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S (σC σ0 so) m0 f1
      (HR rt σ0 so m0 (r3 m0 ops (pfx m0 ++ [(208, col (reg m0 .rdx).toNat 1)]))) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 304 S (σC σ0 so) m0 f2
      (HR rt σ0 so m0 (r5 m0 ops)) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := f1_regs
  exact row_call (A := f1) (B := f2) (p := 7) (vs0 := []) (o := 184) (oc := 208) hcnt hSc h (by decide) (by decide) rfl
    (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) hA hm hpc f1_call (by decide)
    (by decide +kernel) hr1 hr2 hr3 hr4 f1_writes recsIn recsIn recsIn f1_words

/-! ## `col(count, 0)` and the pull row -/

/-- **`malloc(8)`**, from `f2` to `f3`: `col(count, 0)`'s key's buffer null or a new block. -/
theorem f2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 304 ≤ S)
    (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S (σC σ0 so) m0 f2 (HR rt σ0 so m0 (r5 m0 ops)) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 304 S (σC σ0 so) m0 f3
      (HMal rt (σC σ0 so) m0 304 (fun _ => True) (r5 m0 ops) [] 55 8) g' st') st := by
  have hS : 304 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := f2_regs
  exact a_mal (padF := fun _ => []) (A := f2) (B := f3) (σs := []) (j := 55) (N := 7) (p := 7) hmal (ctxC h hS) hSr
    (by decide) rfl rfl hA (regsC h hS hA (by decide)) (fun _ _ => blkIn_none (by decide) rfl) hm hpc f2_call
    (by decide) (by decide) hr1 hr2 (by decide) (by decide) f2_writes recsIn (fun _ => rfl) (fun _ => rfl)
    (fun _ hg => hg)

/-- **The key's buffer**, from `f3` to `f4`: a null block stops; a block is region 7. -/
theorem f3_step (hp : Placed code k) (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k 304 S (σC σ0 so) m0 f3
      (HMal rt (σC σ0 so) m0 304 (fun _ => True) (r5 m0 ops) [] 55 8) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 304 S (σC σ0 so) m0 f4
      (fun g d => Held rt (σC σ0 so) m0 304 (fun _ => True) (r5 m0 ops) [(g 55, 8)] g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF3 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  have hnz : g 55 ≠ 0 := fun h0 => by
    have := (zero_test (.var 55) hc.1).mpr h0
    cases this
  have hB := held_blk (A := f3) (B := f4) (ctxC h hS) rfl (by decide) rfl (by decide) (by decide) hA
    (regsC h hS hA (by decide)) hA.p hnz (blkIn_none (by decide) rfl) hm hpc f3_edge f3_within
    (by decide) nofun
  exact ⟨_, hB.reP hB.p⟩

/-- **The key `[count]` and `malloc(544)`**, from `f4` to `f5`: the leaf null or a new block. -/
theorem f4_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 304 ≤ S)
    (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S (σC σ0 so) m0 f4
      (fun g d => Held rt (σC σ0 so) m0 304 (fun _ => True) (r5 m0 ops) [(g 55, 8)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 304 S (σC σ0 so) m0 f5
      (fun g d => HMal rt (σC σ0 so) m0 304 (fun _ => True) (r5 m0 ops) [(g 55, 8)] 56 544 g d) g' st') st := by
  have hS : 304 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF4 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := f4_regs
  exact a_mal (padF := fun g => [(g 55, 8)]) (A := f4) (B := f5) (σs := []) (j := 56) (N := 7) (p := 8)
    (P := fun _ => True) (r := r5 m0 ops) hmal (ctxC h hS) hSr
    (by decide) rfl rfl (hA.reP hA.p) (regsC h hS hA (by decide))
    (fun _ hL => mk_blkIn (rs0 := rs1) (bl := [(55, 8)]) rfl rfl (by decide) (by decide) hL) hm hpc f4_call (by decide)
    (by decide) hr1 hr2 (by decide) (by decide) f4_writes recsIn (fun _ => rfl) (fun _ => rfl) (fun _ hg => hg)

/-- **The leaf**, from `f5` to `f6`: a null block stops; a block is region 8. -/
theorem f5_step (hp : Placed code k) (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k 304 S (σC σ0 so) m0 f5
      (fun g d => HMal rt (σC σ0 so) m0 304 (fun _ => True) (r5 m0 ops) [(g 55, 8)] 56 544 g d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 304 S (σC σ0 so) m0 f6
      (fun g d => Held rt (σC σ0 so) m0 304 (fun _ => True) (r5 m0 ops) [(g 55, 8), (g 56, 544)] g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF5 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  have hnz : g 56 ≠ 0 := fun h0 => by
    have := (zero_test (.var 56) hc.1).mpr h0
    cases this
  have hB := held_blk (A := f5) (B := f6) (ctxC h hS) rfl (by decide) rfl (by decide) (by decide) hA
    (regsC h hS hA (by decide)) hA.p hnz
    (mk_blkIn (rs0 := rs1) (bl := [(55, 8)]) rfl rfl (by decide) (by decide) fun x hx => hx) hm hpc f5_edge f5_within
    (by decide) nofun
  exact ⟨_, hB.reP hB.p⟩

/-- **`col(count, 0)` a record** at the frame's 8, from `f6` to `f7`. -/
theorem f6_step (hp : Placed code k) (h : BytecodePre rt S H σ0 bP bL lP lL ops so m0) (hS : 304 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k 304 S (σC σ0 so) m0 f6
      (fun g d => Held rt (σC σ0 so) m0 304 (fun _ => True) (r5 m0 ops) [(g 55, 8), (g 56, 544)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 304 S (σC σ0 so) m0 f7 (HR rt σ0 so m0
      (r3 m0 ops (pfx m0 ++ [(8, col (reg m0 .rdx).toNat 0)]) [(184, rowB m0 ops 1)])) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF6 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hks : ([Sym.var 3].map fun s => (s.eval (f6.envAt k g st.data)).toNat) = [(reg m0 .rdx).toNat] := by
    show [(g Reg64.rdx.idx).toNat] = _
    rw [hA.fixed.regs .rdx]
  have := a_inline (A := f6) (B := f7) (N := 7) (p := 7) (P := fun _ => True) (r := r5 m0 ops)
    (pad := [(g 55, 8), (g 56, 544)]) (pad0 := []) (ctxC h hS) (by decide) rfl rfl
    (hA.reP hA.p) (regsC h hS hA (by decide))
    (mk_blkIn (rs0 := rs1) (bl := [(55, 8), (56, 544)]) rfl rfl (by decide) (by decide) fun x hx => hx) hm hpc
    f6_edge f6_within (by decide) (by decide +kernel) f6_writes recsIn (o := 8) (rk := 7) (rl := 8) (n := 1)
    (by decide) rfl rfl (by decide) (by decide) (by simp) (ks := [.var 3]) rfl f6_inline f6_len
    (by simpa using List.Perm.swap (g 56, 544) (g 55, 8) [])
  rw [hks, col_term] at this
  exact this

/-- The records at `g1`. -/
abbrev r6 (m0 : MachineData) (ops : List FormRs) : GRecs :=
  r3 m0 ops (pfx m0) ([(184, rowB m0 ops 1)] ++ [(232, rowB m0 ops 0)])

/-- **The second `counted`**, from `f7` to `g1`: the pull row a record at the frame's 232. -/
theorem f7_step (hp : Placed code k) (hcnt : CountedClosureSpec rt Sr) (hSc : countedClosureStack Sr 0 + 304 ≤ S)
    (h : BytecodePre rt S 0 σ0 bP bL lP lL ops so m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 304 S (σC σ0 so) m0 f7 (HR rt σ0 so m0
      (r3 m0 ops (pfx m0 ++ [(8, col (reg m0 .rdx).toNat 0)]) [(184, rowB m0 ops 1)])) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 304 S (σC σ0 so) m0 g1
      (HR rt σ0 so m0 (r6 m0 ops)) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wF7 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := f7_regs
  exact row_call (A := f7) (B := g1) (p := 2) (vs0 := [(184, rowB m0 ops 1)]) (o := 232) (oc := 8) hcnt hSc h
    (by decide) (by decide) rfl (by decide) rfl rfl (by decide) (by decide) (by decide) (by decide) hA hm hpc f7_call
    (by decide)
    (by decide +kernel) hr1 hr2 hr3 hr4 f7_writes recsIn recsIn recsIn f7_words

end

end

end ProverAsm.Bus.X64.LayoutTables.Bytecode
