module

public import ProverAsm.Layout.FillJob.Block.SiteNext
public import ProverAsm.Layout.FillJob.Block.Rows
public import ProverAsm.Commit.X64.LeafHash.Basic

/-!
# The fills' block closures: a row's end

With the row's last value known the walk stores the row's values in the buffer's row `j` (`row_stores`: the buffer
`bufAt (j + 1)`), then ends the block (`j + 1 = cnt`, `post_leaf` with `blockOut`) or goes to the next row's head
(`enter_loop`), for any table whose rows are `RowsAt` and whose row's head has the shared layout (`LoopCut`).

- `colsBlock_succ`, `blockOut_eq`: the buffer after row `j`, and after the block's rows;
- `enter_loop`: a leaf at a row's head, its chunk's `Vec` a new region of the bytes the claims read;
- `row_end`: a walk from a row's last value to the end or the next row's head.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Model.Witness.Tables (runRows setRow colsBlock)
open ProverAsm.Bus.X64.Coarsen (add64 eq64)

@[expose] public section

/-- `colsBlock`'s rows `0 … j`: rows `0 … j - 1`, then row `j`. -/
theorem colsBlock_succ {N : Nat} (row : Nat → Array LeanVM.Parameters.K) (start j : Nat)
    (buf : ProverAsm.Model.Witness.Tables.Buf N) :
    colsBlock row start (j + 1) buf = setRow (colsBlock row start j buf) j (row (start + j)) := by
  simp only [colsBlock, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The block's end, as the walks test it: `cnt = j + 1`. -/
def endS : SBool := .cmp .eq .W64 (.var 36) (.bin .add .W64 (.var 26) (.lit 1))

/-- Row `i`'s chunk's `Vec`: the chunks' buffer plus `24 (i / 2^14)`. -/
def chunkOf (i : Sym) : Sym :=
  .bin .add .W64 (.load 4 8 8)
    (.bin .mul .W64 (.bin .add .W64 (.bin .shr .W64 i (.lit 14)) (.bin .mul .W64 (.bin .shr .W64 i (.lit 14)) (.lit 2)))
      (.lit 8))

/-- **A row's head**: the frame's regions, the row's chunk's `Vec` (ghost 24, region 6, read-only), `j < 32`. -/
def LoopCut (sh : Shape) (c : Cut2) : Prop :=
  sh.IsCut c = true ∧ c.rs = baseRs sh.fs ++ [(24, 24)] ∧ c.ro = [1, 2, 3, 4, 6] ∧ c.born = [] ∧
    c.aliases = [(chunkOf (.bin .add .W64 (.var 26) (.var 27)), 6, 0)] ∧ c.bounds = [(.var 26, 32)]

namespace Blk

variable (sh : Shape) (B : Blk)

/-- **The block's buffer** (`blockOut`), the block holding a trace row: after its `cnt` rows. -/
theorem blockOut_eq (h : B.start < fillRows sh.kind B.a.trace) :
    blockOut sh.kind B.a B.t = B.bufAt sh (B.cnt sh) := by
  unfold blockOut
  simp only [Blk.start] at h
  simp only [h, ite_true]
  rfl

end Blk

section
variable [Host] {sh : Shape} {k : Nat} {B : Blk} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A leaf at a row's head** `Bl`, row `j < cnt`, the table's rows `RowsAt`: the edge keeps the bases, sets `j`,
`32 t`, `cnt` and the row's chunk's `Vec` (`24 ((32 t + j) / 2^14)` into the chunks' buffer). -/
theorem enter_loop (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) {α : Type} {sz : Nat} {R : DataMem → BitVec 64 → α → Prop}
    {rows : Array α} (hrows : RowsAt sz R (restrictTo B.m0.dmem B.a.reads) (off B.y.ta (traceRowsOff sh.kind)) rows)
    (hsz : fillRows sh.kind B.a.trace ≤ rows.size) (hc : sh.IsCut A = true) {Bl : Cut2} (hBl : LoopCut sh Bl)
    (hA : At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    (hcom : Com sh B st.data) (hgh : Gh sh B g) {Sy : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + Bl.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A Bl 6 Sy (dirtyAll sh.fs) = true) {buf : Bool}
    (hf : sh.frameOk buf Sy = true) {j : Nat} (hj : j < B.cnt sh)
    (hG : ∀ x ∈ [17, 18, 19, 20, 21, 22], gOf σ (A.envAt k g st.data) x = g x)
    (e26 : gOf σ (A.envAt k g st.data) 26 = BitVec.ofNat 64 j)
    (e27 : gOf σ (A.envAt k g st.data) 27 = BitVec.ofNat 64 B.start)
    (e36 : (gOf σ (A.envAt k g st.data) 36).toNat = B.cnt sh)
    (e24 : gOf σ (A.envAt k g st.data) 24 =
      (A.envAt k g st.data).load 4 8 8 + BitVec.ofNat 64 (24 * ((B.start + j) / 2 ^ 14)))
    (hbuf : BufAt st'.data.dmem (B.bufA sh) (B.bufAt sh j)) :
    At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) Bl (AtLoop sh B)
      (gOf σ (A.envAt k g st.data)) st' := by
  set E := A.envAt k g st.data with hE
  set g' := gOf σ E with hg'
  have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨g18, g19, g20, g21, g22⟩ := hgh
  have e17 : g' 17 = g 17 := hG 17 (by decide)
  have e22 : g' 22 = g 22 := hG 22 (by decide)
  have hfb : g 17 = Fragment.fragBase B.m0 := by
    show g 17 = rspOf B.m0 - BitVec.ofNat 64 8
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hsz' : B.start + j < rows.size := by
    have : B.cnt sh ≤ fillRows sh.kind B.a.trace - B.start := by unfold Blk.cnt; omega
    omega
  -- the chunk's `Vec`
  obtain ⟨-, hrsz, cp, nc, hvec, hall⟩ := hrows
  have hrsz' : rows.size < 2 ^ 64 := hrsz.1
  obtain ⟨-, hnwV, p0, len, hv, -⟩ := hall (B.start + j) hsz'
  have hcpR := hvec.choose_spec.2.1
  have hcpR' : UsizeAt (restrictTo B.m0.dmem B.a.reads) (g 21 + BitVec.ofNat 64 8) cp.toNat := by
    rw [g21]; exact hcpR
  have hr4 : E.regions[4]? = some (g 21, 32) := by
    show (A.regions g)[4]? = _
    rw [Cut.regions_get, isCut_rs hc (by decide)]
    rfl
  have hl4 : E.load 4 8 8 = cp := by
    rw [ProverAsm.Bus.X64.Coarsen.load_usize hr4 (usize_cut hpre hS8 hc hA hcpR'), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hl4' : (Bl.envAt k g' st'.data).load 4 8 8 = cp := by
    rw [ProverAsm.Bus.X64.Coarsen.load_usize (b := g' 21) (n := 32)
      (by show (Bl.regions g')[4]? = _; rw [Cut.regions_get, hBl.2.1]; rfl)
      (by rw [hG 21 (by decide)]; exact usize_leaf' hpre hS8 hc hA hm hf hcpR'), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have e24' : g' 24 = off cp (24 * ((B.start + j) / 2 ^ 14)) := by rw [e24, hl4]
  -- the chunk's `Vec`, the new region
  have hrd : ∀ b n, (Bl.regions g')[6]? = some (b, n) → 0 < n ∧ NoWrap b n ∧
      ∀ i < n, InRegions (fillEnvRegions sh.kind B.y ++ fillRodata) (b + BitVec.ofNat 64 i) ∨
        B.a.reads (b + BitVec.ofNat 64 i) := by
    intro b n hb
    rw [Cut.regions_get, hBl.2.1] at hb
    have hb' : (some (g' 24, 24) : Option (BitVec 64 × Nat)) = some (b, n) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [e24']
    exact ⟨by decide, hnwV, fun i hi => .inr (vecAt_restrict hv hi)⟩
  have h0' : (Bl.regions g')[0]? = some (Fragment.fragBase B.m0, sh.fs) := by
    rw [Cut.regions_get, hBl.2.1]
    show some (g' 17, sh.fs) = _
    rw [e17, hfb]
  have h5' : (Bl.regions g')[5]? = some (addrOf gPowTablesLabel, 56) := by
    rw [Cut.regions_get, hBl.2.1]
    show some (g' 22, 56) = _
    rw [e22, g22]
  have hj32 : j < 32 := by
    have : B.cnt sh ≤ 32 := by unfold Blk.cnt; simp only [runRows]; omega
    omega
  refine hA.next (B := Bl) hm hpc hok
    (fresh_reads hpre hS8 hk (by rw [hBl.2.1]; simp [baseRs]) (by rw [hBl.2.2.1]; decide)
      (by rw [hBl.2.2.2.1]; decide) (fun r hr hro => ?_) h0' h5' hrd)
    (fun q hq => ?_) (fun q hq => ?_)
    (fun a h => dirty_cov (H := fun _ _ => False) hc hBl.1 e17 e22 (fun q hq => hq) a h fun _ h => h)
    ⟨⟨(hG 18 (by decide)).trans g18, (hG 19 (by decide)).trans g19, (hG 20 (by decide)).trans g20,
      (hG 21 (by decide)).trans g21, e22.trans g22⟩, com_leaf hpre hS8 hc hA hcom hm hf, j,
      by show (g' 26).toNat = j; rw [e26, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], hj, e27, e36, hbuf⟩
  · rw [hBl.2.1] at hr
    rw [hBl.2.2.1] at hro
    simp [baseRs] at hr hro
    omega
  · -- the alias: the chunk's `Vec`
    rw [hBl.2.2.2.2.1] at hq
    simp only [List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 ((Bl.envAt k g' st'.data).load 4 8 8) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (g' 26) (g' 27)) (BitVec.ofNat 64 14))
      (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (g' 26) (g' 27))
        (BitVec.ofNat 64 14)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
      (Bl.envAt k g' st'.data).base 6 + BitVec.ofInt 64 0
    have hs : (BitVec.ofNat 64 j + BitVec.ofNat 64 B.start).toNat = B.start + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    rw [base_of (v := 24) (n := 24) (by rw [hBl.2.1]; rfl), ofInt_zero, BitVec.add_zero, e24', e26, e27, add64,
      add64, mul64, mul64, add64, shr14, chunk_off, hs, hl4']
  · -- `j < 32`
    rw [hBl.2.2.2.2.2] at hq
    simp only [List.mem_singleton] at hq
    subst hq
    show (g' 26).toNat < 32
    rw [e26, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hj32


/-- **The row's stores**: from a cut of the shape at row `j` (ghost 26), the buffer `bufAt j`, a leaf that stores the
values `vs` at `bufOff + 8 + 256 c + 8 j` of the frame region leaves the buffer `bufAt (j + 1)`, row `j` the values. -/
theorem row_stores (hpre : B.Pre sh) (hc : sh.IsCut A = true)
    (hA : At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    {Sy : SState} {d : MachineData} (hm : Match (A.envAt k g st.data) Sy d) {vs : List Sym}
    (hl : vs.length = sh.kind.nCommittedColumns) (hst : storesOk Sy.mem 0 (sh.bufOff + 8) (.var 26) vs = true)
    {j : Nat} (h26 : (g 26).toNat = j) (hj : j < 32) (hbuf : BufAt st.data.dmem (B.bufA sh) (B.bufAt sh j))
    {row : Array LeanVM.Parameters.K} (hsucc : B.bufAt sh (j + 1) = setRow (B.bufAt sh j) j row)
    (hvs : ∀ c < sh.kind.nCommittedColumns,
      (vs.getD c (.lit 0)).eval (A.envAt k g st.data) = kWord (row.getD c 0)) :
    BufAt d.dmem (B.bufA sh) (B.bufAt sh (j + 1)) := by
  have hnw : NoWrap (rspOf B.m0) sh.frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbl := sh.buf_le
  simp only [runRows] at hbl
  have hnw' : (rspOf B.m0).toNat + sh.frameSize ≤ 2 ^ 64 := hnw
  have hnwB : NoWrap (B.bufA sh) (256 * sh.kind.nCommittedColumns) := by
    show (rspOf B.m0 + BitVec.ofNat 64 sh.bufOff).toNat + 256 * sh.kind.nCommittedColumns ≤ 2 ^ 64
    have h1 := Nat.mod_le ((rspOf B.m0).toNat + (BitVec.ofNat 64 sh.bufOff).toNat) (2 ^ 64)
    have h2 : (BitVec.ofNat 64 sh.bufOff).toNat ≤ sh.bufOff := by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
    rw [BitVec.toNat_add]
    omega
  have hB := (bufB_iff hnwB).mp hbuf
  rw [bufB_iff hnwB, hsucc]
  intro c hc8 kx hk u hu
  have hfr := frame_region hc hA st.data
  have hb0 : (A.envAt k g st.data).base 0 = Fragment.fragBase B.m0 := Env.base_eq hfr
  have ha : ∀ n, B.bufA sh + BitVec.ofNat 64 n = Fragment.fragBase B.m0 + BitVec.ofNat 64 (sh.bufOff + 8 + n) :=
    fun n => by
      rw [Fragment.fragBase_add B.m0 (by omega), show sh.bufOff + 8 + n - 8 = sh.bufOff + n by omega,
        BitVec.ofNat_add, ← BitVec.add_assoc]
  have hk32 : kx < 32 := hk
  rw [ha, show sh.bufOff + 8 + (256 * c + 8 * kx + u) = sh.bufOff + 8 + 256 * c + 8 * kx + u by omega,
    store_byte hm hfr hst (by omega) hk32 hu (by simp only [Shape.fs]; omega), cellOf_setRow _ _ hc8 hk]
  have h26' : (Sym.var 26).eval (A.envAt k g st.data) = g 26 := rfl
  rw [h26']
  by_cases hkj : kx = j
  · subst hkj
    have : g 26 = BitVec.ofNat 64 kx := by
      apply BitVec.eq_of_toNat_eq
      rw [h26, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [this, ↓reduceIte, hvs c hc8]
  · have : g 26 ≠ BitVec.ofNat 64 kx := fun h => hkj (by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      omega)
    simp only [this, hkj, ↓reduceIte]
    congr 2
    refine load8_of_bytes fun v hv => ?_
    rw [hb0, show sh.bufOff + 8 + 256 * c + 8 * kx + v = sh.bufOff + 8 + (256 * c + 8 * kx + v) by omega, ← ha]
    exact hB c hc8 kx hk v hv

/-- **From a row's last value**: the row's stores, then the block's end (at `tl`) or the next row's head. -/
theorem row_end {code : List Directive} (hp : Placed code k) (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) {α : Type}
    {sz : Nat} {R : DataMem → BitVec 64 → α → Prop} {rows : Array α}
    (hrows : RowsAt sz R (restrictTo B.m0.dmem B.a.reads) (off B.y.ta (traceRowsOff sh.kind)) rows)
    (hsz : fillRows sh.kind B.a.trace ≤ rows.size) (hc : sh.IsCut A = true) {Bl : Cut2} (hBl : LoopCut sh Bl)
    {tl : Nat} {jt : List (Nat × Nat)} {cs : List Nat} {S0 : SState} {σ : List (Nat × Sym)} {vs : List Sym}
    {Q : Nat → Prop} (hA : At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    (hP : Gh sh B g ∧ Com sh B st.data ∧ ∃ j, RowF sh B j g st.data ∧ Q j)
    {row : Nat → Array LeanVM.Parameters.K} (hsucc : ∀ j, B.bufAt sh (j + 1) = setRow (B.bufAt sh j) j (row j))
    (hvs : ∀ j, Q j → ∀ c < sh.kind.nCommittedColumns,
      (vs.getD c (.lit 0)).eval (A.envAt k g st.data) = kWord ((row j).getD c 0))
    (hw : run code jt cs A.i A.S = some [⟨[(endS, true)], S0, .at tl⟩, ⟨[(endS, false)], S0, .at Bl.i⟩])
    (he : edgeOk2 σ A Bl 6 S0 (dirtyAll sh.fs) = true) (hf : sh.frameOk false S0 = true)
    (hl : vs.length = sh.kind.nCommittedColumns) (hst : storesOk S0.mem 0 (sh.bufOff + 8) (.var 26) vs = true)
    (hrsp : S0.reg .rsp = some (.ptr 0 8)) (hk : svKeep σ [17, 18, 19, 20, 21, 22, 27, 36] = true)
    (his : svIs σ [(26, .bin .add .W64 (.var 26) (.lit 1)),
      (24, chunkOf (.bin .add .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 27)))] = true) :
    Eventually (step1 Host.exe) (fun st' => Done sh B k tl st' ∨ ∃ g',
      At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) Bl (AtLoop sh B) g' st' ∧
        (g' 26).toNat = (g 26).toNat + 1) st := by
  obtain ⟨hgh, hcom, j, ⟨g26, hjc, g27, g36, hbuf⟩, hQ⟩ := hP
  set E := A.envAt k g st.data with hE
  have hrsz : rows.size < 2 ^ 64 := hrows.2.1.1
  have hcf : B.cnt sh ≤ fillRows sh.kind B.a.trace - B.start := by unfold Blk.cnt; omega
  have hj32 : j < 32 := by
    have : B.cnt sh ≤ 32 := by unfold Blk.cnt; simp only [runRows]; omega
    omega
  have hst' : ∀ {d : MachineData}, Match E S0 d → BufAt d.dmem (B.bufA sh) (B.bufAt sh (j + 1)) := fun hm =>
    row_stores hpre hc hA hm hl hst g26 hj32 hbuf (hsucc j) (hvs j hQ)
  have hce : endS.eval E = decide (B.cnt sh = j + 1) := by
    show CmpOp.apply .eq .W64 (g 36) (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)) = _
    rw [eq64, add64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [g36, BitVec.toNat_add, g26, BitVec.toNat_ofNat] at this
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [g36, BitVec.toNat_add, g26, BitVec.toNat_ofNat]
      omega
  have hlt : B.start < fillRows sh.kind B.a.trace := by omega
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => ?_, fun st' ⟨hm, ⟨c1, _⟩, hpc⟩ => ?_, trivial⟩
  · -- the block's end
    have hn : B.cnt sh = j + 1 := of_decide_eq_true (hce.symm.trans c0)
    refine .done _ (.inl (.inl ⟨hpc, post_leaf hpre hS8 hc hA hcom hm hf hrsp ?_⟩))
    rw [Blk.blockOut_eq sh B hlt, hn]
    exact hst' hm
  · -- the next row's head
    have hn : B.cnt sh ≠ j + 1 := of_decide_eq_false (hce.symm.trans c1)
    have hkp : ∀ x ∈ [17, 18, 19, 20, 21, 22, 27, 36], gOf σ E x = g x := fun x hx => gOf_svKeep hk hx
    have e26 : gOf σ E 26 = BitVec.ofNat 64 (j + 1) := by
      rw [gOf_svIs (e := .bin .add .W64 (.var 26) (.lit 1)) his (by simp)]
      show BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1) = _
      apply BitVec.eq_of_toNat_eq
      rw [add64, BitVec.toNat_add, g26, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine .done _ (.inr ⟨_, enter_loop hpre hS8 hrows hsz hc hBl hA hcom hgh hm hpc he hf (j := j + 1) (by omega)
      (fun x hx => hkp x (by simp at hx ⊢; omega)) e26 ((hkp 27 (by simp)).trans g27)
      (by rw [hkp 36 (by simp)]; exact g36) ?_ (hst' hm), ?_⟩)
    · rw [gOf_svIs (e := chunkOf (.bin .add .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 27))) his (by simp)]
      have hs : (g 26 + BitVec.ofNat 64 1 + g 27).toNat = B.start + (j + 1) := by
        rw [BitVec.toNat_add, BitVec.toNat_add, g26, g27, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      show BinOp.apply .add .W64 (E.load 4 8 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)) (g 27))
          (BitVec.ofNat 64 14))
        (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 26)
          (BitVec.ofNat 64 1)) (g 27)) (BitVec.ofNat 64 14)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [add64, add64, add64, mul64, mul64, add64, shr14, chunk_off, hs]
    · rw [e26, g26, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end

end

end ProverAsm.Layout.FillJob.Block
