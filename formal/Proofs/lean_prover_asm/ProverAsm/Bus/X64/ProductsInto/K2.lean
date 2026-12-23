module

public import ProverAsm.Heavy
public import ProverAsm.Bus.X64.ProductsInto.F
public import ProverAsm.Bus.X64.ProductsInto.K
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.ProductsInto.F
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProductsInto

/-!
# `gkr::products_into`: after the kernel's second call

`k2_step`: the sixteen products stored to the block's rows (`store_rows`); then the next block
(`o`), or the tail: its first row (`b`), a panic (`p18`) or, when the blocks cover every row, the
return (`Done`).
-/

namespace ProverAsm.Bus.X64.ProductsInto

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus.GkrProductsInto

set_option Elab.async false

@[expose] public section

sym_walk wK2 := run code (jumpTable code) cuts k2.i k2.S

/-- Output word `w` of the block (row `w / 3`, limb `w % 3`): the products' word at local
`srcOff w`, lane `w / 3 / 2` of the product `w / 3 % 2`. -/
def srcOff (w : Nat) : Nat :=
  64 + 192 * (w / 3 % 2) + 96 * (w / 3 / 2 / 4) + 32 * (w % 3) + 8 * (w / 3 / 2 % 4)

/-- The store-back, in each leaf's state: output byte `q` of the block is byte `q % 8` of the
products' word at local `srcOff (q / 8)`. -/
def StoreOk (Sy : SState) : Bool :=
  (List.range 384).all fun q => decide (findWrite 5 q Sy.mem = some (.load 3 (srcOff (q / 8)) 8, q % 8))

theorem wK2_S0 : StoreOk wK2.S0 = true := by heavy_decide
theorem wK2_S1 : StoreOk wK2.S1 = true := by heavy_decide
theorem wK2_S2 : StoreOk wK2.S2 = true := by heavy_decide

/-- The edge to `o`: the next block. -/
def σO2 : List (Nat × Sym) :=
  [(22, .bin .add .W64 (.var 22) (.lit 1)), (23, .bin .add .W64 (.lit 1536) (.var 23)),
    (24, .bin .add .W64 (.var 23) (.lit 176))]

/-- RDI at the tail's first row: four times the rows done. -/
def rdiS : Sym := .bin .mul .W64 doneS (.lit 4)

/-- The edge to `b`: the tail's first row, the rows the blocks wrote. -/
def σB : List (Nat × Sym) :=
  [(27, doneS), (28, .bin .add .W64 (.var 3) (.bin .mul .W64 (m3 doneS) (.lit 8))), (29, endS),
    (34, rdiS), (35, elemAt rdiS)] ++ tblLoads

/-- The rows, as the tail computes them: `(end - out) / 24` by the inverse of 3. -/
def rowsS : Sym :=
  .bin .mul .W64 (.bin .shr .W64 (.bin .sub .W64 endS (.var 3)) (.lit 3)) (.lit 12297829382473034411)

/-- The loop's test: another block. -/
def nextBlk : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.var 22) (.lit 1)) (.var 25))

/-- The tail's test: the rows done cover every row. -/
def allDone : SBool := .not (.cmp .ult .W64 doneS rowsS)

/-- The tail's bound check. -/
def inBounds : SBool := .cmp .ult .W64 rdiS (.var 4)

/-- The ranges a walk from `k2` writes. -/
def limK2 : List (Nat × Nat × Nat) := dirtyB ++ [(5, 0, 384)]

theorem k2_lim : (k2.dirty ++ limK2).all (fun q => q ∈ dirtyB ∨ q = (5, 0, 384)) := by decide

theorem inLim_split {env : Env} {l : List (Nat × Nat × Nat)} {a : BitVec 64}
    (hl : l.all (fun q => q ∈ dirtyB ∨ q = (5, 0, 384))) (h : InLim env l a) :
    InLim env dirtyB a ∨ InLim env [(5, 0, 384)] a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have := List.all_eq_true.mp hl q hq
  simp only [decide_eq_true_eq] at this
  rcases this with h | rfl
  · exact .inl ⟨q, h, b, sz, hb, h1, h2⟩
  · exact .inr ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩

section
variable [Host] {k S : Nat} {cur : List E} {m0 : MachineData}

/-- The block's outputs' address. -/
theorem outAt_eval (hpre : ProductsIntoPre S cur m0) {env : Env} (h3 : env.vars 3 = reg m0 .rdx)
    (hB : (env.vars 22).toNat < cur.length / 64) :
    outAt.eval env = reg m0 .rdx + BitVec.ofNat 64 (384 * (env.vars 22).toNat) := by
  show BinOp.apply .add .W64 (env.vars 3) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (env.vars 22)
    (BinOp.apply .mul .W64 (env.vars 22) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 7)) = _
  rw [bmul, badd, bshl _ (by decide), badd, shl7_m3 _ (blk_bound hpre hB), h3]

/-- The rows the blocks wrote. -/
theorem doneS_eval (hpre : ProductsIntoPre S cur m0) {env : Env}
    (h2 : env.vars 2 = BitVec.ofNat 64 (cur.length / 4)) :
    doneS.eval env = BitVec.ofNat 64 (16 * (cur.length / 64)) := by
  have hnw := len_bound hpre
  have hl : cur.length < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [done_eval h2 hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The rows. -/
theorem rowsS_eval (hpre : ProductsIntoPre S cur m0) {env : Env}
    (h2 : env.vars 2 = BitVec.ofNat 64 (cur.length / 4)) :
    rowsS.eval env = BitVec.ofNat 64 (cur.length / 4) := by
  have hnw := (pre_parts hpre).2.2.2.2.1.1
  unfold NoWrap at hnw
  show BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BinOp.apply .sub .W64 (endS.eval env)
    (env.vars 3)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 12297829382473034411) = _
  rw [endS_eval h2 (by omega), bsub, BitVec.add_comm (env.vars 3), BitVec.add_sub_cancel, bshr _ (by decide), bmul,
    ofNat_shr _ _ (by omega), show 24 * (cur.length / 4) / 2 ^ 3 = 3 * (cur.length / 4) by omega,
    mul_inv3 _ (by omega)]

/-- **The store-back**: the block's sixteen rows written, the others kept. -/
theorem store_rows (hpre : ProductsIntoPre S cur m0) (hS : 3704 ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k m0 48 (Out S m0) (Hout cur m0) k2 (Pk2 S cur m0) g st)
    {Sy : SState} (hm : Match (k2.envAt k g st.data) Sy st'.data) (hw : StoreOk Sy = true)
    (hlim : writesWithin Sy limK2 = true) :
    RowsOk cur m0 (· < 16 * ((g 22).toNat + 1)) st'.data.dmem ∧
      (k2.envAt k g st.data).base 5 = reg m0 .rdx + BitVec.ofNat 64 (384 * (g 22).toNat) := by
  have hP := hA.p
  have hblk := hP.blk
  have hb5 : (k2.envAt k g st.data).regions[5]? = some (g 26, 384) := rfl
  obtain ⟨-, -, -, h3, -⟩ := regions_base (k := k) (c := k2) rfl g st.data
  have h3r : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have h26 : g 26 = reg m0 .rdx + BitVec.ofNat 64 (384 * (g 22).toNat) := by
    have := hA.m.aliases outAt 5 0 rfl
    rw [Env.base_eq hb5, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [← this]
    exact outAt_eval hpre h3r hblk
  have hnwo := (pre_parts hpre).2.2.2.2.2.2.2.2.1.1
  unfold NoWrap at hnwo
  have hro : (reg m0 .rdx + BitVec.ofNat 64 (384 * (g 22).toNat)).toNat =
      (reg m0 .rdx).toNat + 384 * (g 22).toNat := toNat_add_ofNat _ _ (by omega)
  refine ⟨fun j hj hR q hq => ?_, by rw [Env.base_eq hb5, h26]⟩
  rw [E.toBytes_length] at hq
  have hja : (reg m0 .rdx + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 q).toNat =
      (reg m0 .rdx).toNat + (24 * j + q) := by
    rw [addr_add, toNat_add_ofNat _ _ (by omega)]
  by_cases hjB : j < 16 * (g 22).toNat
  · -- an earlier row: kept
    have hsame := hm.sameOutside_within hA.wf hlim
    rw [hsame _ fun h => ?_]
    · exact hP.rows j hj hjB q (by rw [E.toBytes_length]; exact hq)
    rcases inLim_split (by decide) h with h | h
    · exact out_not_scratch0 hpre ((out_iff hpre).mpr (by rw [hja]; omega))
        (scratch_dirty hpre hS rfl hA.fixed hP.loc hP.ret h)
    · obtain ⟨q', hq', b, sz, hb, h1, h2⟩ := h
      rw [List.mem_singleton] at hq'
      subst hq'
      rw [show (k2.envAt k g st.data).regions[5]? = _ from hb5] at hb
      cases hb
      rw [hja, h26, hro] at h1
      omega
  · -- a row of the block
    have hr : j - 16 * (g 22).toNat < 16 := by omega
    obtain ⟨r, rfl⟩ : ∃ r, j = 16 * (g 22).toNat + r := ⟨j - 16 * (g 22).toNat, by omega⟩
    have ea : reg m0 .rdx + BitVec.ofNat 64 (24 * (16 * (g 22).toNat + r)) + BitVec.ofNat 64 q =
        g 26 + BitVec.ofNat 64 (24 * r + q) := by
      rw [h26, addr_add, addr_add]; congr 2; omega
    have hw' := of_decide_eq_true (List.all_eq_true.mp hw (24 * r + q) (List.mem_range.mpr (by omega)))
    rw [ea, hm.mem 5 (g 26) 384 hb5 _ (by omega)]
    unfold memByte
    rw [hw']
    show some (byteOf ((k2.envAt k g st.data).load 3 _ 8) _) = _
    have hR : (prodRow cur (16 * (g 22).toNat + r)).toBytes[q]? =
        some (byteOf (limbW (prodRow cur (16 * (g 22).toNat + r)) ⟨q / 8, by omega⟩) (q % 8)) := by
      have := E.toBytes_getElem? (prodRow cur (16 * (g 22).toNat + r)) (k := q / 8) (t := q % 8)
        (by omega) (by omega)
      rwa [show 8 * (q / 8) + q % 8 = q by omega] at this
    rw [byteOf_load (by omega) le_rfl, Env.base_eq h3,
      show (k2.envAt k g st.data).mem0 = st.data.dmem from rfl,
      show srcOff ((24 * r + q) / 8) + (24 * r + q) % 8 =
        (64 + 192 * (r % 2)) + (96 * (r / 2 / 4) + (32 * (q / 8) + (8 * (r / 2 % 4) + q % 8))) by
        unfold srcOff; omega, ← addr_add, ← List.getElem?_eq_getElem, hR]
    have hp : 4 * (r / 2 / 4) + r / 2 % 4 = r / 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one r with hk | hk
    · have := hP.p0.byte (h := r / 2 / 4) (k := q / 8) (i := r / 2 % 4) (t := q % 8) (by omega)
        (by omega) (by omega) (by omega)
      rw [hk, show 64 + 192 * 0 = 64 from rfl, this, Option.getD_some]
      have e := prodX8_grp cur (g 22).toNat 0 ⟨r / 2, by omega⟩
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at e
      rw [show (⟨4 * (r / 2 / 4) + r / 2 % 4, by omega⟩ : Fin 8) = ⟨r / 2, by omega⟩ from Fin.ext hp, e,
        show 16 * (g 22).toNat + 2 * (r / 2) = 16 * (g 22).toNat + r by omega]
    · have := hP.p1.byte (h := r / 2 / 4) (k := q / 8) (i := r / 2 % 4) (t := q % 8) (by omega)
        (by omega) (by omega) (by omega)
      rw [hk, show 64 + 192 * 1 = 256 from rfl, this, Option.getD_some]
      have e := prodX8_grp cur (g 22).toNat 1 ⟨r / 2, by omega⟩
      simp only [Nat.mul_one] at e
      rw [show (⟨4 * (r / 2 / 4) + r / 2 % 4, by omega⟩ : Fin 8) = ⟨r / 2, by omega⟩ from Fin.ext hp, e,
        show 16 * (g 22).toNat + 2 * (r / 2) + 1 = 16 * (g 22).toNat + r by omega]

omit [Host] in
/-- Small products of literals. -/
theorem ofNat_mul_small (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

omit [Host] in
/-- `(x + 2x) · 8`, `leaq (x, x, 2)` then `· 8`: `24 x`. -/
theorem m3x8 (x : Nat) (h : 24 * x < 2 ^ 64) :
    (BitVec.ofNat 64 x + BitVec.ofNat 64 x * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 =
      BitVec.ofNat 64 (24 * x) := by
  rw [ofNat_mul_small _ _ (by omega) (by omega), ← BitVec.ofNat_add,
    ofNat_mul_small _ _ (by omega) (by omega)]
  congr 1; omega

/-- A range that misses the stack, the GOT slot and the table misses a cut's first five regions. -/
theorem apart_low (hpre : ProductsIntoPre S cur m0) (hS : 3704 ≤ S) {B : Cut2} (hBrs : B.rs.take 5 = baseRs)
    {g' : Nat → BitVec 64} (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48)
    (h18 : g' 18 = gotAddr "memcpy") (h19 : g' 19 = tblAddr) (hl : LocOk m0 (g' 20))
    (h21 : g' 21 = g' 20 - BitVec.ofNat 64 8) {b : BitVec 64} {n : Nat}
    (hst : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) (hgot : Apart b n (gotAddr "memcpy") 8)
    (htb : Apart b n tblAddr 32) {r2 : Nat} {b2 : BitVec 64} {n2 : Nat} (hr : r2 < 5)
    (hb2 : (B.regions g')[r2]? = some (b2, n2)) : Apart b n b2 n2 := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := regions_base (k := 0) hBrs g' m0
  have hsf := stack_facts hpre
  have h48 := rsp_sub_toNat hpre (n := 48) (by omega)
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hl
  have l8 : (g' 20 - BitVec.ofNat 64 8).toNat = (g' 20).toNat - 8 := ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  unfold Apart at hst ⊢
  rw [rsp_sub_toNat hpre le_rfl] at hst
  have hr' : ∀ x, (B.envAt 0 g' m0).regions[r2]? = some x → (b2, n2) = x := fun x hx => by
    rw [show (B.envAt 0 g' m0).regions = B.regions g' from rfl, hb2] at hx
    exact Option.some.inj hx
  interval_cases r2
  · cases hr' _ e0; rw [h17, h48]; omega
  · cases hr' _ e1; rw [h18]; exact hgot
  · cases hr' _ e2; rw [h19]; exact htb
  · cases hr' _ e3; omega
  · cases hr' _ e4; rw [h21, l8]; omega

/-- A walk from `k2` keeps `Base`'s memory: its writes are the scratch stack's and the block's
outputs'. -/
theorem mem_k2 (hpre : ProductsIntoPre S cur m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hout cur m0) k2 (Pk2 S cur m0) g st)
    (h5 : (k2.envAt k g st.data).base 5 = reg m0 .rdx + BitVec.ofNat 64 (384 * (g 22).toNat))
    {a : BitVec 64} (ha : InLim (k2.envAt k g st.data) [(5, 0, 384)] a) : outR cur m0 a := by
  have hP := hA.p
  have hblk := hP.blk
  have hnwo := (pre_parts hpre).2.2.2.2.2.2.2.2.1.1
  unfold NoWrap at hnwo
  obtain ⟨q', hq', b, sz, hb, h1, h2⟩ := ha
  rw [List.mem_singleton] at hq'
  subst hq'
  rw [← Env.base_eq hb, h5, toNat_add_ofNat _ _ (by omega)] at h1 h2
  exact (out_iff hpre).mpr (by simp only at h1 h2; omega)

theorem g29_eq {env : Env} (hpre : ProductsIntoPre S cur m0) (h3 : env.vars 3 = reg m0 .rdx)
    (h2 : env.vars 2 = BitVec.ofNat 64 (cur.length / 4)) :
    gOf σB env 29 = reg m0 .rdx + BitVec.ofNat 64 (24 * (cur.length / 4)) := by
  have hnw := (pre_parts hpre).2.2.2.2.1.1
  unfold NoWrap at hnw
  show endS.eval env = _
  rw [endS_eval h2 (by omega), h3]

/-- **After the kernel's second call**: the store-back, then the next block, the tail's first row
or the return. -/
theorem k2_step (hp : Placed code k) (hpre : ProductsIntoPre S cur m0) (hS : 3704 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out S m0) (Hout cur m0) k2 (Pk2 S cur m0) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 48 (Out S m0) (Hout cur m0) o (Po S cur m0) g' st' ∧
        (g' 22).toNat = (g 22).toNat + 1) ∨
      (∃ g', At2 k m0 48 (Out S m0) (Hout cur m0) b (Pb S cur m0) g' st') ∨
      Done S cur m0 st') st := by
  have hP := hA.p
  have hB := hP.toBase
  have hblk := hP.blk
  obtain ⟨h4, h2, h3r, h5r, hl24⟩ := lens_of hpre hA.fixed
  have h63 := len_bound hpre
  have hnwo := (pre_parts hpre).2.2.2.2.2.2.2.2.1.1
  unfold NoWrap at hnwo
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
  have h18 := g18_of hA rfl rfl
  have h19 := g19_of hA rfl rfl
  have htal := (tbl_parts hpre).2.2.2
  have hsf := stack_facts hpre
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hP.loc
  have e2 : (k2.envAt k g st.data).vars 2 = BitVec.ofNat 64 (cur.length / 4) := h2
  have hdone := doneS_eval hpre e2
  have hrows := rowsS_eval hpre e2
  have hB1 : (BinOp.apply .add .W64 (g 22) (BitVec.ofNat 64 1)).toNat = (g 22).toNat + 1 := by
    rw [badd, toNat_add_ofNat _ _ (by omega)]
  have hnb : (g 25).toNat = cur.length / 64 := by
    rw [hP.nbw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : nextBlk.eval (k2.envAt k g st.data) = !decide ((g 22).toNat + 1 = cur.length / 64) := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 22) (BitVec.ofNat 64 1)) (g 25)) = _
    rw [beq64]
    congr 1
    by_cases h : (g 22).toNat + 1 = cur.length / 64
    · simp only [h, decide_true, beq_iff_eq]
      exact BitVec.eq_of_toNat_eq (by rw [hB1, hnb, h])
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro he; exact h (by rw [← hB1, he, hnb])
  have hall : allDone.eval (k2.envAt k g st.data) =
      !decide (16 * (cur.length / 64) < cur.length / 4) := by
    show (!CmpOp.apply .ult .W64 (doneS.eval _) (rowsS.eval _)) = _
    rw [bult, hdone, hrows, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hsome : someDone.eval (k2.envAt k g st.data) = !decide (16 * (cur.length / 64) = 0) := by
    rw [someDone_eval e2 (by omega)]
    congr 2
    apply propext; omega
  have hin : inBounds.eval (k2.envAt k g st.data) = decide (4 * (16 * (cur.length / 64)) < cur.length) := by
    show CmpOp.apply .ult .W64 (BinOp.apply .mul .W64 (doneS.eval _) (BitVec.ofNat 64 4)) (g 4) = _
    rw [bult, bmul, hdone, ofNat_mul_small _ _ (by omega) (by omega), h4, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm (16 * _) 4]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wK2
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the next block
    have c1 : nextBlk.eval (k2.envAt k g st.data) = true := hc.1
    rw [hnext] at c1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c1
    obtain ⟨hrw, h5⟩ := store_rows hpre hS hA hm wK2_S0 (by decide +kernel)
    have hM := mem_leaf hB.mem rfl hm hA.wf (lim := limK2) (by decide +kernel) fun a ha =>
      (inLim_split (by decide) ha).elim (fun h => W_dirty hpre hS rfl hA.fixed hB.loc hB.ret h)
        fun h => .inr (mem_k2 hpre hA h5 h)
    have g22 : ((gOf σO2 (k2.envAt k g st.data)) 22).toNat = (g 22).toNat + 1 := hB1
    have g24 : (gOf σO2 (k2.envAt k g st.data)) 24 = reg m0 .rdi + BitVec.ofNat 64 (1536 * ((g 22).toNat + 1)) := by
      show BinOp.apply .add .W64 (g 23) (BitVec.ofNat 64 176) = _
      rw [badd, hP.r14, addr_add, addr_add,
        show 1536 * (g 22).toNat + 1360 + 176 = 1536 * ((g 22).toNat + 1) by omega]
    obtain ⟨hmp, hnw, hap, hnot⟩ := input_part hpre (by omega) (o := 1536 * ((g 22).toNat + 1))
      (n := 1536) (by decide) (by omega)
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    refine .done _ (.inl ⟨_, hA.next (B := o) hm hpc (σ := σO2) (p := 5) (lim := limK2)
      (by decide +kernel) ?_ ?_ (alignB_ok (c := o) (g := gOf σO2 (k2.envAt k g st.data)) rfl hB.loc h19 htal _) ?_
      ⟨⟨hM, (hm.df).trans hB.df, hB.loc, hB.ret⟩, by rw [g22]; omega, hP.nbw, by rw [g24, g22], ?_,
        by rw [g22]; exact hrw⟩, g22⟩)
    · -- the block's inputs
      intro r hr bb n hb
      have hb5 : (o.regions (gOf σO2 (k2.envAt k g st.data)))[5]? = some (reg m0 .rdi + BitVec.ofNat 64 (1536 * ((g 22).toNat + 1)), 1536) := by
        rw [← g24]; rfl
      have hr5 : r = 5 := by
        have := regions_lt (B := o.toCut) hb
        simp [o, baseRs] at this; omega
      subst hr5
      rw [hb5] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨hgn, -, hgi, -⟩ := got_facts hpre
      obtain ⟨htn, -, -, -⟩ := tbl_parts hpre
      have hti := tbl_apart_in hpre (by omega)
      unfold NoWrap at hgn htn hnw
      unfold Apart at hgi hti
      have hnwi := (pre_parts hpre).2.2.2.2.1.1
      unfold NoWrap at hnwi
      have hle : 1536 * ((g 22).toNat + 1) + 1536 ≤ 24 * cur.length := by omega
      have he := toNat_add_ofNat (reg m0 .rdi) (1536 * ((g 22).toNat + 1)) (by omega)
      refine ⟨fun i hi => hk _ (hmp i hi), by unfold NoWrap; omega, fun r2 b2 n2 hne hb2 hro => ?_,
        fun _ i hi => (hnot i hi).2, fun h => absurd h (by decide)⟩
      have hr6 : r2 < 5 := by
        have := regions_lt (B := o.toCut) hb2
        simp [o, baseRs] at this; omega
      exact apart_low hpre hS (B := o) (g' := gOf σO2 (k2.envAt k g st.data)) rfl h17 h18 h19 hB.loc
        hB.ret hap
        (by unfold Apart; omega) (by unfold Apart; omega) hr6 hb2
    · -- the aliases
      intro q hq
      simp only [o, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact alias_ret (k := k) (c := o) (g := gOf σO2 (k2.envAt k g st.data)) rfl hB.ret _
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 1536) (g 23) =
          BinOp.apply .add .W64 (g 23) (BitVec.ofNat 64 176) + BitVec.ofInt 64 1360
        rw [badd, badd, BitVec.add_assoc, show BitVec.ofNat 64 176 + BitVec.ofInt 64 1360 =
          BitVec.ofNat 64 1536 from rfl, BitVec.add_comm]
    · intro a h
      rcases h with h | h
      · rcases inLim_split (by decide) h with h | h
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)
        · exact .inr (mem_k2 hpre hA h5 h)
      · exact .inr h
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 1536) (g 23) = _
      rw [g24, badd, hP.r14, BitVec.add_comm (BitVec.ofNat 64 1536), addr_add, addr_add, addr_add,
        show 1536 * (g 22).toNat + (1360 + 1536) = 1536 * ((g 22).toNat + 1) + 1360 by omega]
  · -- the return: the blocks wrote every row
    have c1 : allDone.eval (k2.envAt k g st.data) = true := hc.1
    have c3 : nextBlk.eval (k2.envAt k g st.data) = false := hc.2.2.1
    rw [hall] at c1
    rw [hnext] at c3
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.not_eq_false', decide_eq_true_eq] at c1 c3
    obtain ⟨hrw, h5⟩ := store_rows hpre hS hA hm wK2_S1 (by decide +kernel)
    have hM := mem_leaf hB.mem rfl hm hA.wf (lim := limK2) (by decide +kernel) fun a ha =>
      (inLim_split (by decide) ha).elim (fun h => W_dirty hpre hS rfl hA.fixed hB.loc hB.ret h)
        fun h => .inr (mem_k2 hpre hA h5 h)
    obtain ⟨h1, h2', h3, -⟩ := hA.exit hm hpc (lim := limK2) (by decide +kernel)
    refine .done _ (.inr (.inr (.inl ⟨h1, h2', post_of hpre hM ((hm.df).trans hB.df) ?_ ?_
      (fun j hj _ => hrw j hj (by omega)) h3⟩)))
    · rw [show reg st'.data .rax = _ from hm.regs .rax (.var 3) rfl]; exact h3r
    · rw [show reg st'.data .rdx = _ from hm.regs .rdx (.var 2) rfl]
      show (g 2).toNat = _
      rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · -- the tail's first row
    have c1 : inBounds.eval (k2.envAt k g st.data) = true := hc.1
    have c2 : allDone.eval (k2.envAt k g st.data) = false := hc.2.1
    have c4 : nextBlk.eval (k2.envAt k g st.data) = false := hc.2.2.2.1
    rw [hin] at c1
    rw [hall] at c2
    rw [hnext] at c4
    simp only [decide_eq_true_eq, Bool.not_eq_false', Bool.not_eq_false'] at c1 c2 c4
    obtain ⟨hrw, h5⟩ := store_rows hpre hS hA hm wK2_S2 (by decide +kernel)
    have hM := mem_leaf hB.mem rfl hm hA.wf (lim := limK2) (by decide +kernel) fun a ha =>
      (inLim_split (by decide) ha).elim (fun h => W_dirty hpre hS rfl hA.fixed hB.loc hB.ret h)
        fun h => .inr (mem_k2 hpre hA h5 h)
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hnwi := (pre_parts hpre).2.2.2.2.1.1
    unfold NoWrap at hnwi
    have hd4 : 4 * (16 * (cur.length / 64)) + 4 ≤ cur.length := by omega
    have g27 : gOf σB (k2.envAt k g st.data) 27 = BitVec.ofNat 64 (16 * (cur.length / 64)) := hdone
    have g27n : (gOf σB (k2.envAt k g st.data) 27).toNat = 16 * (cur.length / 64) := by
      rw [g27, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hrdi : rdiS.eval (k2.envAt k g st.data) = BitVec.ofNat 64 (4 * (16 * (cur.length / 64))) := by
      show BinOp.apply .mul .W64 (doneS.eval _) (BitVec.ofNat 64 4) = _
      rw [bmul, hdone, ofNat_mul_small _ _ (by omega) (by omega), Nat.mul_comm]
    have g34 : gOf σB (k2.envAt k g st.data) 34 = BitVec.ofNat 64 (4 * (16 * (cur.length / 64))) := hrdi
    have g35 : gOf σB (k2.envAt k g st.data) 35 =
        reg m0 .rdi + BitVec.ofNat 64 (96 * (16 * (cur.length / 64))) := by
      show BinOp.apply .add .W64 (g 5) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (rdiS.eval _)
        (BinOp.apply .mul .W64 (rdiS.eval _) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      simp only [badd, bmul]
      rw [hrdi, m3x8 _ (by omega), h5r]; congr 2; omega
    have g28 : gOf σB (k2.envAt k g st.data) 28 =
        reg m0 .rdx + BitVec.ofNat 64 (24 * (16 * (cur.length / 64))) := by
      show BinOp.apply .add .W64 (g 3) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (doneS.eval _)
        (BinOp.apply .mul .W64 (doneS.eval _) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      simp only [badd, bmul]
      rw [hdone, m3x8 _ (by omega), h3r]
    have hb2 : (k2.envAt k g st.data).base 2 = tblAddr := by
      rw [Env.base_eq (regions_base (k := k) (c := k2) rfl g st.data).2.2.1, h19]
    obtain ⟨hmpi, hnwi', hapi, hnoti⟩ := input_part hpre (by omega) (o := 96 * (16 * (cur.length / 64)))
      (n := 96) (by decide) (by omega)
    obtain ⟨hmpo, hnwo', hapo, -, hnoto⟩ := output_part hpre (by omega)
      (o := 24 * (16 * (cur.length / 64))) (n := 24) (by decide) (by omega)
    obtain ⟨hgn, -, hgi, hgo⟩ := got_facts hpre
    obtain ⟨htn, -, -, -⟩ := tbl_parts hpre
    have hti := tbl_apart_in hpre (by omega)
    have hto := tbl_apart_out hpre (by omega)
    have hio := (pre_parts hpre).2.2.2.2.2.2.2.2.2.1
    unfold NoWrap at hgn htn hnwi' hnwo'
    unfold Apart at hgi hgo hti hto hio
    have hei := toNat_add_ofNat (reg m0 .rdi) (96 * (16 * (cur.length / 64))) (by omega)
    have heo := toNat_add_ofNat (reg m0 .rdx) (24 * (16 * (cur.length / 64))) (by omega)
    have hb5 : (b.regions (gOf σB (k2.envAt k g st.data)))[5]? =
        some (reg m0 .rdi + BitVec.ofNat 64 (96 * (16 * (cur.length / 64))), 96) := by
      rw [← g35]; rfl
    have hb6 : (b.regions (gOf σB (k2.envAt k g st.data)))[6]? =
        some (reg m0 .rdx + BitVec.ofNat 64 (24 * (16 * (cur.length / 64))), 24) := by
      rw [← g28]; rfl
    have hlow := fun {bb : BitVec 64} {nn : Nat} (hst : Apart bb nn (rspOf m0 - BitVec.ofNat 64 S) (S + 8))
        (hg : Apart bb nn (gotAddr "memcpy") 8) (ht : Apart bb nn tblAddr 32) {r2 : Nat} {b2 : BitVec 64}
        {n2 : Nat} (hr : r2 < 5) (h : (b.regions (gOf σB (k2.envAt k g st.data)))[r2]? = some (b2, n2)) =>
      apart_low hpre hS (B := b) (g' := gOf σB (k2.envAt k g st.data)) rfl h17 h18 h19 hB.loc hB.ret
        hst hg ht hr h
    refine .done _ (.inr (.inl ⟨_, hA.next (B := b) hm hpc (σ := σB) (p := 5) (lim := limK2)
      (by decide +kernel) ?_ ?_ (alignB_ok (c := b) (g := gOf σB (k2.envAt k g st.data)) rfl hB.loc h19
        htal _) ?_
      ⟨⟨hM, (hm.df).trans hB.df, hB.loc, hB.ret⟩, by rw [g27n]; omega, by rw [g28, g27n],
        g29_eq hpre h3r h2, ?_, by rw [g34, g27n], by rw [g35, g27n], ?_⟩⟩))
    · -- the row's tuple and its output, new at the edge
      intro r hr bb n hb
      have hr7 : r < 7 := by
        have := regions_lt (B := b.toCut) hb
        simpa [b, baseRs] using this
      have hlt : ∀ r2 b2 n2, (b.regions (gOf σB (k2.envAt k g st.data)))[r2]? = some (b2, n2) →
          r2 < 7 := fun r2 b2 n2 h => by
        have := regions_lt (B := b.toCut) h
        simpa [b, baseRs] using this
      interval_cases r
      · rw [hb5] at hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine ⟨fun i hi => hk _ (hmpi i hi), by unfold NoWrap; omega, fun r2 b2 n2 hne hb2 _ => ?_,
          fun _ i hi => (hnoti i hi).2, fun h => absurd h (by decide)⟩
        have := hlt r2 b2 n2 hb2
        by_cases h6 : r2 = 6
        · subst h6
          rw [hb6] at hb2
          simp only [Option.some.injEq, Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          unfold Apart; omega
        · exact hlow hapi (by unfold Apart; omega) (by unfold Apart; omega) (by omega) hb2
      · rw [hb6] at hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        refine ⟨fun i hi => hk _ (hmpo i hi), by unfold NoWrap; omega, fun r2 b2 n2 hne hb2 _ => ?_,
          fun _ i hi => hnoto i hi, fun h => absurd h (by decide)⟩
        have := hlt r2 b2 n2 hb2
        by_cases h5' : r2 = 5
        · subst h5'
          rw [hb5] at hb2
          simp only [Option.some.injEq, Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          unfold Apart; omega
        · exact hlow hapo (by unfold Apart; omega) (by unfold Apart; omega) (by omega) hb2
    · -- the aliases
      have hb35 : (b.envAt k (gOf σB (k2.envAt k g st.data)) st'.data).base 5 =
          reg m0 .rdi + BitVec.ofNat 64 (96 * (16 * (cur.length / 64))) :=
        Env.base_eq (show (b.envAt k _ st'.data).regions[5]? = _ from hb5)
      have hel : ∀ j : Nat, j < 4 → (elemAt (.bin .add .W64 (.var 34) (.lit j))).eval
          (b.envAt k (gOf σB (k2.envAt k g st.data)) st'.data) =
          reg m0 .rdi + BitVec.ofNat 64 (24 * (4 * (16 * (cur.length / 64)) + j)) := fun j hj => by
        show BinOp.apply .add .W64 (g 5) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
          (BinOp.apply .add .W64 (gOf σB (k2.envAt k g st.data) 34) (BitVec.ofNat 64 j))
          (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (gOf σB (k2.envAt k g st.data) 34)
            (BitVec.ofNat 64 j)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
        simp only [badd, bmul]
        rw [g34, ← BitVec.ofNat_add, m3x8 _ (by omega), h5r]
      intro q hq
      simp only [b, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact alias_ret (k := k) (c := b) (g := gOf σB (k2.envAt k g st.data)) rfl hB.ret st'.data
      · show (elemAt (.var 34)).eval _ = _ + BitVec.ofInt 64 0
        have := hel 0 (by decide)
        rw [show (elemAt (.bin .add .W64 (.var 34) (.lit 0))).eval
          (b.envAt k (gOf σB (k2.envAt k g st.data)) st'.data) =
          (elemAt (.var 34)).eval (b.envAt k (gOf σB (k2.envAt k g st.data)) st'.data) by
            show BinOp.apply .add .W64 (g 5) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
              (BinOp.apply .add .W64 (gOf σB (k2.envAt k g st.data) 34) (BitVec.ofNat 64 0))
              (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (gOf σB (k2.envAt k g st.data) 34)
                (BitVec.ofNat 64 0)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
            rw [badd (gOf σB (k2.envAt k g st.data) 34), BitVec.add_zero]; rfl] at this
        rw [this, hb35, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        congr 2; omega
      · show _ = _ + BitVec.ofInt 64 48
        rw [hel 2 (by decide), hb35, show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 from rfl, addr_add]
        congr 2; omega
      · show _ = _ + BitVec.ofInt 64 72
        rw [hel 3 (by decide), hb35, show BitVec.ofInt 64 72 = BitVec.ofNat 64 72 from rfl, addr_add]
        congr 2; omega
    · intro a h
      rcases h with h | h
      · rcases inLim_split (by decide) h with h | h
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)
        · exact .inr (mem_k2 hpre hA h5 h)
      · exact .inr h
    · intro i hi
      interval_cases i
      · exact load_tbl hpre hB.mem (i := 0) rfl hb2 (by decide)
      · exact load_tbl hpre hB.mem (i := 1) rfl hb2 (by decide)
      · exact load_tbl hpre hB.mem (i := 2) rfl hb2 (by decide)
      · exact load_tbl hpre hB.mem (i := 3) rfl hb2 (by decide)
    · intro j hj hR
      rw [g27n] at hR
      exact hrw j hj (by omega)
  · -- `panic_bounds_check`: impossible, the first row is in bounds
    have c1 : inBounds.eval (k2.envAt k g st.data) = false := hc.1
    have c2 : allDone.eval (k2.envAt k g st.data) = false := hc.2.1
    rw [hin] at c1
    rw [hall] at c2
    simp only [decide_eq_false_iff_not, Bool.not_eq_false', decide_eq_true_eq] at c1 c2
    omega
  · -- the tail's head: impossible, the blocks wrote rows
    have c1 : someDone.eval (k2.envAt k g st.data) = false := hc.1
    have c2 : nextBlk.eval (k2.envAt k g st.data) = false := hc.2.1
    rw [hsome] at c1
    rw [hnext] at c2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c1 c2
    omega

end

end

end ProverAsm.Bus.X64.ProductsInto
