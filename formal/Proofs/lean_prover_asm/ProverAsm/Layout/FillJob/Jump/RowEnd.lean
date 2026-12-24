module

public import ProverAsm.Layout.FillJob.Jump.RowStepsT
public import ProverAsm.Layout.FillJob.Jump.WalksEnd8
public import ProverAsm.Layout.FillJob.Jump.RowStepsO
public import ProverAsm.Layout.FillJob.Jump.BackSteps

/-!
# `JUMP`'s row loop: the row's end

After lookup 8 (`bytecode_read`'s `g_at`, from `cG8`, `cZ8` or `cM8`) the walk stores the row's 14 values in the
buffer's row `j` (`row_end_buf`: the buffer `fwd (j + 1)`), takes the row's condition `c` (`oc`'s cell) into the
running product (`c = 0` keeps it, else it is multiplied by `c`, `mulR`), then goes on to the next row's head (`cR`,
`to_R`) or, at the block's last row, calls `F64::inv` on the product (`cV`, `to_V`). The edges' ghosts are the
checks `end_cX8_n` of `Jump.WalksEnd8`.
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables
open ProverAsm.Contract.Layout.FillJobJump (code frameSize bufOff)
open ProverAsm.Contract.Layout.F64Inv (InvTablesSpec InvTablesPost invTables)
open LeanVM.Parameters (K)

@[expose] public section

/-! ## The model -/

/-- **The forward pass's buffer after row `j`**: row `j` with the product before it, the rows before as they were. -/
theorem fwd_succ_cell (a : FillArgs) (t : Nat) {j c kk : Nat} (hc : c < 14) (hk : kk < 32) :
    cellOf (fwd a t (j + 1)) c kk =
      if kk = j then (jumpRow (jctx a) (row a t j) (prefProd (cond a t) j)).getD c 0 else cellOf (fwd a t j) c kk := by
  have hk' : kk < runRows := hk
  rw [cellOf_get _ hc hk', cellOf_get _ hc hk', fwd_get a t _ c hc kk hk', fwd_get a t _ c hc kk hk']
  by_cases h : kk = j
  · subst h
    rw [ite_eq_left (Nat.lt_succ_self _), ite_eq_left rfl]
  · rw [ite_eq_right h]
    by_cases h' : kk < j
    · rw [ite_eq_left (by omega), ite_eq_left h']
    · rw [ite_eq_right (by omega), ite_eq_right h']

section
variable {J : Job} {j : Nat}

/-- **Row `j`'s row of the table**, its `Op` a `Jump`: its indices' `g_at`s, its cells' low limbs, the product, the
taken indicator. -/
theorem jumpRow_row
    (hprog : (jctx J.a).prog.getD (J.r j).pc default = .jump (J.idx j 2) (J.idx j 3) (J.idx j 4)) (acc : K) :
    jumpRow (jctx J.a) (J.r j) acc = #[(jctx J.a).gAt (J.idx j 0), (jctx J.a).gAt (J.idx j 1),
      (jctx J.a).gAt (J.idx j 2), (jctx J.a).gAt (J.idx j 3), (jctx J.a).gAt (J.idx j 4),
      ((jctx J.a).mem (J.cidx j 0)).limb 0, ((jctx J.a).mem (J.cidx j 1)).limb 0,
      ((jctx J.a).mem (J.cidx j 2)).limb 0, (jctx J.a).gAt (J.idx j 5), (jctx J.a).gAt (J.idx j 6),
      (jctx J.a).gAt (J.idx j 7), (jctx J.a).gAt (J.idx j 8), acc,
      bitK (((jctx J.a).mem (J.cidx j 0)).limb 0 != 0)] := by
  unfold jumpRow
  rw [hprog]
  rfl

/-- **Row `j`'s condition** is `oc`'s cell's low limb. -/
theorem cond_eq (hprog : (jctx J.a).prog.getD (J.r j).pc default = .jump (J.idx j 2) (J.idx j 3) (J.idx j 4)) :
    cond J.a J.t j = ((jctx J.a).mem (J.cidx j 0)).limb 0 := by
  unfold cond jumpCond
  rw [jumpRow_row hprog]
  rfl

end

/-! ## The walks' values -/

section
variable [Kraken.Labels] {env : Env}

/-- **The test `c = 0`** of the cell `c` in ghost 228. -/
theorem eval_c0 {x : K} (h : (Sym.var 228).eval env = kWord x) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.var 228) (.var 228)) (.lit 0)).eval env = decide (x = 0) := by
  have e : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 228) (.var 228)) (.lit 0)).eval env = (kWord x == 0#64) := by
    simp only [SBool.eval, Sym.eval] at h ⊢
    simp only [h, BinOp.apply, ext_W64, low_W64, BitVec.and_self, ProverAsm.Bus.X64.Coarsen.eq64]
  rw [e]
  by_cases hx : x = 0
  · subst hx
    simp [kWord_zero]
  · have hk : kWord x ≠ 0#64 := fun h => hx (kWord_inj (h.trans kWord_zero.symm))
    simp [hx, hk]

/-- **The taken indicator** of the cell `c` in ghost 228: `bitK (c ≠ 0)`. -/
theorem eval_bitS {x : K} (h : (Sym.var 228).eval env = kWord x) : bitS.eval env = kWord (bitK (x != 0)) := by
  have hc := eval_c0 h
  simp only [bitS, Sym.eval, SBool.eval] at hc ⊢
  by_cases hx : x = 0
  · subst hx
    simp only [decide_true] at hc
    simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [hx, decide_false] at hc
    simp only [hc, Bool.not_false, ↓reduceIte]
    rw [show (x != 0) = true from bne_iff_ne.mpr hx]
    rfl

/-- **The block's last row**: the test `len = j + 1`. -/
theorem eval_end {len j : Nat} (h225 : (Sym.var 225).eval env = BitVec.ofNat 64 len)
    (h27 : (Sym.var 27).eval env = BitVec.ofNat 64 j) (hl : len ≤ 32) (hj : j < len) :
    (SBool.cmp .eq .W64 (.var 225) (.bin .add .W64 (.var 27) (.lit 1))).eval env = decide (len = j + 1) := by
  simp only [SBool.eval, Sym.eval] at h225 h27 ⊢
  simp only [h225, h27, BinOp.apply, ext_W64, low_W64, ProverAsm.Bus.X64.Coarsen.eq64, ← BitVec.ofNat_add]
  by_cases h : len = j + 1
  · simp [h]
  · have hne : BitVec.ofNat 64 len ≠ BitVec.ofNat 64 (j + 1) := fun e => h (by
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this)
    simp [h, hne]

end

/-- `F64::inv` of a word of `K` is its inverse's word. -/
theorem inv64_kWord (x : K) : ProverAsm.FieldE.inv64 (kWord x) = kWord x⁻¹ := by
  have h := ProverAsm.FieldE.kOf_inv64 (kWord x)
  rw [show ProverAsm.FieldE.kOf (kWord x) = x from ProverAsm.FieldE.kOf_lane x] at h
  rw [← h]
  rfl

section
variable [Host] {k : Nat} {J : Job}

/-- **The row's 14 values** as the row's end stores them (`rowVals`): row `j`'s row of the table with the product
before it. -/
theorem row_vals {c : Cut2} {kk : Nat} {g : Nat → BitVec 64} {d : MachineData} {j : Nat}
    (hprog : (jctx J.a).prog.getD (J.r j).pc default = .jump (J.idx j 2) (J.idx j 3) (J.idx j 4))
    (hD : Done J j 8 g) (hCl : Cells J j 3 g) (h229 : g 229 = J.accW j) {v : Sym}
    (hv : v.eval (c.envAt kk g d) = J.gw j 8) :
    ∀ i < 14, ((rowVals v).getD i (.lit 0)).eval (c.envAt kk g d) =
      kWord ((jumpRow (jctx J.a) (J.r j) (prefProd (cond J.a J.t) j)).getD i 0) := by
  intro i hi
  rw [jumpRow_row hprog]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨
    i = 11 ∨ i = 12 ∨ i = 13) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hD 0 (by decide)
  · exact hD 1 (by decide)
  · exact hD 2 (by decide)
  · exact hD 3 (by decide)
  · exact hD 4 (by decide)
  · exact hCl.1 (by decide)
  · exact hCl.2.1 (by decide)
  · exact hCl.2.2 (by decide)
  · exact hD 5 (by decide)
  · exact hD 6 (by decide)
  · exact hD 7 (by decide)
  · exact hv
  · exact h229
  · exact eval_bitS (hCl.1 (by decide))

/-- **The buffer after the row's stores**: the stores of `rowVals` at row `j` (ghost 27) leave `fwd (j + 1)`. -/
theorem row_end_buf {A : Cut2} (hc : RowCut A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {Sy : SState}
    {d : MachineData} (hm : Match (A.envAt k g st.data) Sy d) {v : Sym}
    (hst : Block.storesOk Sy.mem 0 352 (.var 27) (rowVals v) = true) {j : Nat} (hRI : RowIn J j g st.data)
    (hD : Done J j 8 g) (hCl : Cells J j 3 g) (hv : v.eval (A.envAt k g st.data) = J.gw j 8) :
    J.BufIs d (fwd J.a J.t (j + 1)) := by
  obtain ⟨⟨-, h27, hjl, -, -, hbuf, -, -⟩, h229, hprog, -, -⟩ := hRI
  have hr0 := Fragment.region0 hA hc.r0 st.data
  have hj32 : j < 32 := Nat.lt_of_lt_of_le hjl (blen_le J.a J.t)
  have e27 : (Sym.var 27).eval (A.envAt k g st.data) = BitVec.ofNat 64 j := by
    rw [eval_var_envAt, ← h27, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  intro c hc14 kk hkk u hu
  have hk32 : kk < 32 := hkk
  rw [buf_addr, show 352 + (256 * c + 8 * kk + u) = 352 + 256 * c + 8 * kk + u by omega,
    Block.store_byte hm hr0 hst (show c < (rowVals v).length from hc14) hk32 hu (by simp only [frameSize]; omega),
    fwd_succ_cell J.a J.t hc14 hk32, e27]
  by_cases hkj : kk = j
  · subst hkj
    rw [ite_eq_left rfl, ite_eq_left rfl, row_vals hprog hD hCl h229 hv c hc14]
  · have hne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 kk := fun e => hkj (by
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this.symm)
    rw [ite_eq_right hne, ite_eq_right hkj, buf_load hr0 hbuf hc14 hk32]

omit [Host] in
/-- **The running product after row `j`**, `oc`'s cell zero: unchanged. -/
theorem accW_zero {j : Nat}
    (hprog : (jctx J.a).prog.getD (J.r j).pc default = .jump (J.idx j 2) (J.idx j 3) (J.idx j 4))
    (h0 : ((jctx J.a).mem (J.cidx j 0)).limb 0 = 0) : J.accW (j + 1) = J.accW j := by
  unfold Job.accW
  rw [prefProd_succ, ite_eq_left ((cond_eq hprog).trans h0)]

/-- **The running product after row `j`**, `oc`'s cell nonzero: times the cell, as `mulR` computes it. -/
theorem accW_mul (hJ : Start J) {A : Cut2} (hc : LoopCut A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {j : Nat}
    (hRI : RowIn J j g st.data) (hCl : Cells J j 3 g) (h0 : ((jctx J.a).mem (J.cidx j 0)).limb 0 ≠ 0) :
    (mulR 9 (.var 229) (.var 228)).eval (A.envAt k g st.data) = J.accW (j + 1) := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h26 : g 26 = addrOf ".LCPI426_0" := hC.2.2 26 (by decide)
  obtain ⟨l0, l8⟩ := lut_loads hpre hJ.s8 hA hc.r0 hc.r5 hc.r9 hc.dirty h22 h26
  rw [eval_mulR _ l0 l8, eval_var_envAt, eval_var_envAt, hRI.2.1, hCl.1 (by decide), Job.accW, Job.cw,
    mul64_kWord, Job.accW, prefProd_succ, ite_eq_right (by rw [cond_eq hRI.2.2.1]; exact h0), cond_eq hRI.2.2.1]

omit [Host] in
/-- The measure from lookup 8's cut to the next row's head. -/
theorem mu_R {n : Nat} (hn : n = 48 ∨ n = 49 ∨ n = 51) {g g' : Nat → BitVec 64} {d d' : MachineData} {j : Nat}
    (h27 : (g 27).toNat = j) (h27' : (g' 27).toNat = j + 1) (hj : j + 1 ≤ J.len) : μ J 1 g' d' < μ J n g d := by
  rcases hn with rfl | rfl | rfl <;>
  · show 64 * (J.len - (g' 27).toNat) + 40 - rank 1 < 64 * (J.len - (g 27).toNat) + 40 - rank _
    rw [h27, h27', show rank 1 = 0 by decide, show rank _ = 34 by decide]
    omega

omit [Host] in
/-- The measure from lookup 8's cut to `F64::inv`'s return. -/
theorem mu_V {n : Nat} (hn : n = 48 ∨ n = 49 ∨ n = 51) {g g' : Nat → BitVec 64} {d d' : MachineData} {j : Nat}
    (h27 : (g 27).toNat = j) (hj : j < J.len) : μ J 53 g' d' < μ J n g d := by
  rcases hn with rfl | rfl | rfl <;>
  · show 40 < 64 * (J.len - (g 27).toNat) + 40 - rank _
    rw [h27, show rank _ = 34 by decide]
    omega

/-- **A row's end at the next row's head** (`cR`, row `j + 1`), from lookup 8's cut `A`, given the walk's stores of
the row's values (`v` lookup 8's), the ghosts kept and the next row and product (`x`). -/
theorem to_R (hJ : Start J) {A : Cut2} (hcA : LoopCut A) (h2 : A.rs[2]? = some (19, 24))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + cR.i)) (hok : edgeOk2 (mkσ edgeCap [] A cR S) A cR 10 S dirtyAll = true)
    (hkey : keysOk (mkσ edgeCap [] A cR S) = true) {v x : Sym}
    (hst : Block.storesOk S.mem 0 352 (.var 27) (rowVals v) = true)
    (hkp : svKeep (mkσ edgeCap [] A cR S) (17 :: keepG ++ [220, 225]) = true)
    (hsv : svIs (mkσ edgeCap [] A cR S) [(27, .bin .add .W64 (.var 27) (.lit 1)), (28, x)] = true)
    (hw : writesWithin S [(0, 8, frameSize + 8)] = true) {j : Nat} (hRI : RowIn J j g st.data)
    (hD : Done J j 8 g) (hCl : Cells J j 3 g) (hv : v.eval (A.envAt k g st.data) = J.gw j 8)
    (hx : x.eval (A.envAt k g st.data) = J.accW (j + 1)) (hlt : j + 1 < J.len) :
    At2 k J.m0 8 J.Out H0 cR (RAt J) (gOf (mkσ edgeCap [] A cR S) (A.envAt k g st.data)) st' := by
  have hbuf := row_end_buf hcA.toRowCut hA hm hst hRI hD hCl hv
  obtain ⟨⟨hC, h27, hjl, h220, h225, -, -, -⟩, -, -, -, -⟩ := hRI
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have hkp' : keepOk (mkσ edgeCap [] A cR S) = true := svKeep_sub (l := 17 :: keepG) (l' := [220, 225]) hkp
  have ek : ∀ y ∈ [220, 225], gOf (mkσ edgeCap [] A cR S) (A.envAt k g st.data) y = g y := fun y hy =>
    gOf_svKeep hkp (List.mem_cons_of_mem _ (List.mem_append_right _ hy))
  refine enter_cR hJ hA hcA.r0 h2 hcA.r5 (.inr hcA.dirty) hm hpc hok hkp' hkey
    (fun p hp => reads_same hJ hcA.toRowCut hA h22 hp) (fun p hp => rd_leaf hJ hcA.toRowCut hA hm hw h22 hp)
    (j := j + 1) (common_leaf hJ hcA.toRowCut hA hm hw hC fun y hy => gOf_keep hkp' (List.mem_cons_of_mem _ hy))
    ?_ hlt ((ek 220 (by decide)).trans h220) ((ek 225 (by decide)).trans h225) hbuf
    ((gOf_svIs hsv (List.mem_cons_of_mem _ (List.mem_cons_self ..))).trans hx)
  rw [gOf_svIs hsv (List.mem_cons_self ..)]
  exact eval_add64 (x := j) (y := 1) (by rw [eval_var_envAt, ← h27, BitVec.ofNat_toNat, BitVec.setWidth_eq]) rfl

/-- **The row's end's tests**: the block's last row, `oc`'s cell zero. -/
theorem end_tests {c : Cut2} {kk : Nat} {g : Nat → BitVec 64} {d : MachineData} {j : Nat}
    (hRI : RowIn J j g d) (hCl : Cells J j 3 g) :
    (SBool.cmp .eq .W64 (.var 225) (.bin .add .W64 (.var 27) (.lit 1))).eval (c.envAt kk g d) =
      decide (J.len = j + 1) ∧
    (SBool.cmp .eq .W64 (.bin .and .W64 (.var 228) (.var 228)) (.lit 0)).eval (c.envAt kk g d) =
      decide (((jctx J.a).mem (J.cidx j 0)).limb 0 = 0) := by
  obtain ⟨⟨-, h27, hjl, -, h225, -⟩, -⟩ := hRI
  exact ⟨eval_end h225 (by rw [eval_var_envAt, ← h27, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    (blen_le J.a J.t) hjl, eval_c0 (hCl.1 (by decide))⟩

/-- **`to_R` as a step** from lookup 8's cut `node n`: the measure falls. -/
theorem end_R {n : Nat} (hn : n = 48 ∨ n = 49 ∨ n = 51) (hJ : Start J)
    {A : Cut2} (hcA : LoopCut A) (h2 : A.rs[2]? = some (19, 24))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + cR.i)) (hok : edgeOk2 (mkσ edgeCap [] A cR S) A cR 10 S dirtyAll = true)
    (hkey : keysOk (mkσ edgeCap [] A cR S) = true) {v x : Sym}
    (hst : Block.storesOk S.mem 0 352 (.var 27) (rowVals v) = true)
    (hkp : svKeep (mkσ edgeCap [] A cR S) (17 :: keepG ++ [220, 225]) = true)
    (hsv : svIs (mkσ edgeCap [] A cR S) [(27, .bin .add .W64 (.var 27) (.lit 1)), (28, x)] = true)
    (hw : writesWithin S [(0, 8, frameSize + 8)] = true) {j : Nat} (hRI : RowIn J j g st.data)
    (hD : Done J j 8 g) (hCl : Cells J j 3 g) (hv : v.eval (A.envAt k g st.data) = J.gw j 8)
    (hx : x.eval (A.envAt k g st.data) = J.accW (j + 1))
    (hlt : J.len ≠ j + 1) :
    Eventually (step1 Host.exe) (fun st'' ↦ Q k J st'' ∨ ∃ n' g',
      At2 k J.m0 8 J.Out H0 (node n') (fact J n') g' st'' ∧ μ J n' g' st''.data < μ J n g st.data) st' := by
  have h27 := hRI.1.2.1
  have hjl := hRI.1.2.2.1
  have e27 : (gOf (mkσ edgeCap [] A cR S) (A.envAt k g st.data) 27).toNat = j + 1 := by
    rw [gOf_svIs hsv (List.mem_cons_self ..),
      eval_add64 (x := j) (y := 1) (by rw [eval_var_envAt, ← h27, BitVec.ofNat_toNat, BitVec.setWidth_eq])
        rfl, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := blen_le J.a J.t; simp only [Job.len, runRows] at hjl this; omega)
  exact .done _ (.inr ⟨1, _, to_R hJ hcA h2 hA hm hpc hok hkey hst hkp hsv hw hRI hD hCl hv hx (by omega),
    mu_R hn h27 e27 (by omega)⟩)

omit [Host] in
/-- `invTables` are among the fills' tables. -/
theorem invTables_sub : ∀ t ∈ invTables,
    t ∈ ProverAsm.Statement.Build.X64.tableFillTables ++ ProverAsm.Statement.Build.X64.unwrittenCellTables ++
      ProverAsm.Statement.Keccak.keccakFTables := fun t ht => by
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  rcases List.mem_cons.mp ht with rfl | ht
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  · exact List.mem_append_left _ (List.mem_append_right _ ht)

omit [Host] in
theorem gC_inv [Kraken.Labels] (σ : List (Nat × Sym)) (env : Env) (d : MachineData) {x : Nat} (h0 : x ≠ 100) :
    gC σ [(.rax, 100)] [] env d x = gOf σ env x := by
  simp [gC, gOf, Ne.symm h0]

/-- **A row's end at `F64::inv`'s call**, the block's last row (`j + 1 = len`), from lookup 8's cut `A`: after it,
`cV`, the block's rows in the buffer and RAX the product's inverse. Given the walk's stores of the row's values (`v`
lookup 8's), the ghosts kept, RDI the product (`x`), and `A`'s born regions off the start's stack. -/
theorem to_V {Sc : Nat} (hinv : InvTablesSpec Sc) (hSc : Sc + 8 ≤ J.S)
    (hiS : ProverX64V3Clmul.Field.Inv.invStack ≤ Sc) (hJ : Start J) {A : Cut2} (hcA : LoopCut A)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call ProverX64V3Clmul.Field.F64Inv.entryLabel cV.i))
    (hok : callOk2 (mkσ edgeCap [100] A cV S) [(.rax, 100)] [] A cV 10 S dirtyAll [] [] = true) {v x : Sym}
    (hst : Block.storesOk S.mem 0 352 (.var 27) (rowVals v) = true)
    (hkp : svKeep (mkσ edgeCap [100] A cV S) (17 :: keepG ++ [220]) = true) (hrdi : S.reg .rdi = some x)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hw : writesWithin S [(0, 0, frameSize + 8)] = true)
    (hborn : ∀ r b n, (A.envAt k g st.data).regions[r]? = some (b, n) → r ∈ A.born →
      ∀ u < n, ¬ scratch J.m0 J.S (b + BitVec.ofNat 64 u))
    {j : Nat} (hRI : RowIn J j g st.data) (hD : Done J j 8 g) (hCl : Cells J j 3 g)
    (hv : v.eval (A.envAt k g st.data) = J.gw j 8) (hx : x.eval (A.envAt k g st.data) = J.accW (j + 1))
    (hend : J.len = j + 1) :
    Eventually (step1 Host.exe) (fun st2 => At2 k J.m0 8 J.Out H0 cV (VAt J)
      (gC (mkσ edgeCap [100] A cV S) [(.rax, 100)] [] (A.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  set σ := mkσ edgeCap [100] A cV S with hσ
  set E := A.envAt k g st.data with hE
  have hbuf1 := row_end_buf hcA.toRowCut hA hm hst hRI hD hCl hv
  have hC := hRI.1.1
  have h220 := hRI.1.2.2.2.1
  have hkp' : keepOk σ = true := svKeep_sub (l := 17 :: keepG) (l' := [220]) hkp
  have ek : ∀ d, ∀ y ∈ 17 :: keepG ++ [220], gC σ [(.rax, 100)] [] E d y = g y := fun d y hy =>
    (gC_inv σ E d (by intro h; subst h; revert hy; decide)).trans (gOf_svKeep hkp hy)
  have hr0 := Fragment.region0 hA hcA.r0 st.data
  have hfnw := hJ.frame_noWrap
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have hC1 : Common J g st1.data := common_leaf_pre hpre hJ.s8 hA hcA.r0 hC hm hw fun _ _ => rfl
  have hstk := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h16 : (rspOf J.m0).toNat % 16 = 0 := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrsp1 : rspOf st1.data = Fragment.fragBase J.m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hrsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hr0]
    exact BitVec.add_zero _
  have hrd : ∀ q, FillReads .jump J.y J.a q → ¬ T56 q → st1.data.dmem.get? q = J.m0.dmem.get? q := fun q hq hT =>
    (hm.sameOutside_within hA.wf hw q fun h => not_fillJ_of_frame hpre hJ.s8
      (Fragment.inFrag_of_inLim hr0 hfnw (by decide) h) (fillJ_of_reads hq)).trans
      (reads_same_pre hpre hJ.s8 hA hcA.r0 hcA.r5 hcA.dirty h22 hq hT)
  have hiR : ∀ c ∈ invTables, ∀ i < c.2.length,
      InRegions (fillEnvRegions .jump J.y ++ fillRodata) ((Kraken.label! c.1).toBitVec + BitVec.ofNat 64 i) :=
    fun c hc i hi => ⟨_, List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨c, invTables_sub c hc, rfl⟩)), inRange_off _ hi⟩
  have hR0 : ∀ d, (cV.envAt k (gC σ [(.rax, 100)] [] E d) d).regions[0]? = E.regions[0]? := fun d => by
    show (cV.regions _)[0]? = (A.regions g)[0]?
    rw [Cut.regions_get, Cut.regions_get, show cV.rs[0]? = some (17, frameSize + 8) from rfl, hcA.r0,
      Option.map_some, Option.map_some, ek d 17 (by decide)]
  have hR5 : ∀ d, (cV.envAt k (gC σ [(.rax, 100)] [] E d) d).regions[5]? = E.regions[5]? := fun d => by
    show (cV.regions _)[5]? = (A.regions g)[5]?
    rw [Cut.regions_get, Cut.regions_get, show cV.rs[5]? = some (22, 56) from rfl, hcA.r5, Option.map_some,
      Option.map_some, ek d 22 (by decide)]
  refine invCall_step hinv hSc hiS hstk h16 hnw (tablesAt_of_pre hpre invTables_sub (by decide)) hA hcA.r0 hm hpc
    hrsp rfl hok (fun c hc i hi => hrd _ (.inl (hiR c hc i hi)) (Rd.not_t56 hJ (.inl (hiR c hc i hi)))) ?_
    (fun _ _ => fresh2_none (by decide)) (fun _ _ _ hq => (List.not_mem_nil hq).elim)
    (fun _ _ _ hq => (List.not_mem_nil hq).elim) ?_ ?_
  · intro r b n hr u hu hs
    have hs' := (scratch_below hrsp1 hSc hstk.1 hnw hs).1
    by_cases hb : r ∈ A.born
    · exact hborn r b n hr hb u hu hs'
    · exact hA.outer r b n hr hb u hu (scratch_outB hrsp1 hSc hstk.1 hnw hs)
  · intro d q h
    left
    show InLim _ dirtyAll q
    rcases h with h | h
    · rw [hcA.dirty] at h
      obtain ⟨r, hr, b, sz, hb, h1, h2⟩ := h
      have hr' : r ∈ dirtyAll := by simpa only [List.append_nil, List.mem_append, or_self] using hr
      refine ⟨r, hr', b, sz, ?_, h1, h2⟩
      simp only [dirtyAll, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · rw [hR0]; exact hb
      · rw [hR5]; exact hb
    · exact h.elim
  · intro st2 hq
    obtain ⟨hsv, hrax, hso, hdf2⟩ := hq
    have hrdi1 : reg st1.data .rdi = J.accW (j + 1) := (hm.regs .rdi x hrdi).trans hx
    refine ⟨common_call hJ hSc hrsp1 hC1 hsv.2 hso hdf2 fun y hy => ek _ y (List.mem_cons_of_mem _
      (List.mem_append_left _ hy)), by omega, ?_, ?_, ?_⟩
    · rw [ek _ 220 (by decide), h220, hend]
    · rw [hend]
      exact buf_call hJ hSc hrsp1 hso hbuf1
    · show reg st2.data .rax = _
      rw [hrax, hrdi1, Job.accW, inv64_kWord, hend]


/-- **`to_V` as a step** from lookup 8's cut `node n`: the measure falls. -/
theorem end_V {Sc : Nat} (hinv : InvTablesSpec Sc) (hSc : Sc + 8 ≤ J.S)
    (hiS : ProverX64V3Clmul.Field.Inv.invStack ≤ Sc) (hJ : Start J) {n : Nat} (hn : n = 48 ∨ n = 49 ∨ n = 51)
    {A : Cut2} (hcA : LoopCut A) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call ProverX64V3Clmul.Field.F64Inv.entryLabel cV.i))
    (hok : callOk2 (mkσ edgeCap [100] A cV S) [(.rax, 100)] [] A cV 10 S dirtyAll [] [] = true) {v x : Sym}
    (hst : Block.storesOk S.mem 0 352 (.var 27) (rowVals v) = true)
    (hkp : svKeep (mkσ edgeCap [100] A cV S) (17 :: keepG ++ [220]) = true) (hrdi : S.reg .rdi = some x)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hw : writesWithin S [(0, 0, frameSize + 8)] = true)
    (hborn : ∀ r b n, (A.envAt k g st.data).regions[r]? = some (b, n) → r ∈ A.born →
      ∀ u < n, ¬ scratch J.m0 J.S (b + BitVec.ofNat 64 u))
    {j : Nat} (hRI : RowIn J j g st.data) (hD : Done J j 8 g) (hCl : Cells J j 3 g)
    (hv : v.eval (A.envAt k g st.data) = J.gw j 8) (hx : x.eval (A.envAt k g st.data) = J.accW (j + 1))
    (hend : J.len = j + 1) :
    Eventually (step1 Host.exe) (fun st2 ↦ Q k J st2 ∨ ∃ n' g',
      At2 k J.m0 8 J.Out H0 (node n') (fact J n') g' st2 ∧ μ J n' g' st2.data < μ J n g st.data) st1 :=
  (to_V hinv hSc hiS hJ hcA hA hm hpc hok hst hkp hrdi hrsp hw hborn hRI hD hCl hv hx hend).mono fun _ h =>
    .inr ⟨53, _, h, mu_V hn hRI.1.2.1 hRI.1.2.2.1⟩

omit [Host] in
/-- No born region. -/
theorem born_nil {A : Cut2} (h : A.born = []) {E : Env} {S : Nat} :
    ∀ r b n, E.regions[r]? = some (b, n) → r ∈ A.born → ∀ u < n, ¬ scratch J.m0 S (b + BitVec.ofNat 64 u) :=
  fun _ _ _ _ hb => absurd hb (by rw [h]; exact List.not_mem_nil)

/-- **`cG8`'s step**: the row's end, to the next row's head or `F64::inv`'s call. -/
theorem step_cG8 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hinv : InvTablesSpec Sc) (hSc : Sc + 8 ≤ J.S)
    (hiS : ProverX64V3Clmul.Field.Inv.invStack ≤ Sc) : StepOk k J 48 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cG8 (LkAt J 8 .G) g st at hA
  obtain ⟨j, hRI, hD, hCl, -, hF⟩ := hA.p
  have hv : (Sym.load 13 0 8).eval (cG8.envAt k g st.data) = J.gw j 8 := load13 rfl hF.1
  obtain ⟨te, tz⟩ := end_tests (c := cG8) (kk := k) hRI hCl
  have hx0 := fun (h0 : ((jctx J.a).mem (J.cidx j 0)).limb 0 = 0) =>
    (eval_var_envAt cG8 k g st.data 229).trans (hRI.2.1.trans (accW_zero hRI.2.2.1 h0).symm)
  have hx1 := fun h0 => accW_mul hJ loop_cG8 hA hRI hCl h0
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wG8 ⟨rfl, trivial, rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hst := stores_cG8_0
    obtain ⟨hkp, hrdi, hrsp, hw⟩ := end_cG8_0
    exact end_V hinv hSc hiS hJ (.inl rfl) loop_cG8 hA hm hpc edge_cG8_cV_0 hst hkp hrdi hrsp hw (born_nil rfl)
      hRI hD hCl hv (hx0 (of_decide_eq_true (tz.symm.trans hc.2.1))) (of_decide_eq_true (te.symm.trans hc.1))
  · have hst := stores_cG8_1
    obtain ⟨hkp, hsv, hw⟩ := end_cG8_1
    exact end_R (.inl rfl) hJ loop_cG8 rfl hA hm hpc edge_cG8_cR_1 key_cG8_cR_1 hst hkp hsv hw hRI hD hCl hv
      (hx0 (of_decide_eq_true (tz.symm.trans hc.2.1))) (of_decide_eq_false (te.symm.trans hc.1))
  · have hst := stores_cG8_2
    obtain ⟨hkp, hrdi, hrsp, hw⟩ := end_cG8_2
    exact end_V hinv hSc hiS hJ (.inl rfl) loop_cG8 hA hm hpc edge_cG8_cV_2 hst hkp hrdi hrsp hw (born_nil rfl)
      hRI hD hCl hv (hx1 (of_decide_eq_false (tz.symm.trans hc.2.1))) (of_decide_eq_true (te.symm.trans hc.1))
  · have hst := stores_cG8_3
    obtain ⟨hkp, hsv, hw⟩ := end_cG8_3
    exact end_R (.inl rfl) hJ loop_cG8 rfl hA hm hpc edge_cG8_cR_3 key_cG8_cR_3 hst hkp hsv hw hRI hD hCl hv
      (hx1 (of_decide_eq_false (tz.symm.trans hc.2.1))) (of_decide_eq_false (te.symm.trans hc.1))

/-- **`cZ8`'s step**: the row's end, to the next row's head or `F64::inv`'s call. -/
theorem step_cZ8 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hinv : InvTablesSpec Sc) (hSc : Sc + 8 ≤ J.S)
    (hiS : ProverX64V3Clmul.Field.Inv.invStack ≤ Sc) : StepOk k J 49 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cZ8 (LkAt J 8 .Z) g st at hA
  obtain ⟨j, hRI, hD, hCl, -, hF⟩ := hA.p
  have hv : (Sym.load 13 0 8).eval (cZ8.envAt k g st.data) = J.gw j 8 := load13 rfl hF.1
  have hb13 : ∀ r b n, (cZ8.envAt k g st.data).regions[r]? = some (b, n) → r ∈ cZ8.born →
      ∀ u < n, ¬ scratch J.m0 J.S (b + BitVec.ofNat 64 u) := fun r b n hr hb u hu => by
    obtain rfl : r = 13 := List.mem_singleton.mp hb
    rw [show (cZ8.envAt k g st.data).regions[13]? = some (g 35, 8) from rfl, Option.some.injEq,
      Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact hF.2.2 u hu
  obtain ⟨te, tz⟩ := end_tests (c := cZ8) (kk := k) hRI hCl
  have hx0 := fun (h0 : ((jctx J.a).mem (J.cidx j 0)).limb 0 = 0) =>
    (eval_var_envAt cZ8 k g st.data 229).trans (hRI.2.1.trans (accW_zero hRI.2.2.1 h0).symm)
  have hx1 := fun h0 => accW_mul hJ loop_cZ8 hA hRI hCl h0
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wZ8 ⟨rfl, trivial, rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hst := stores_cZ8_0
    obtain ⟨hkp, hrdi, hrsp, hw⟩ := end_cZ8_0
    exact end_V hinv hSc hiS hJ (.inr (.inl rfl)) loop_cZ8 hA hm hpc edge_cZ8_cV_0 hst hkp hrdi hrsp hw hb13
      hRI hD hCl hv (hx0 (of_decide_eq_true (tz.symm.trans hc.2.1))) (of_decide_eq_true (te.symm.trans hc.1))
  · have hst := stores_cZ8_1
    obtain ⟨hkp, hsv, hw⟩ := end_cZ8_1
    exact end_R (.inr (.inl rfl)) hJ loop_cZ8 rfl hA hm hpc edge_cZ8_cR_1 key_cZ8_cR_1 hst hkp hsv hw hRI hD hCl hv
      (hx0 (of_decide_eq_true (tz.symm.trans hc.2.1))) (of_decide_eq_false (te.symm.trans hc.1))
  · have hst := stores_cZ8_2
    obtain ⟨hkp, hrdi, hrsp, hw⟩ := end_cZ8_2
    exact end_V hinv hSc hiS hJ (.inr (.inl rfl)) loop_cZ8 hA hm hpc edge_cZ8_cV_2 hst hkp hrdi hrsp hw hb13
      hRI hD hCl hv (hx1 (of_decide_eq_false (tz.symm.trans hc.2.1))) (of_decide_eq_true (te.symm.trans hc.1))
  · have hst := stores_cZ8_3
    obtain ⟨hkp, hsv, hw⟩ := end_cZ8_3
    exact end_R (.inr (.inl rfl)) hJ loop_cZ8 rfl hA hm hpc edge_cZ8_cR_3 key_cZ8_cR_3 hst hkp hsv hw hRI hD hCl hv
      (hx1 (of_decide_eq_false (tz.symm.trans hc.2.1))) (of_decide_eq_false (te.symm.trans hc.1))

/-- **`cM8`'s step**: the row's end, to the next row's head or `F64::inv`'s call. -/
theorem step_cM8 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hinv : InvTablesSpec Sc) (hSc : Sc + 8 ≤ J.S)
    (hiS : ProverX64V3Clmul.Field.Inv.invStack ≤ Sc) : StepOk k J 51 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cM8 (LkAt J 8 .M) g st at hA
  obtain ⟨j, hRI, hD, hCl, -, hF⟩ := hA.p
  have hv : (redS (.var 100) (.var 102)).eval (cM8.envAt k g st.data) = J.gw j 8 := redS_word hF
  obtain ⟨te, tz⟩ := end_tests (c := cM8) (kk := k) hRI hCl
  have hx0 := fun (h0 : ((jctx J.a).mem (J.cidx j 0)).limb 0 = 0) =>
    (eval_var_envAt cM8 k g st.data 229).trans (hRI.2.1.trans (accW_zero hRI.2.2.1 h0).symm)
  have hx1 := fun h0 => accW_mul hJ loop_cM8 hA hRI hCl h0
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wM8 ⟨rfl, trivial, rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_,
      fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hst := stores_cM8_0
    obtain ⟨hkp, hrdi, hrsp, hw⟩ := end_cM8_0
    exact end_V hinv hSc hiS hJ (.inr (.inr rfl)) loop_cM8 hA hm hpc edge_cM8_cV_0 hst hkp hrdi hrsp hw (born_nil rfl)
      hRI hD hCl hv (hx0 (of_decide_eq_true (tz.symm.trans hc.2.1))) (of_decide_eq_true (te.symm.trans hc.1))
  · have hst := stores_cM8_1
    obtain ⟨hkp, hsv, hw⟩ := end_cM8_1
    exact end_R (.inr (.inr rfl)) hJ loop_cM8 rfl hA hm hpc edge_cM8_cR_1 key_cM8_cR_1 hst hkp hsv hw hRI hD hCl hv
      (hx0 (of_decide_eq_true (tz.symm.trans hc.2.1))) (of_decide_eq_false (te.symm.trans hc.1))
  · have hst := stores_cM8_2
    obtain ⟨hkp, hrdi, hrsp, hw⟩ := end_cM8_2
    exact end_V hinv hSc hiS hJ (.inr (.inr rfl)) loop_cM8 hA hm hpc edge_cM8_cV_2 hst hkp hrdi hrsp hw (born_nil rfl)
      hRI hD hCl hv (hx1 (of_decide_eq_false (tz.symm.trans hc.2.1))) (of_decide_eq_true (te.symm.trans hc.1))
  · have hst := stores_cM8_3
    obtain ⟨hkp, hsv, hw⟩ := end_cM8_3
    exact end_R (.inr (.inr rfl)) hJ loop_cM8 rfl hA hm hpc edge_cM8_cR_3 key_cM8_cR_3 hst hkp hsv hw hRI hD hCl hv
      (hx1 (of_decide_eq_false (tz.symm.trans hc.2.1))) (of_decide_eq_false (te.symm.trans hc.1))

end

end

end ProverAsm.Layout.FillJob.Jump
