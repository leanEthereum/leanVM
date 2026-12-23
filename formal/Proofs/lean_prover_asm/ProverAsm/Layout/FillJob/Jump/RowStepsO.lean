module

public import ProverAsm.Layout.FillJob.Jump.RowStepsL
public import ProverAsm.Layout.FillJob.Jump.RowStepsR

/-!
# `JUMP`'s row loop: the `Op`'s load and the cells' loads

At the `Op`'s load (`cO`, `node 56`) the walk tests the `Op`'s variant byte (else `panic_fmt`, `stop897`): the row's
`Op` is a `Jump` (`op_jump`), which gives `RowIn`. Then `Memory::cell` of `fp + oc`: past the pages' count the cell is
`Cell::UNWRITTEN`, the zero cell (`Memory.cell_of_le`, its 32 zero bytes `zero_at`), and the walk goes on to the
cell's load (`cC1`); else to the page's load (`cC0`), the page's address the pages' buffer's word (`pages_loads`).
`od`'s cell's load (`cC3`) does the same for `of`'s cell (to `cC5` or `cC4`). The loads of `oc`'s and `of`'s cells
(`cC1`, `cC5`) go on to lookups 0 and 5 as the lookups' steps do (`to_G`, `to_Z`, `to_T`, `to_I`).
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel unwrittenCellLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables (Op addU32)
open ProverAsm.Contract.Layout.FillJobJump (code frameSize bufOff FrameAt)
open ProverAsm.Contract.Layout.GPowInit (GPowInitSpec)

@[expose] public section

theorem loop_cC1 : LoopCut cC1 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cC5 : LoopCut cC5 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem al_cO : cO.S.aliases.lookup (.var 106) = some (11, 0) := by decide
theorem al_cO100 : cO.S.aliases.lookup (.var 100) = some (12, 0) := by decide
theorem al_cC3 : cC3.S.aliases.lookup (.var 200) = some (11, 0) := by decide

/-! ## The walks' indices -/

section
variable [Kraken.Labels] {env : Env}

theorem eval_trunc32 {ix : Sym} {n : Nat} (hx : ix.eval env = BitVec.ofNat 64 n) :
    (Sym.un .trunc .W32 ix).eval env = BitVec.ofNat 64 (n % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, hx, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd n (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.mod_eq_of_lt (a := n % 2 ^ 32) (by omega)]

/-- `i / 2^16` of `i`'s `u32` truncation. -/
theorem eval_hi16_mod {ix : Sym} {n : Nat} (hx : ix.eval env = BitVec.ofNat 64 n) :
    (hi16 ix).eval env = BitVec.ofNat 64 (n % 2 ^ 32 / 2 ^ 16) := by
  have h := eval_hi16 (env := env) (ix := .lit (n % 2 ^ 32)) rfl (Nat.mod_lt _ (by decide))
  have e1 := eval_trunc32 (env := env) hx
  have e2 := eval_trunc32 (env := env) (ix := .lit (n % 2 ^ 32)) rfl
  rw [Nat.mod_mod] at e2
  rw [← h]
  simp only [hi16, Sym.eval] at e1 e2 ⊢
  rw [e1, e2]

theorem eval_add64 {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x) (hb : b.eval env = BitVec.ofNat 64 y) :
    (Sym.bin .add .W64 a b).eval env = BitVec.ofNat 64 (x + y) := by
  simp only [Sym.eval, ha, hb, BinOp.apply, ext_W64, low_W64, BitVec.ofNat_add]

/-- **`fp + of` as a `u32`** (`ofS`), from `of`'s word and `fp`, both `u32`s. -/
theorem eval_ofS {x y : Nat} (h201 : env.vars 201 = BitVec.ofNat 64 x) (h115 : env.vars 115 = BitVec.ofNat 64 y)
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : ofS.eval env = BitVec.ofNat 64 (addU32 y x) := by
  have hx64 : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))
  have hy64 : y % 2 ^ 64 = y := Nat.mod_eq_of_lt (Nat.lt_trans hy (by decide))
  have hx32 : x % 2 ^ 32 = x := Nat.mod_eq_of_lt hx
  have hy32 : y % 2 ^ 32 = y := Nat.mod_eq_of_lt hy
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, h201, h115, BinOp.apply, UnOp.apply, Sym.bytesOf, ext, low, Width.bits,
    BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, addU32, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    Nat.reduceMul, hx64, hy64, hx32, hy32, Nat.add_comm x y]

/-- **The test `i < n`** (`cmp`, `jb`) of two values below `2^64`, negated. -/
theorem notUlt_eval {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x)
    (hb : b.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (SBool.not (.cmp .ult .W64 a b)).eval env = decide (y ≤ x) := by
  simp only [SBool.eval, ha, hb, ProverAsm.Bus.X64.Coarsen.ult64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]
  by_cases h : x < y
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_lt h]

end

/-! ## The `Op` -/

/-- A `Jump` in memory restricted to `R`: in memory. -/
theorem OpAt.jump_of_restrictTo {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {oc od of : Nat}
    (h : OpAt (restrictTo d R) a (.jump oc od of)) : OpAt d a (.jump oc od of) := by
  obtain ⟨hm, hnw, hb, h4, h8, h12⟩ := h
  exact ⟨fun i hi => by rw [← restrictTo_get? (mem_of_restrictTo (hm i hi))]; exact hm i hi,
    hnw, (BytesAt.of_restrictTo hb).1, (WordAt.of_restrictTo h4).1, (WordAt.of_restrictTo h8).1,
    (WordAt.of_restrictTo h12).1⟩

section
variable [Host] {k : Nat} {J : Job}

/-- **The row's `Op` whose variant byte is `4`** (`cmpb $4`) is a `Jump`, at `opAddr` in memory: in an environment
whose bytes the claims read are the start's, region 12 at `opAddr`. -/
theorem op_jump (hJ : Start J) {j : Nat} (hlt : (J.r j).pc < J.a.prog.size) {env : Env}
    (hmem : ∀ p, Rd J p → env.mem0.get? p = J.m0.dmem.get? p) (hb : env.base 12 = J.opAddr j)
    (ht : CmpOp.apply .eq .W8 (env.load 12 0 1) (BitVec.ofNat 64 4) = true) :
    (jctx J.a).prog.getD (J.r j).pc default = .jump (J.idx j 2) (J.idx j 3) (J.idx j 4) ∧
      OpAt J.m0.dmem (J.opAddr j) ((jctx J.a).prog.getD (J.r j).pc default) := by
  obtain ⟨pb, hpb, -, -, -, hops⟩ := prog_at hJ
  have hO := hops _ hlt
  have ha : off pb (48 * (J.r j).pc) = J.opAddr j := by rw [Job.opAddr, hpb]
  rw [ha] at hO
  have hg : (jctx J.a).prog.getD (J.r j).pc default = J.a.prog[(J.r j).pc] := by
    show Array.getD J.a.prog (J.r j).pc default = _
    unfold Array.getD
    exact dite_eq_left_of_eq_true (eq_true hlt)
  rw [hg]
  generalize hop : J.a.prog[(J.r j).pc] = op at hO
  -- the variant byte, at `env` and in the restricted memory
  have h0 : J.a.reads (J.opAddr j + BitVec.ofNat 64 0) := mem_of_restrictTo (hO.1 0 (by decide))
  have hw := ProverAsm.Commit.X64.LeafHash.load_toNat_wordOf env 12 0 (n := 1) (by decide)
  rw [hb, show J.opAddr j + BitVec.ofNat 64 0 = J.opAddr j from BitVec.add_zero _,
    wordOf_congr (d := env.mem0) (d' := restrictTo J.m0.dmem J.a.reads) fun i hi => by
      obtain rfl : i = 0 := by omega
      rw [hmem _ (.inr h0), restrictTo_get? h0], OpAt.tag hO] at hw
  have h4 := eq8_toNat (by rw [hw]; cases op <;> simp [opTag]) (by decide) ht
  rw [hw] at h4
  cases op with
  | jump oc od of =>
    have hJ' := OpAt.jump_of_restrictTo hO
    refine ⟨?_, hJ'⟩
    have he : (jctx J.a).prog.getD (J.r j).pc default = .jump oc od of := hg.trans hop
    simp only [Job.idx, Job.ops, he]
  | _ => simp [opTag] at h4

/-! ## The pages and the zero cell -/

/-- **The pages' `Vec`** at a row-loop cut (region 6 the `Memory`): its buffer and length as the cut loads them, the
buffer not wrapping, page `p`'s address its word `p`, bytes the claims read. -/
theorem pages_loads (hJ : Start J) {c : Cut2} (hc : RowCut c) (h6 : c.rs[6]? = some (23, 24))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 c P g st) (hC : Common J g st.data) :
    ∃ pb : BitVec 64, (c.envAt k g st.data).load 6 8 8 = pb ∧
      (c.envAt k g st.data).load 6 16 8 = BitVec.ofNat 64 J.a.mem.pages.size ∧ J.a.mem.pages.size < 2 ^ 64 ∧
      NoWrap pb (8 * J.a.mem.pages.size) ∧ ∀ p < J.a.mem.pages.size,
        (∀ u < 8, Rd J (pb + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 u)) ∧
        ∀ u < 8, J.m0.dmem.get? (pb + BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 u) =
          some (Sym.byteOf (J.a.pages p) u) := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  obtain ⟨ma, hma, -, -, hcells⟩ := mem_reads hpre.2.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h23 : g 23 = ma := by
    rw [hC.2.2 23 (by decide)]
    show BitVec.ofNat 64 (wordOf J.m0.dmem J.y.ms 8) = ma
    rw [hma, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨-, -, ⟨cap, -, hp, hl, -⟩, hnw, hpg⟩ := hcells
  obtain ⟨hp, hpR⟩ := UsizeAt.of_restrictTo hp
  obtain ⟨hl, hlR⟩ := UsizeAt.of_restrictTo hl
  have hb6 : (c.envAt k g st.data).base 6 = ma := by rw [base_envAt h6, h23]
  have hld : ∀ o, ∀ {n}, UsizeAt J.m0.dmem (off ma o) n → (∀ i < 8, J.a.reads (off ma o + BitVec.ofNat 64 i)) →
      (c.envAt k g st.data).load 6 o 8 = BitVec.ofNat 64 n := fun o n hu hR =>
    load8_of_usizeAt (by
      rw [hb6]
      exact usizeAt_agree hu fun i hi => reads_same hJ hc hA h22 (.inr (hR i hi)))
  refine ⟨J.a.pagesBuf, by rw [hld 8 hp hpR, BitVec.ofNat_toNat, BitVec.setWidth_eq], hld 16 hl hlR, hl.1, hnw,
    fun p hp => ?_⟩
  obtain ⟨-, hu, -⟩ := hpg p hp
  obtain ⟨hu, huR⟩ := UsizeAt.of_restrictTo hu
  refine ⟨fun u hu' => .inr (huR u hu'), fun u hu' => ?_⟩
  rw [show J.a.pagesBuf + BitVec.ofNat 64 (8 * p) = off J.a.pagesBuf (8 * p) from rfl,
    ProverAsm.Bus.X64.bytes_of_usizeAt hu u hu', BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The zero cell** (`Cell::UNWRITTEN`, a label of the read-only data): 32 zero bytes the claims read, not
wrapping. -/
theorem zero_at (hJ : Start J) :
    NoWrap (addrOf unwrittenCellLabel) 32 ∧ ∀ u < 32, Rd J (addrOf unwrittenCellLabel + BitVec.ofNat 64 u) ∧
      J.m0.dmem.get? (addrOf unwrittenCellLabel + BitVec.ofNat 64 u) = some 0 := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hinv := hpre.2.1
  have mt : (unwrittenCellLabel, List.replicate 32 (0 : UInt8)) ∈
      ProverAsm.Statement.Build.X64.tableFillTables ++ ProverAsm.Statement.Build.X64.unwrittenCellTables ++
        ProverAsm.Statement.Keccak.keccakFTables :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have mz : (addrOf unwrittenCellLabel, 32) ∈ fillEnvRegions .jump J.y ++ fillRodata :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, mt, rfl⟩))
  have hby : BytesAt J.m0.dmem (addrOf unwrittenCellLabel) (List.replicate 32 0) := (hinv.2.2.2.2.2.1 _ mt).1
  refine ⟨hinv.2.2.2.2.2.2.2.2.2.1 _ mz, fun u hu => ⟨.inl ⟨_, mz, inRange_off _ hu⟩, ?_⟩⟩
  rw [hby u (by simpa using hu), List.getElem_replicate]

omit [Host] in
/-- **A cell past the pages' count** is the zero cell: its low limb's word `0`. -/
theorem cw_zero {j kk : Nat} (h : J.a.mem.pages.size ≤ J.cidx j kk / 2 ^ 16) : J.cw j kk = 0 := by
  show kWord ((J.a.mem.cell (J.cidx j kk)).word.limb 0) = 0
  rw [ProverAsm.Contract.Layout.Memory.cell_of_le h]
  rfl

/-- **The zero cell's 8 bytes after a leaf** at ghost `x`: the low limb's word of a cell past the pages' count. -/
theorem zero_leaf (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 8, frameSize + 8)] = true)
    (h22 : g 22 = addrOf gPowTablesLabel) {g' : Nat → BitVec 64} {x j kk : Nat}
    (hx : g' x = addrOf unwrittenCellLabel) (h : J.a.mem.pages.size ≤ J.cidx j kk / 2 ^ 16) :
    NoWrap (g' x) 8 ∧ (∀ i < 8, Rd J (g' x + BitVec.ofNat 64 i)) ∧ Ld x (J.cw j kk) g' st'.data := by
  obtain ⟨hnw, hz⟩ := zero_at hJ
  refine ⟨by rw [hx]; unfold NoWrap at hnw ⊢; omega, fun i hi => by rw [hx]; exact (hz i (by omega)).1,
    ld_leaf hJ hc hA hm hw h22 hx (fun i hi => (hz i (by omega)).1) fun u hu => ?_⟩
  rw [(hz u (by omega)).2, cw_zero h]
  revert u
  decide

/-- **The row loop's bounds at a cut** given the row below `32`, the frame's and the spill table's bases. -/
theorem bounds_new (hJ : Start J) {B : Cut2} (hb : B.bounds = rowBounds) (h0 : B.rs[0]? = some (17, frameSize + 8))
    (h9 : B.rs[9]? = some (26, 16)) {g' : Nat → BitVec 64} {d : MachineData} (h17 : g' 17 = Fragment.fragBase J.m0)
    (h26 : g' 26 = addrOf ".LCPI426_0") (h27 : (g' 27).toNat < 32) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 := by
  obtain ⟨Fresh, d0, hpre⟩ := hJ.pre
  have hb0 : (B.envAt k g' d).base 0 = g' 17 := base_envAt h0 k g' d
  have hb9 : (B.envAt k g' d).base 9 = g' 26 := base_envAt h9 k g' d
  have hstk := hpre.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h16 : (rspOf J.m0).toNat % 16 = 0 := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hal : (addrOf ".LCPI426_0").toNat % 16 = 0 := by
    have := (hpre.2.1.2.2.2.2.2.1 _ (List.mem_append_left _ (List.mem_append_left _ lut_mem))).2
    rwa [show ProverAsm.Statement.tableAlign ".LCPI426_0" = 16 by decide] at this
  have hand : ∀ x : BitVec 64, (BinOp.apply .and .W64 x (BitVec.ofNat 64 15)).toNat = x.toNat % 16 := fun x => by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  intro q hq
  rw [hb] at hq
  simp only [rowBounds, alignFactAt, alignFact, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact h27
  · show (BinOp.apply .and .W64 ((B.envAt k g' d).base 0 + BitVec.ofInt 64 248) (BitVec.ofNat 64 (16 - 1))).toNat < 1
    rw [hand, hb0, h17, show BitVec.ofInt 64 248 = BitVec.ofNat 64 248 from rfl]
    have hS0 := hstk.1
    have := hJ.s8
    have hfb := Fragment.fragBase_toNat (m := J.m0) (by omega)
    unfold NoWrap at hnw
    rw [BitVec.toNat_add, hfb, BitVec.toNat_ofNat]
    simp only [frameSize] at hnw
    rw [Nat.mod_eq_of_lt (a := 248) (by decide),
      Nat.mod_eq_of_lt (a := (rspOf J.m0).toNat - 8 + 248) (b := 2 ^ 64) (by omega)]
    omega
  · show (BinOp.apply .and .W64 ((B.envAt k g' d).base 9 + BitVec.ofInt 64 0) (BitVec.ofNat 64 (16 - 1))).toNat < 1
    rw [hand, hb9, h26, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hal]
    decide

/-! ## The `Op`'s load's step -/

/-- **`cO`'s step**: the `Op` a `Jump` (else `panic_fmt`), to the load of `oc`'s cell (`cC1`, the zero cell past the
pages' count) or of its page (`cC0`). -/
theorem step_cO (hp : Placed code k) (hJ : Start J) : StepOk k J 56 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cO (OAt J) g st at hA
  obtain ⟨j, hB, h28, hlt, h34, h113⟩ := hA.p
  have hC := hB.1
  have hkg := hC.2.2
  have h22 : g 22 = addrOf gPowTablesLabel := hkg 22 (by decide)
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have h26 : g 26 = addrOf ".LCPI426_0" := hkg 26 (by decide)
  have hrow := hB.2.2.2.2.2.2.1
  have hrr := hB.2.2.2.2.2.2.2
  have hmem : ∀ p, Rd J p → (cO.envAt k g st.data).mem0.get? p = J.m0.dmem.get? p := fun p h =>
    reads_same hJ rowCut_cO hA h22 h
  have hb12 : (cO.envAt k g st.data).base 12 = J.opAddr j := by
    rw [base_envAt (show cO.rs[12]? = some (34, 48) from rfl), h34]
  have h27 : (g 27).toNat < 32 := hA.m.bounds (.var 27) 32 (List.mem_singleton_self _)
  -- the row's `fp` and the `Op`'s `oc`
  have hfp : (Sym.load 11 4 4).eval (cO.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 1) :=
    row_load rowCut_cO hJ rfl hA h22 hrr (by decide) hrow.2.1
  have hfp32 : J.idx j 1 < 2 ^ 32 := u32_lt hrow.2.1
  obtain ⟨pb, hpb, hsz, hsz64, hpnw, hpg⟩ := pages_loads hJ rowCut_cO rfl hA hC
  have hsz' : (Sym.load 6 16 8).eval (cO.envAt k g st.data) = BitVec.ofNat 64 J.a.mem.pages.size := hsz
  have hc64 : J.cidx j 0 / 2 ^ 16 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  have hidx : ∀ {oc : Nat}, (Sym.load 12 4 4).eval (cO.envAt k g st.data) = BitVec.ofNat 64 oc →
      (hi16 ocS).eval (cO.envAt k g st.data) = BitVec.ofNat 64 (addU32 (J.idx j 1) oc / 2 ^ 16) := fun h =>
    eval_hi16_mod (eval_add64 hfp h)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wO ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => (stop897 hp hA hm hpc).mono fun _ h => .inl (.inr h), fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- past the pages' count: the zero cell
    obtain ⟨hprog, hOp⟩ := op_jump hJ hlt hmem hb12 (by simpa [SBool.eval, Sym.eval] using hc.2.1)
    have hO := hOp
    rw [hprog] at hO
    obtain ⟨hmap, -, -, hoc, hod, hof⟩ := hO
    rw [← h34] at hmap hoc hod hof
    have hoc' := op4 rowCut_cO rfl (by decide) hA hmap (o := 4) (by decide) hoc
    have hge : J.a.mem.pages.size ≤ J.cidx j 0 / 2 ^ 16 :=
      of_decide_eq_true ((notUlt_eval (hidx hoc') hsz' hc64 hsz64).symm.trans hc.1)
    have h := o_cC1
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hsv, hkp0⟩, hwb⟩ := h
    have hkp : keepOk (mkσ edgeCap [] cO cC1 wO.S1) = true := keepOk_of hkp0 (by decide)
    have ek := fun x (hx : x ∈ [27, 33, 34, 113, 220, 225] ++ 17 :: keepG) =>
      gOf_svKeep hkp0 hx (c := cO) (kk := k) (g := g) (d := st.data)
    have hwf := writesWithin_widen hwb le_rfl (show bufOff + 8 ≤ frameSize + 8 by decide)
    have hk' : Kept J.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e35 : gOf (mkσ edgeCap [] cO cC1 wO.S1) (cO.envAt k g st.data) 35 = addrOf unwrittenCellLabel :=
      gOf_svIs hsv (x := 35) (e := .label unwrittenCellLabel) (by decide)
    obtain ⟨hznw, hzrd, hzld⟩ := zero_leaf hJ rowCut_cO hA hm hwf h22 e35 hge
    refine .done _ (.inr ⟨3, _, ?_, mu_lt_row (by decide) (.inr rfl) (by decide) (.inl (by decide))
      (ek 27 (by decide)) (by decide) (by decide)⟩)
    refine row_next rowCut_cO rowCut_cC1 hA hm hpc edge_cO_cC1_1 hkp
      (fresh13 hJ rowCut_cC1 fr_cC1 rfl rfl (by decide) (by decide) hk' ((ek 17 (by decide)).trans h17)
        ((ek 22 (by decide)).trans h22) hznw hzrd) ?_
      (bounds_new hJ rfl rfl rfl ((ek 17 (by decide)).trans h17) ((ek 26 (by decide)).trans h26)
        (by rw [ek 27 (by decide)]; exact h27)) ?_
    · intro q hq
      simp only [show cC1.aliases = [(.var 200, 11, 0), (.var 101, 13, 0)] from rfl, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [eval_var_envAt, gOf_svIs hsv (x := 200) (e := .var 106) (by decide), hA.m.aliases _ _ _ al_cO,
          base_envAt (show cO.rs[11]? = some (33, 24) from rfl),
          base_envAt (show cC1.rs[11]? = some (33, 24) from rfl), ek 33 (by decide)]
      · exact alias_new (c := cC1) (r := 13) rfl (by
          rw [eval_var_envAt, gOf_svIs hsv (x := 101) (e := .label unwrittenCellLabel) (by decide), e35]; rfl)
    refine ⟨j, ⟨rowBase_leaf hJ rowCut_cO hA hm hwb hkp (svKeep_of hkp0 (by decide)) hB,
        (gOf_svIs hsv (x := 229) (e := .var 28) (by decide)).trans h28, hprog, (ek 34 (by decide)).trans h34,
        by rw [ek 34 (by decide), h34]; exact hOp⟩,
      fun i hi => absurd hi (by simp), ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩, ?_, fun h => absurd h (by decide), fun _ => hzld,
      fun h => absurd h (by decide)⟩
    intro q hq
    simp only [cPend, pend5, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact (ek 113 (by decide)).trans h113
    · exact (gOf_svIs hsv (x := 115) (e := .load 11 4 4) (by decide)).trans hfp
    · exact (gOf_svIs hsv (x := 114) (e := .load 12 4 4) (by decide)).trans hoc'
    · exact (gOf_svIs hsv (x := 112) (e := .load 12 8 4) (by decide)).trans
        (op4 rowCut_cO rfl (by decide) hA hmap (o := 8) (by decide) hod)
    · exact (gOf_svIs hsv (x := 201) (e := .load 12 12 4) (by decide)).trans
        (op4 rowCut_cO rfl (by decide) hA hmap (o := 12) (by decide) hof)
  · -- a page: its load
    obtain ⟨hprog, hOp⟩ := op_jump hJ hlt hmem hb12 (by simpa [SBool.eval, Sym.eval] using hc.2.1)
    have hO := hOp
    rw [hprog] at hO
    obtain ⟨hmap, -, -, hoc, -, -⟩ := hO
    rw [← h34] at hmap hoc
    have hoc' := op4 rowCut_cO rfl (by decide) hA hmap (o := 4) (by decide) hoc
    have hlt' : J.cidx j 0 / 2 ^ 16 < J.a.mem.pages.size :=
      Nat.lt_of_not_le (of_decide_eq_false ((notUlt_eval (hidx hoc') hsz' hc64 hsz64).symm.trans hc.1))
    obtain ⟨hprd, hpby⟩ := hpg _ hlt'
    have h := o_cC0
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hsv, hkp0⟩, hwb⟩ := h
    have hkp : keepOk (mkσ edgeCap [] cO cC0 wO.S2) = true := keepOk_of hkp0 (by decide)
    have ek := fun x (hx : x ∈ [27, 33, 34, 100, 113, 220, 225] ++ 17 :: keepG) =>
      gOf_svKeep hkp0 hx (c := cO) (kk := k) (g := g) (d := st.data)
    have hwf := writesWithin_widen hwb le_rfl (show bufOff + 8 ≤ frameSize + 8 by decide)
    have hk' : Kept J.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e35 : gOf (mkσ edgeCap [] cO cC0 wO.S2) (cO.envAt k g st.data) 35 =
        pb + BitVec.ofNat 64 (8 * (J.cidx j 0 / 2 ^ 16)) :=
      (gOf_svIs hsv (x := 35) (e := .bin .add .W64 (.load 6 8 8) (.bin .mul .W64 (hi16 ocS) (.lit 8)))
        (by decide)).trans (eval_key hpb (hidx hoc'))
    refine .done _ (.inr ⟨2, _, ?_, mu_lt_row (by decide) (.inr rfl) (by decide) (.inl (by decide))
      (ek 27 (by decide)) (by decide) (by decide)⟩)
    refine row_next rowCut_cO rowCut_cC0 hA hm hpc edge_cO_cC0_2 hkp
      (fresh13 hJ rowCut_cC0 (by decide) rfl rfl (by decide) (by decide) hk' ((ek 17 (by decide)).trans h17)
        ((ek 22 (by decide)).trans h22) (by rw [e35]; exact sub_noWrap hpnw (by decide) (by omega))
        (by rw [e35]; exact hprd)) ?_
      (bounds_new hJ rfl rfl rfl ((ek 17 (by decide)).trans h17) ((ek 26 (by decide)).trans h26)
        (by rw [ek 27 (by decide)]; exact h27)) ?_
    · intro q hq
      simp only [show cC0.aliases = [(.var 100, 12, 0), (.var 200, 11, 0),
        (mkAdd64 (.var 102) (mkBin .mul .W64 (.var 106) (.lit 8)), 13, 0)] from rfl, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact alias_keep hA (e := .var 100) al_cO100 rfl rfl (ek 34 (by decide))
          (by rw [eval_var_envAt, eval_var_envAt, ek 100 (by decide)])
      · rw [eval_var_envAt, gOf_svIs hsv (x := 200) (e := .var 106) (by decide), hA.m.aliases _ _ _ al_cO,
          base_envAt (show cO.rs[11]? = some (33, 24) from rfl),
          base_envAt (show cC0.rs[11]? = some (33, 24) from rfl), ek 33 (by decide)]
      · refine alias_new (c := cC0) (r := 13) rfl ?_
        rw [eval_mkAdd64, eval_mkBin, eval_var_envAt, eval_var_envAt,
          gOf_svIs hsv (x := 102) (e := .load 6 8 8) (by decide), gOf_svIs hsv (x := 106) (e := hi16 ocS) (by decide),
          gOf_svIs hsv (x := 35) (e := .bin .add .W64 (.load 6 8 8) (.bin .mul .W64 (hi16 ocS) (.lit 8))) (by decide)]
        simp only [Sym.eval, BinOp.apply, ext_W64, low_W64]
    refine ⟨j, ⟨rowBase_leaf hJ rowCut_cO hA hm hwb hkp (svKeep_of hkp0 (by decide)) hB,
        (gOf_svIs hsv (x := 229) (e := .var 28) (by decide)).trans h28, hprog, (ek 34 (by decide)).trans h34,
        by rw [ek 34 (by decide), h34]; exact hOp⟩,
      fun i hi => absurd hi (by simp), ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun h => absurd h (by decide)⟩, ?_,
      fun _ => ⟨0, .inl ⟨rfl, (gOf_svIs hsv (x := 101) (e := .un .trunc .W32 ocS) (by decide)).trans
        (eval_trunc32 (eval_add64 hfp hoc'))⟩, rfl, hlt', ld_leaf hJ rowCut_cO hA hm hwf h22 e35 hprd hpby⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    intro q hq
    simp only [cPend, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (ek 113 (by decide)).trans h113
    · exact (gOf_svIs hsv (x := 115) (e := .load 11 4 4) (by decide)).trans hfp
    · exact (gOf_svIs hsv (x := 114) (e := .load 12 4 4) (by decide)).trans hoc'


/-! ## The cells' loads' steps -/

/-- **`cC3`'s step**: `od`'s cell loaded, to the load of `of`'s cell (`cC5`, the zero cell past the pages' count)
or of its page (`cC4`). -/
theorem step_cC3 (hp : Placed code k) (hJ : Start J) : StepOk k J 5 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cC3 (CAt J 3) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, -, hLd, h101⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have hv : (Sym.load 13 0 8).eval (cC3.envAt k g st.data) = J.cw j 1 := load13 rfl (hLd rfl)
  have hof : ofS.eval (cC3.envAt k g st.data) = BitVec.ofNat 64 (J.cidx j 2) :=
    eval_ofS (hPd (201, 4) (by decide)) (hPd (115, 1) (by decide)) (idx_lt hRI 4) (idx_lt hRI 1)
  have hhi : (hi16L ofS).eval (cC3.envAt k g st.data) = BitVec.ofNat 64 (J.cidx j 2 / 2 ^ 16) :=
    eval_hi16L hof (Nat.mod_lt _ (by decide))
  have hn : (Sym.var 101).eval (cC3.envAt k g st.data) = BitVec.ofNat 64 J.a.mem.pages.size := h101 rfl
  obtain ⟨pb, hpb, -, hsz64, hpnw, hpg⟩ := pages_loads hJ rowCut_cC3 rfl hA hC
  have hc32 : J.cidx j 2 / 2 ^ 16 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  have hdone : ∀ {g' : Nat → BitVec 64}, (∀ x ∈ [205, 206, 207, 208, 209], g' x = g x) → Done J j 5 g' :=
    fun e i hi => by
      have hi5 : i < 5 := hi
      rw [e (slotG i) (by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide)]
      exact hD i hi
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wC3 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- past the pages' count: the zero cell
    have hge : J.a.mem.pages.size ≤ J.cidx j 2 / 2 ^ 16 :=
      of_decide_eq_true ((notUlt_eval hhi hn hc32 hsz64).symm.trans hc.1)
    have h := c3_cC5
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hsv, hkp0⟩, hwb⟩ := h
    have hkp : keepOk (mkσ edgeCap [] cC3 cC5 wC3.S0) = true := keepOk_of hkp0 (by decide)
    have ek := fun x (hx : x ∈ rowG ++ [200, 205, 206, 207, 208, 209, 228] ++ 17 :: keepG) =>
      gOf_svKeep hkp0 hx (c := cC3) (kk := k) (g := g) (d := st.data)
    have hwf := writesWithin_widen hwb le_rfl (show bufOff + 8 ≤ frameSize + 8 by decide)
    have hk' : Kept J.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e35 : gOf (mkσ edgeCap [] cC3 cC5 wC3.S0) (cC3.envAt k g st.data) 35 = addrOf unwrittenCellLabel :=
      gOf_svIs hsv (x := 35) (e := .label unwrittenCellLabel) (by decide)
    obtain ⟨hznw, hzrd, hzld⟩ := zero_leaf hJ rowCut_cC3 hA hm hwf h22 e35 hge
    refine .done _ (.inr ⟨7, _, ?_, mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide))
      (ek 27 (by decide)) (by decide) (by decide)⟩)
    refine row_next rowCut_cC3 rowCut_cC5 hA hm hpc edge_cC3_cC5_0 hkp
      (fresh13 hJ rowCut_cC5 fr_cC5 rfl rfl (by decide) (by decide) hk' ((ek 17 (by decide)).trans h17)
        ((ek 22 (by decide)).trans h22) hznw hzrd) ?_
      (bounds_row hA rfl rfl rfl rfl rfl rfl (ek 27 (by decide)) (ek 17 (by decide)) (ek 26 (by decide))) ?_
    · intro q hq
      simp only [show cC5.aliases = [(.var 200, 11, 0), (.var 101, 13, 0)] from rfl, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact alias_keep hA (e := .var 200) al_cC3 rfl rfl (ek 33 (by decide))
          (by rw [eval_var_envAt, eval_var_envAt, ek 200 (by decide)])
      · exact alias_new (c := cC5) (r := 13) rfl (by
          rw [eval_var_envAt, gOf_svIs hsv (x := 101) (e := .label unwrittenCellLabel) (by decide), e35]; rfl)
    exact ⟨j, rowIn_leaf hJ rowCut_cC3 hA hm hwb hkp (svKeep_of hkp0 (by decide)) hRI,
      hdone fun x hx => ek x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with
        rfl | rfl | rfl | rfl | rfl <;> decide),
      ⟨fun _ => (ek 228 (by decide)).trans (hCl.1 (by decide)),
        fun _ => (gOf_svIs hsv (x := 227) (e := .load 13 0 8) (by decide)).trans hv, fun h => absurd h (by decide)⟩,
      fun q hq => absurd hq (by simp [cPend]), fun h => absurd h (by decide), fun _ => hzld,
      fun h => absurd h (by decide)⟩
  · -- a page: its load
    have hlt : J.cidx j 2 / 2 ^ 16 < J.a.mem.pages.size :=
      Nat.lt_of_not_le (of_decide_eq_false ((notUlt_eval hhi hn hc32 hsz64).symm.trans hc.1))
    obtain ⟨hprd, hpby⟩ := hpg _ hlt
    have h := c3_cC4
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hsv, hkp0⟩, hwb⟩ := h
    have hkp : keepOk (mkσ edgeCap [] cC3 cC4 wC3.S1) = true := keepOk_of hkp0 (by decide)
    have ek := fun x (hx : x ∈ rowG ++ [200, 205, 206, 207, 208, 209, 228] ++ 17 :: keepG) =>
      gOf_svKeep hkp0 hx (c := cC3) (kk := k) (g := g) (d := st.data)
    have hwf := writesWithin_widen hwb le_rfl (show bufOff + 8 ≤ frameSize + 8 by decide)
    have hk' : Kept J.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have e35 : gOf (mkσ edgeCap [] cC3 cC4 wC3.S1) (cC3.envAt k g st.data) 35 =
        pb + BitVec.ofNat 64 (8 * (J.cidx j 2 / 2 ^ 16)) :=
      (gOf_svIs hsv (x := 35) (e := .bin .add .W64 (.load 6 8 8) (.bin .mul .W64 (hi16L ofS) (.lit 8)))
        (by decide)).trans (eval_key hpb hhi)
    refine .done _ (.inr ⟨6, _, ?_, mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide))
      (ek 27 (by decide)) (by decide) (by decide)⟩)
    refine row_next rowCut_cC3 rowCut_cC4 hA hm hpc edge_cC3_cC4_1 hkp
      (fresh13 hJ rowCut_cC4 (by decide) rfl rfl (by decide) (by decide) hk' ((ek 17 (by decide)).trans h17)
        ((ek 22 (by decide)).trans h22) (by rw [e35]; exact sub_noWrap hpnw (by decide) (by omega))
        (by rw [e35]; exact hprd)) ?_
      (bounds_row hA rfl rfl rfl rfl rfl rfl (ek 27 (by decide)) (ek 17 (by decide)) (ek 26 (by decide))) ?_
    · intro q hq
      simp only [show cC4.aliases = [(.var 200, 11, 0),
        (mkAdd64 (.var 100) (mkBin .mul .W64 (.var 102) (.lit 8)), 13, 0)] from rfl, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact alias_keep hA (e := .var 200) al_cC3 rfl rfl (ek 33 (by decide))
          (by rw [eval_var_envAt, eval_var_envAt, ek 200 (by decide)])
      · refine alias_new (c := cC4) (r := 13) rfl ?_
        rw [eval_mkAdd64, eval_mkBin, eval_var_envAt, eval_var_envAt,
          gOf_svIs hsv (x := 100) (e := .load 6 8 8) (by decide), gOf_svIs hsv (x := 102) (e := hi16L ofS) (by decide),
          gOf_svIs hsv (x := 35) (e := .bin .add .W64 (.load 6 8 8) (.bin .mul .W64 (hi16L ofS) (.lit 8))) (by decide)]
        simp only [Sym.eval, BinOp.apply, ext_W64, low_W64]
    exact ⟨j, rowIn_leaf hJ rowCut_cC3 hA hm hwb hkp (svKeep_of hkp0 (by decide)) hRI,
      hdone fun x hx => ek x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with
        rfl | rfl | rfl | rfl | rfl <;> decide),
      ⟨fun _ => (ek 228 (by decide)).trans (hCl.1 (by decide)),
        fun _ => (gOf_svIs hsv (x := 227) (e := .load 13 0 8) (by decide)).trans hv, fun h => absurd h (by decide)⟩,
      fun q hq => absurd hq (by simp [cPend]),
      fun _ => ⟨2, .inr (.inr ⟨rfl, (gOf_svIs hsv (x := 115) (e := ofS) (by decide)).trans hof⟩), rfl, hlt,
        ld_leaf hJ rowCut_cC3 hA hm hwf h22 e35 hprd hpby⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

/-- **`cC1`'s step**: `oc`'s cell loaded into `224(%rsp)`, to lookup 0 (`pc`'s): past `OnceLock::initialize`,
`TABLES.0`'s load, both tables' loads, `gpow`'s load, or a panic. -/
theorem step_cC1 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hgi : GPowInitSpec J.rt Sc)
    (hSc : Sc + 8 ≤ J.S) : StepOk k J 3 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cC1 (CAt J 1) g st at hA
  obtain ⟨j, hRI, -, -, hPd, -, hLd, -⟩ := hA.p
  have hC := hRI.1.1
  have h32 := idx_lt hRI 0
  have h32' : J.idx j 0 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cC1.toRowCut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cC1.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.var 113).eval (cC1.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 0) := hPd (113, 0) (by decide)
  have hv : (Sym.load 13 0 8).eval (cC1.envAt k g st.data) = J.cw j 0 := load13 rfl (hLd rfl)
  have hcl : ∀ {g' : Nat → BitVec 64}, g' 228 = J.cw j 0 → Cells J j 1 g' := fun h =>
    ⟨fun _ => h, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  obtain ⟨s1, s3, s4⟩ := st_cC1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wC1
    ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s1 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s3 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      ?_, trivial⟩
  · intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, rs, w⟩ := lk_cC1_0
    have hle : J.a.gpow.size ≤ J.idx j 0 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.1)
    have hun := unbuilt_leaf hJ loop_cC1.toRowCut hA hm (writesWithin_widen w le_rfl (by decide))
      ((once_cond hJ loop_cC1.toRowCut hC hc.1).2 rfl)
    exact (to_I (i := 0) hgi hSc hJ loop_cC1 rfl loop_cI0 rfl rfl hA hm hpc edge_cC1_cI0_0 r0 rs w
      (by decide) hRI hun hle (fun i hi => absurd hi (Nat.not_lt_zero _))
        (hcl ((gOf_svIs x0 (by decide)).trans hv))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))).mono fun _ h => h.elim (fun h => .inr ⟨12, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩) fun h => .inl (.inr h)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r2, x2, a, w⟩ := lk_cC1_2
    have hle : J.a.gpow.size ≤ J.idx j 0 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1)
    have hb := (once_cond hJ loop_cC1.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 0 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨9, _, to_Z (i := 0) hJ loop_cC1 zc_cZ0 hA hm hpc edge_cC1_cZ0_2
      r2 x2 (by decide) a w (by decide) hRI hb hix hle h16 (fun i hi => absurd hi (Nat.not_lt_zero _))
        (hcl ((gOf_svIs x2 (by decide)).trans hv))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r2 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r2 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r5, x5, a, w⟩ := lk_cC1_5
    have hle : J.a.gpow.size ≤ J.idx j 0 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1)
    have hb := (once_cond hJ loop_cC1.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨10, _, to_T (i := 0) hJ loop_cC1 tc_cT0 hA hm hpc edge_cC1_cT0_5
      r5 x5 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16 hix h32) hle
        (fun i hi => absurd hi (Nat.not_lt_zero _)) (hcl ((gOf_svIs x5 (by decide)).trans hv))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r5 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r5 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cC1_6
    have hlt : J.idx j 0 < J.a.gpow.size :=
      Nat.lt_of_not_le (of_decide_eq_false ((leCond_eval hsz' hix hsz h32').symm.trans hc.1))
    refine .done _ (.inr ⟨8, _, to_G (i := 0) hJ loop_cC1 gc_cG0 hA hm hpc edge_cC1_cG0_6
      r6 x6 (by decide) a w (by decide) hRI hix hlt hgb hks hksR (fun i hi => absurd hi (Nat.not_lt_zero _))
        (hcl ((gOf_svIs x6 (by decide)).trans hv))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (fun _ => (gOf_svIs x6 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cC5`'s step**: `of`'s cell loaded into `8(%rsp)`, to lookup 5 (`rc`'s): past `OnceLock::initialize`,
`TABLES.0`'s load, both tables' loads, `gpow`'s load, or a panic. -/
theorem step_cC5 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hgi : GPowInitSpec J.rt Sc)
    (hSc : Sc + 8 ≤ J.S) : StepOk k J 7 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cC5 (CAt J 5) g st at hA
  obtain ⟨j, hRI, hD, hCl, -, -, hLd, -⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 5
  have h32' : J.idx j 5 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cC5.toRowCut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cC5.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.load 11 8 4).eval (cC5.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 5) :=
    row_load loop_cC5.toRowCut hJ rfl hA h22 hRI.1.2.2.2.2.2.2.2 (by decide) hRI.1.2.2.2.2.2.2.1.2.2.1
  have hv : (Sym.load 13 0 8).eval (cC5.envAt k g st.data) = J.cw j 2 := load13 rfl (hLd rfl)
  have hcl : ∀ {g' : Nat → BitVec 64}, g' 228 = g 228 → g' 227 = g 227 → g' 201 = J.cw j 2 → Cells J j 3 g' :=
    fun h8 h7 h1 => ⟨fun _ => h8.trans (hCl.1 (by decide)), fun _ => h7.trans (hCl.2.1 (by decide)), fun _ => h1⟩
  obtain ⟨s1, s3, s4⟩ := st_cC5
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wC5
    ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s1 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s3 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      ?_, trivial⟩
  · intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, rs, w⟩ := lk_cC5_0
    have hle : J.a.gpow.size ≤ J.idx j 5 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.1)
    have hun := unbuilt_leaf hJ loop_cC5.toRowCut hA hm (writesWithin_widen w le_rfl (by decide))
      ((once_cond hJ loop_cC5.toRowCut hC hc.1).2 rfl)
    exact (to_I (i := 5) hgi hSc hJ loop_cC5 rfl loop_cI5 rfl rfl hA hm hpc edge_cC5_cI5_0 r0 rs w
      (by decide) hRI hun hle (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (hcl (gOf_ren_at r0 (by decide)) (gOf_ren_at r0 (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (pend_one ((gOf_svIs x0 (by decide)).trans hix))).mono fun _ h => h.elim (fun h => .inr ⟨37, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩) fun h => .inl (.inr h)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r2, x2, a, w⟩ := lk_cC5_2
    have hle : J.a.gpow.size ≤ J.idx j 5 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1)
    have hb := (once_cond hJ loop_cC5.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 5 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16L hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨34, _, to_Z (i := 5) hJ loop_cC5 zc_cZ5 hA hm hpc edge_cC5_cZ5_2
      r2 x2 (by decide) a w (by decide) hRI hb hix hle h16 (done_ren hD (fun _ _ h => gOf_ren_at r2 h) (by decide))
        (hcl (gOf_ren_at r2 (by decide)) (gOf_ren_at r2 (by decide)) ((gOf_svIs x2 (by decide)).trans hv))
        (pend_one ((gOf_svIs x2 (by decide)).trans hix)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r2 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r5, x5, a, w⟩ := lk_cC5_5
    have hle : J.a.gpow.size ≤ J.idx j 5 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1)
    have hb := (once_cond hJ loop_cC5.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨35, _, to_T (i := 5) hJ loop_cC5 tc_cT5 hA hm hpc edge_cC5_cT5_5
      r5 x5 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16L hix h32) hle
        (done_ren hD (fun _ _ h => gOf_ren_at r5 h) (by decide))
        (hcl (gOf_ren_at r5 (by decide)) (gOf_ren_at r5 (by decide)) ((gOf_svIs x5 (by decide)).trans hv))
        pend_nil,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r5 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cC5_6
    have hlt : J.idx j 5 < J.a.gpow.size :=
      Nat.lt_of_not_le (of_decide_eq_false ((leCond_eval hsz' hix hsz h32').symm.trans hc.1))
    refine .done _ (.inr ⟨33, _, to_G (i := 5) hJ loop_cC5 gc_cG5 hA hm hpc edge_cC5_cG5_6
      r6 x6 (by decide) a w (by decide) hRI hix hlt hgb hks hksR (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (hcl (gOf_ren_at r6 (by decide)) (gOf_ren_at r6 (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (pend_one ((gOf_svIs x6 (by decide)).trans hix))
        (fun _ => (gOf_svIs x6 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

end

end

end ProverAsm.Layout.FillJob.Jump
