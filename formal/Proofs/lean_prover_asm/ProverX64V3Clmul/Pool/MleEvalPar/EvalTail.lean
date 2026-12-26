module

public import ProverX64V3Clmul.Pool.MleEvalPar.EvalLoop
public import ProverX64V3Clmul.Pool.MleEvalPar.Tail
public import ProverX64V3Clmul.Pool.MleEvalPar.TailAcc
public meta import ProverX64V3Clmul.Pool.MleEvalPar.Tail
public import ProverAsm.FieldLanes64.Sites.E_313946
public meta import ProverAsm.FieldLanes64.Sites.E_313946
public import ProverX64V3Clmul.Block
public import ProverX64V3Clmul.Mle.EqEval.Facts
public import ProverX64V3Clmul.Calib.Run

/-!
# The row evaluation from `L8` to its return (x86-64)

From `L8` with the sums `acc` (`AtL8`), `b9`:

- `l8_run`: its first ten instructions (`d9a`): the coefficients of `accUnreduced acc` (`uOf`) in
  XMM5 (low words), XMM2 (high words), XMM3 (their top nibbles), XMM4 (`y^2`), the constant
  `G_SPILL_256` in XMM1 (`AtMid`);
- `mid_run`: the next 64 on Kraken's semantics (`eventually_of_directives`): the reductions
  (`tail_spec`), `uOf acc`'s `reduce` `b`, then `high[i] · b` (`e313946_spec`) in XMM2's two lanes
  and RSI (`AtStore`);
- `store_run`: the stores and the return (`d9c`): the contract's postcondition, the value
  `mleEv` (`ofE_toE`).
-/

namespace ProverX64V3Clmul.Pool.MleEvalPar.Eval

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Field.MleEvalParClosure0
open ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Mle.EqEval (get_xmm regs_get_low lane_get_xmm)
open ProverX64V3Clmul.Calib (frameEnv frame_noWrap frame_rsp load_ret)

@[expose] public section

/-- The unreduced sum after every chunk. -/
def uOf (y : MleLayout) (d : DataMem) (i : Nat) : F192Unreduced :=
  accUnreduced (accN (wsOf y d) (ksOf y d i) y.W8)

/-- After `b9`'s first ten instructions: the coefficients' words, the constant. -/
structure AtMid [Host] (k S : Nat) (y : MleLayout) (i : Nat) (m : MachineData)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b9Offset + 11)
  regs : RegsAt y i m st.data
  x1 : st.data.zmms.get (AvxReg.xmm .mm1) = ProverAsm.FieldE.gSpill
  x2 : st.data.zmms.get (AvxReg.xmm .mm2) =
    pair ((uOf y m.dmem i).d0.lane 64 1) ((uOf y m.dmem i).d1.lane 64 1)
  x3 : st.data.zmms.get (AvxReg.xmm .mm3) =
    pair ((uOf y m.dmem i).d0.lane 64 1 >>> 60) ((uOf y m.dmem i).d1.lane 64 1 >>> 60)
  x4 : st.data.zmms.get (AvxReg.xmm .mm4) =
    pair ((uOf y m.dmem i).d2.lane 64 0) ((uOf y m.dmem i).d2.lane 64 1)
  x5 : st.data.zmms.get (AvxReg.xmm .mm5) =
    pair ((uOf y m.dmem i).d0.lane 64 0) ((uOf y m.dmem i).d1.lane 64 0)
  mem : MemAt S m st.data.dmem
  df : st.data.df = false

/-- Before the stores: the product in XMM2's two lanes and RSI. -/
structure AtStore [Host] (k S : Nat) (y : MleLayout) (i : Nat) (m : MachineData)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b9Offset + 75)
  kept : ∀ r ∈ keptRegs, reg st.data r = reg m r
  sp : rspOf st.data = rspOf m - 24#64
  val : F192.mk (lane64 (st.data.zmms.get512 .mm2) 0) (lane64 (st.data.zmms.get512 .mm2) 1)
    (reg st.data .rsi) = mul (highF y m.dmem i) (uOf y m.dmem i).reduce
  mem : MemAt S m st.data.dmem
  df : st.data.df = false

end

public section

/-- Qword `a` of a 256-bit sum's two blocks added. -/
theorem lane_fold (x : BitVec 256) {a : Nat} (ha : a < 2) :
    (x.lane 128 0 ^^^ x.lane 128 1).lane 64 a = lane64 x a ^^^ lane64 x (2 + a) := by
  have e0 := lane_lane_128 x 0 a ha
  have e1 := lane_lane_128 x 1 a ha
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] at e0 e1
  rw [lane64_eq_lane, lane64_eq_lane, ← e0, ← e1]
  simp only [BitVec.lane, BitVec.extractLsb'_xor]

/-- An XMM register whose two lanes the executor knows. -/
theorem get_xmm_of_vreg [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} {X : RegMm}
    {s0 s1 : Sym} (hm : Match env S d) (hv : S.vreg X = some [s0, s1]) :
    d.zmms.get (AvxReg.xmm X) = pair (s0.eval env) (s1.eval env) := by
  rw [get_xmm, hm.vregs X _ hv 0 (by decide), hm.vregs X _ hv 1 (by decide)]
  rfl

theorem tail_eq : slice b9 11 18 = tailProg := by decide +kernel

theorem e313946_eq : slice b9 29 46 = ProverAsm.FieldLanes64.Sites.E_313946.e313946Prog := by
  decide +kernel

/-- The constant's two words are `G_SPILL_256`'s. -/
theorem pair_constWord :
    pair (BitVec.ofNat 64 (mleConstWord % 2 ^ 64)) (BitVec.ofNat 64 (mleConstWord / 2 ^ 64)) =
      ProverAsm.FieldE.gSpill := by
  decide

end

public section

theorem toNat_toBV (r : F192) :
    (F192.toBV r).toNat = r.c0.toNat + 2 ^ 64 * r.c1.toNat + 2 ^ 128 * r.c2.toNat := by
  have h0 := r.c0.isLt
  have h1 := r.c1.isLt
  simp only [F192.toBV, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt h0, ← Nat.shiftLeft_add_eq_or_of_lt h1, Nat.shiftLeft_eq,
    Nat.shiftLeft_eq]
  ring

/-- **An element's three words** are its 192-bit word. -/
theorem wordAt_toBV {d : DataMem} {a : BitVec 64} (r : F192) (h0 : WordAt d a 8 r.c0.toNat)
    (h1 : WordAt d (a + 8#64) 8 r.c1.toNat) (h2 : WordAt d (a + 16#64) 8 r.c2.toNat) :
    WordAt d a 24 (F192.toBV r).toNat := by
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rcases (by omega : t < 8 ∨ (8 ≤ t ∧ t < 16) ∨ 16 ≤ t) with h | h | h
    · exact h0.1 t h
    · have := h1.1 (t - 8) (by omega)
      rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add,
        show 8 + (t - 8) = t by omega] at this
    · have := h2.1 (t - 16) (by omega)
      rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add,
        show 16 + (t - 16) = t by omega] at this
  · rw [wordOf24, h0.2, h1.2, h2.2, toNat_toBV]

/-- `dot_base` is the loop's sums after every chunk. -/
theorem dotBase_eq (y : MleLayout) (d : DataMem) (i : Nat) :
    dotBaseYmm (wsOf y d) (ksOf y d i) = uOf y d i := by
  rw [uOf, accN, List.take_of_length_le (by simp [length_wsOf, length_ksOf])]
  rfl

theorem uOf_d0 (y : MleLayout) (d : DataMem) (i : Nat) {a : Nat} (ha : a < 2) :
    (uOf y d i).d0.lane 64 a = lane64 (accN (wsOf y d) (ksOf y d i) y.W8 0) a ^^^
      lane64 (accN (wsOf y d) (ksOf y d i) y.W8 0) (2 + a) := lane_fold _ ha

theorem uOf_d1 (y : MleLayout) (d : DataMem) (i : Nat) {a : Nat} (ha : a < 2) :
    (uOf y d i).d1.lane 64 a = lane64 (accN (wsOf y d) (ksOf y d i) y.W8 1) a ^^^
      lane64 (accN (wsOf y d) (ksOf y d i) y.W8 1) (2 + a) := lane_fold _ ha

theorem uOf_d2 (y : MleLayout) (d : DataMem) (i : Nat) {a : Nat} (ha : a < 2) :
    (uOf y d i).d2.lane 64 a = lane64 (accN (wsOf y d) (ksOf y d i) y.W8 2) a ^^^
      lane64 (accN (wsOf y d) (ksOf y d i) y.W8 2) (2 + a) := lane_fold _ ha

/-- A pair of xored lanes of the sums. -/
theorem xl_eval [Kraken.Labels] {env : Env} {X : RegMm} {x : BitVec 256}
    (hx : ∀ j < 4, lane64 (env.zmms X) j = lane64 x j) {a b : Nat} (ha : a < 4) (hb : b < 4) :
    (xl X a b).eval env = lane64 x a ^^^ lane64 x b := by
  simp only [xl, xr, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [hx a ha, hx b hb]

theorem shr60_eval [Kraken.Labels] {env : Env} (s : Sym) :
    (Sym.bin .shr .W64 s (.lit 60)).eval env = s.eval env >>> 60 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rfl

end

public section
variable [Host] {k : Nat} {y : MleLayout} {S i : Nat} {m : MachineData} {Rd Wr : BitVec 64 → Prop}

/-- **`b9`'s first ten instructions**: the coefficients' words, the constant. -/
theorem l8_run (hp : Placed code k) (hpre : EvalPre y S i m) (ha : EvalIn y S m Rd Wr) {st : MachineState}
    (h : AtL8 k S y i m st) : Eventually (step1Acc Rd Wr Host.exe) (AtMid k S y i m) st := by
  have hinv := hpre.2.2.2.2.1
  have hal := hinv.const_aligned
  have hnw : (addrOf mleConst).toNat + 16 ≤ 2 ^ 64 := by have := (addrOf mleConst).isLt; omega
  have hcJ : ∀ t < 16, EvalJ y (addrOf mleConst + BitVec.ofNat 64 t) := fun t ht ↦
    .inr (.inr (.inr (inRange_self_add ht (by decide))))
  let env : Env :=
    { Env.ofMachine st.data [(addrOf mleConst, 16)] (fun _ ↦ 0) 0 with roRegions := [0] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun t ht ↦ ?_, hnw⟩, trivial⟩ ?_
    · show (st.data.dmem.get? (addrOf mleConst + BitVec.ofNat 64 t)).isSome
      rw [h.mem.evalJ hpre (hcJ t ht)]
      exact hinv.const_mapped t ht
    · intro r r' _ _ _ _ hro _ h1 _
      have : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
      exact absurd (show r ∈ [0] by simp; omega) hro
  have hin : EnvIn Rd Wr env := EnvIn.of ⟨roIn (ro := [0]) (by decide) fun t ht ↦ ha.rd _ (hcJ t ht), trivial⟩
  have hm : Match env l8S st.data := by
    have h0 := match_ofMachine_ro (m := st.data) (regions := [(addrOf mleConst, 16)])
      (vars := fun _ ↦ 0) (ret := 0) (ro := [0]) (sregions := [16]) (known := [])
      (labels := [(mleConst, 0)]) (bounds := [alignFact 0 16]) (aliases := []) ⟨rfl, trivial⟩
      trivial ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial
    · unfold l8S accS
      exact (((h0.withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)).withVReg .mm2
        (vecOk_vreg .mm2)).withVReg .mm3 (vecOk_vreg .mm3)
    · simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show ((addrOf mleConst + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 15).toNat < 1
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
        show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
  have hk9 : b9.IsInfixAt Host.prog (k + b9Offset) := b9_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨hx, hkeep, hmem, hv0, hv1, hv2, hv3, hv4, hv5⟩ := d9a_out
  refine exec_atIn (hk9.slice' 0 11 (by rw [b9_len]; decide)) d9a.run hwf hin
    (fun _ hc ↦ by rw [hx] at hc; cases hc) h.pc hm fun st1 hm1 hpc1 ↦ ?_
  rw [hx] at hpc1
  simp only [PcOk] at hpc1
  have hreg : ∀ r v, d9a.out.reg r = some v → reg st1.data r = v.eval env :=
    fun r v hv ↦ hm1.regs r v hv
  have kreg : ∀ r ∈ (.rsp :: .rcx :: keptRegs), reg st1.data r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll hreg hkeep hr
  have hA : ∀ j < 4, lane64 (env.zmms .mm3) j = lane64 (accN (wsOf y m.dmem) (ksOf y m.dmem i) y.W8 0) j ∧
      lane64 (env.zmms .mm2) j = lane64 (accN (wsOf y m.dmem) (ksOf y m.dmem i) y.W8 1) j ∧
      lane64 (env.zmms .mm1) j = lane64 (accN (wsOf y m.dmem) (ksOf y m.dmem i) y.W8 2) j :=
    h.acc
  have hc : ∀ o, o + 8 ≤ 16 → env.load 0 o 8 =
      BitVec.ofNat 64 (wordOf m.dmem (addrOf mleConst + BitVec.ofNat 64 o) 8) := fun o ho ↦ by
    rw [load_eq_wordOf]
    congr 1
    exact wordOf_congr fun t ht ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h.mem.evalJ hpre (hcJ _ (by omega))
  have hw := ProverX64V3Clmul.Pool.GPowers.wordAt16 hinv.const_val
  refine .done _ ⟨?_, ⟨fun r hr ↦ ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc1, show (slice b9 0 11).length = 11 by simp [slice, b9_len]]
  · exact (kreg r (by simp [hr])).trans (h.regs.kept r hr)
  · show reg st1.data .rsp = _
    rw [kreg .rsp (by simp)]
    exact h.regs.sp
  · rw [kreg .rcx (by simp)]
    exact h.regs.rcx
  · rw [hm1.vregs .mm0 _ hv0 0 (by decide)]
    exact h.regs.x0
  · rw [hm1.vregs .mm0 _ hv0 1 (by decide)]
    exact h.regs.x1
  · rw [get_xmm_of_vreg hm1 hv1]
    simp only [Sym.eval]
    rw [hc 0 (by omega), hc 8 (by omega), BitVec.add_zero, hw.1]
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl, hw.2, pair_constWord]
  · rw [get_xmm_of_vreg hm1 hv2, xl_eval (fun j hj ↦ (hA j hj).1) (by decide) (by decide),
      xl_eval (fun j hj ↦ (hA j hj).2.1) (by decide) (by decide), uOf_d0 _ _ _ (by decide),
      uOf_d1 _ _ _ (by decide)]
    congr 1 <;> exact BitVec.xor_comm _ _
  · rw [get_xmm_of_vreg hm1 hv3, shr60_eval, shr60_eval,
      xl_eval (fun j hj ↦ (hA j hj).1) (by decide) (by decide),
      xl_eval (fun j hj ↦ (hA j hj).2.1) (by decide) (by decide), uOf_d0 _ _ _ (by decide),
      uOf_d1 _ _ _ (by decide)]
    congr 1 <;> congr 1 <;> exact BitVec.xor_comm _ _
  · rw [get_xmm_of_vreg hm1 hv4, xl_eval (fun j hj ↦ (hA j hj).2.2) (by decide) (by decide),
      xl_eval (fun j hj ↦ (hA j hj).2.2) (by decide) (by decide), uOf_d2 _ _ _ (by decide),
      uOf_d2 _ _ _ (by decide)]
    congr 1 <;> exact BitVec.xor_comm _ _
  · rw [get_xmm_of_vreg hm1 hv5, xl_eval (fun j hj ↦ (hA j hj).1) (by decide) (by decide),
      xl_eval (fun j hj ↦ (hA j hj).2.1) (by decide) (by decide), uOf_d0 _ _ _ (by decide),
      uOf_d1 _ _ _ (by decide)]
    congr 1 <;> exact BitVec.xor_comm _ _
  · rw [hm1.dmem_eq_ro hwf hmem]
    exact h.mem
  · rw [hm1.df]
    exact h.df

/-- **The reductions and the product**, on Kraken's semantics: `high[i]` times `reduce` of the
sums. -/
theorem mid_run (hp : Placed code k) {st : MachineState} (h : AtMid k S y i m st) :
    Eventually (step1Acc Rd Wr Host.exe) (AtStore k S y i m) st := by
  have hk9 : b9.IsInfixAt Host.prog (k + b9Offset) := b9_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hkT : tailProg.IsInfixAt Host.prog (k + b9Offset + 11) :=
    tail_eq ▸ hk9.slice' 11 18 (by rw [b9_len]; decide)
  have hkE : ProverAsm.FieldLanes64.Sites.E_313946.e313946Prog.IsInfixAt Host.prog
      (k + b9Offset + 11 + 18) :=
    e313946_eq ▸ hk9.slice' 29 46 (by rw [b9_len]; decide)
  have hlT : tailProg.length = 18 := by decide
  have hlE : ProverAsm.FieldLanes64.Sites.E_313946.e313946Prog.length = 46 := by decide
  obtain ⟨d1, pc1⟩ := st
  obtain ⟨hpc, hregs, hx1, hx2, hx3, hx4, hx5, hmem, hdf⟩ := h
  simp only at hpc hregs hx1 hx2 hx3 hx4 hx5 hmem hdf
  subst hpc
  let u := uOf y m.dmem i
  let a := highF y m.dmem i
  let b : F192 := ⟨ProverAsm.Field.reduceHalves (u.d0.lane 64 0) (u.d0.lane 64 1),
    ProverAsm.Field.reduceHalves (u.d1.lane 64 0) (u.d1.lane 64 1),
    ProverAsm.Field.reduceHalves (u.d2.lane 64 0) (u.d2.lane 64 1)⟩
  have hb : b = u.reduce := by
    rw [F192Unreduced.reduce_eq]
    simp only [reduce_eq_lanes, b]
  refine eventually_trans _ _ _ _ (eventuallyAcc_of_directives hkT tail_noMem
    (Q := Eventually (step1Acc Rd Wr Host.exe) (AtStore k S y i m)) ?_) fun _ h ↦ h
  rw [hlT, sizesFrom_eq_ofFn]
  refine tail_spec _ d1 _ _ _ (u.d0.lane 64 0) (u.d1.lane 64 0) (u.d0.lane 64 1) (u.d1.lane 64 1)
    (u.d2.lane 64 0) (u.d2.lane 64 1) hx1 hx2 hx3 hx4 hx5 fun regs z sf hregs1 hz1 hxx hrsi ↦ ?_
  have hfold := foldl_sizesFrom hkT
  rw [hlT, sizesFrom_eq_ofFn] at hfold
  simp only [Kraken.Effects.All]
  rw [hfold]
  refine eventually_trans _ _ _ _ (eventuallyAcc_of_directives hkE e313946_noMem
    (Q := Eventually (step1Acc Rd Wr Host.exe) (AtStore k S y i m)) ?_) fun _ h ↦ h
  rw [hlE, sizesFrom_eq_ofFn]
  have hz0 : z.get512 .mm0 = d1.zmms.get512 .mm0 := hz1 .mm0 nofun nofun nofun nofun
  have hzg : z.get512 .mm1 = d1.zmms.get512 .mm1 := hz1 .mm1 nofun nofun nofun nofun
  refine ProverAsm.FieldLanes64.Sites.E_313946.e313946_spec _ _ _ _ _ a b ?_ ?_ hxx hrsi ?_
    fun regs2 z2 sf2 hregs2 hz2 hval ↦ ?_
  · show z.get (AvxReg.xmm .mm0) = _
    rw [get_xmm, hz0, hregs.x0, hregs.x1]
  · show regs.get (Reg.low .rcx .W64) = _
    rw [regs_get_low, hregs1 .rcx nofun nofun nofun]
    exact hregs.rcx
  · show z.get (AvxReg.xmm .mm1) = _
    rw [get_xmm, hzg, ← get_xmm]
    exact hx1
  have hfold2 := foldl_sizesFrom hkE
  rw [hlE, sizesFrom_eq_ofFn] at hfold2
  simp only [Kraken.Effects.All]
  rw [hfold2]
  have hkr : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → regs2.get64 r = d1.regs.get64 r :=
    fun r h1 h2 h3 h4 ↦ (hregs2 r h1 h2 h3 h4).trans (hregs1 r h1 h3 h4)
  refine .done _ ⟨by simp only [Nat.add_assoc], fun r hr ↦ ?_, ?_, ?_, hmem, hdf⟩
  · have hne : r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .rdx ∧ r ≠ .rsi := by
      simp only [keptRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hkr r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2).trans (hregs.kept r hr)
  · exact (hkr .rsp nofun nofun nofun nofun).trans hregs.sp
  · rw [← hb]
    show F192.mk (lane64 (z2.get512 .mm2) 0) (lane64 (z2.get512 .mm2) 1) (regs2.get64 .rsi) = _
    rw [← lane_get_xmm _ _ 0 (by decide), ← lane_get_xmm _ _ 1 (by decide), ← regs_get_low]
    calc _ = ProverAsm.Mle.F192.ofE (F192.toE ⟨(z2.get (AvxReg.xmm .mm2)).lane 64 0,
          (z2.get (AvxReg.xmm .mm2)).lane 64 1, regs2.get (Reg.low .rsi .W64)⟩) := rfl
      _ = ProverAsm.Mle.F192.ofE (mul a b).toE := by rw [hval, toE_mul]
      _ = mul a b := rfl

omit [Host] in
theorem symByteOf_eq (x : BitVec 64) (t : Nat) : Sym.byteOf x t = ProverAsm.Runtime.byteOf x t := by
  rw [Sym.byteOf, ProverAsm.Runtime.byteOf, Nat.pow_mul]

omit [Host] in
/-- The result's three stores, byte by byte. -/
theorem memByte_store [Kraken.Labels] (env : Env) (b : BitVec 64) {j t : Nat} (hj : j < 3)
    (ht : t < 8) :
    memByte env d9c.out.mem 1 b (8 * j + t) = some (Sym.byteOf ((if j = 0 then Sym.vreg .mm2 0
      else if j = 1 then Sym.vreg .mm2 1 else Sym.reg .rsi).eval env) t) := by
  rw [d9c_out.2.2.2]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · simp [memByte, findWrite, show ¬ 16 ≤ t by omega, show ¬ 8 ≤ t by omega, ht]
  · simp [memByte, findWrite, show ¬ 16 ≤ 8 + t by omega, show 8 + t < 16 by omega]
  · simp [memByte, findWrite, show 16 + t < 24 by omega]

/-- **The stores and the return**: the contract's postcondition, the value `mleEv`. -/
theorem store_run (hp : Placed code k) (hpre : EvalPre y S i m) (ha : EvalIn y S m Rd Wr) (hS : 24 ≤ S) {st : MachineState}
    (h : AtStore k S y i m st) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      EvalPost y S i m st'.data) st := by
  obtain ⟨-, -, -, hst, -, hmo, hnwo, -, hscr, -⟩ := hpre
  have h1 := hst.1
  have h2 := hst.2.1
  let out := reg m .rdi
  have hst24 : StackOk m 24 := ⟨by omega, h2, fun t ht ↦ by
    have := hst.2.2 (S - 24 + t) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 24 + t) =
      rspOf m - BitVec.ofNat 64 24 + BitVec.ofNat 64 t by bv_omega] at this⟩
  have hfnw := frame_noWrap hst24
  -- A byte of the frame is of the call's stack, so not the output's.
  have hfs : ∀ p, InRange (stackBelow m 24) 32 p → scratchRet m S p := fun p hp ↦ by
    unfold scratchRet InRange; unfold InRange stackBelow at hp; bv_omega
  have hfr : ∀ p, InRange (stackBelow m 24) 32 p → ¬ InRange out 24 p := fun p hp ↦ (hscr p (hfs p hp)).2
  let env : Env := frameEnv m st.data 24 [(out, 24)]
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨fun t ht ↦ h.mem.2 _ (hst24.2.2 t ht), hfnw⟩,
      ⟨fun t ht ↦ h.mem.2 _ (hmo t ht), hnwo⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
    exact apart_of_not_inRange hfnw (by simp) (by simp) fun t ht hin ↦
      hfr _ hin (inRange_self_add ht (by decide))
  have hin : EnvIn Rd Wr env := EnvIn.of ⟨rwIn fun t ht ↦ ha.stk _ (hfs _ (inRange_self_add ht (by decide))),
    rwIn fun t ht ↦ ha.out _ (inRange_self_add ht (by decide)), trivial⟩
  have hm : Match env exitS st.data := by
    have h0 := match_ofMachine (m := st.data) (regions := [(stackBelow m 24, 32), (out, 24)])
      (vars := fun _ ↦ 0) (ret := 0) (sregions := [32, 24])
      (known := [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)]) (labels := []) (bounds := [])
      (aliases := []) ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · exact h0.withVReg .mm2 (vecOk_vreg .mm2)
    · show rspOf st.data = stackBelow m 24 + BitVec.ofInt 64 0
      rw [h.sp, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · show reg st.data .rdi = out + BitVec.ofInt 64 0
      rw [h.kept .rdi (by simp [keptRegs]), show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
  have hk9 : b9.IsInfixAt Host.prog (k + b9Offset) := b9_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨hx, hsp, hkeep, hmem⟩ := d9c_out
  refine exec_atIn (hk9.slice' 75 5 (by rw [b9_len]; decide)) d9c.run hwf.toWFRo hin
    (fun _ hc ↦ by rw [hx] at hc; cases hc) h.pc hm fun st' hm' hpc' ↦ .done _ ?_
  rw [hx] at hpc'
  simp only [PcOk] at hpc'
  have hreg : ∀ r v, d9c.out.reg r = some v → reg st'.data r = v.eval env :=
    fun r v hv ↦ hm'.regs r v hv
  -- The output's words.
  have hword : ∀ j < 3, WordAt st'.data.dmem (out + BitVec.ofNat 64 (8 * j)) 8
      ((if j = 0 then Sym.vreg .mm2 0 else if j = 1 then Sym.vreg .mm2 1 else Sym.reg .rsi).eval
        env).toNat := fun j hj ↦
    ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf fun t ht ↦ by
      simp only [List.length_map, List.length_range] at ht
      rw [addr_add, hm'.mem 1 out 24 rfl _ (by omega), memByte_store _ _ hj ht]
      simp [symByteOf_eq]
  have hval := h.val
  refine ⟨?_, ?_, ⟨?_, fun p hp ↦ ?_, ⟨fun r hr ↦ ?_, fun p hp ↦ hm'.kept hwf p (h.mem.2 p hp)⟩,
    ?_⟩⟩
  · rw [hpc']
    exact load_ret hst24 fun j hj ↦ h.mem.1 _ fun hin ↦ by
      unfold scratch InRange at hin; bv_omega
  · show reg st'.data .rsp = _
    rw [hreg _ _ hsp]
    simpa using frame_rsp (m0 := m) (m := st.data) (rest := [(out, 24)]) 24 8
  · show WordAt st'.data.dmem out 24 _
    rw [mleEv, show dotBaseYmm (weightsAt m.dmem y.wp y.W8) (rowChunks y m.dmem i) = uOf y m.dmem i
      from dotBase_eq y m.dmem i]
    show WordAt _ _ 24 (F192.toBV (mul (highF y m.dmem i) (uOf y m.dmem i).reduce)).toNat
    rw [← hval]
    have w0 := hword 0 (by decide)
    have w1 := hword 1 (by decide)
    have w2 := hword 2 (by decide)
    simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul, ↓reduceIte, Nat.reduceEqDiff] at w0 w1 w2
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
    exact wordAt_toBV _ w0 w1 w2
  · -- Outside the output and the scratch stack, memory is the entry's.
    refine (hm'.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, hb1, hb2⟩ ↦ hp (.inl ?_)).trans
      (h.mem.1 p fun hs ↦ hp (.inr hs))
    rw [hmem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have hb1' : b = out ∧ sz = 24 := by
      rcases hw with rfl | rfl | rfl <;> simpa [env, frameEnv, Env.ofMachine] using hb.symm
    obtain ⟨rfl, rfl⟩ := hb1'
    have hn : out.toNat + 24 ≤ 2 ^ 64 := hnwo
    show (p - out).toNat < 24
    rcases hw with rfl | rfl | rfl <;> simp at hb1 hb2 <;> bv_omega
  · have hr' : r ∈ List.take 6 keptRegs := by cases r <;> simp_all [calleeSaved, keptRegs]
    exact (reg_of_keepsAll hreg hkeep hr').trans (h.kept r (List.mem_of_mem_take hr'))
  · rw [hm'.df]
    exact h.df

end

end ProverX64V3Clmul.Pool.MleEvalPar.Eval
