module

public import ProverX64V3Clmul.Pool.MleEvalPar.Dot
public import ProverX64V3Clmul.Pool.MleEvalPar.Contract
public import ProverX64V3Clmul.Pool.MleEvalPar.Entry

/-!
# The row evaluation's loop over the row's chunks (x86-64)

From the entry `m` (`EvalPre`), row `i`'s weights `wsOf` and chunks `ksOf`:

- `RegsAt`: the callee-saved registers and RDI as at the entry, RSP 24 below, `high[i]` (`highF`)
  in XMM0's two lanes and RCX; `MemAt`: memory as at the entry outside the scratch stack, the
  mapped memory kept.
- `LoopAt c`: at the loop's head (`L7`, `b6`) after `c` of the `W8` chunks, RAX and RDX at chunk
  `c`'s words of the row and its weights, R10 the chunks left, the sums `accN … c` in XMM3, XMM2,
  XMM1 (`AccIn`). `AtL8`: at `L8` (`b9`) with every chunk summed.
- `loop_step`: one turn (`b6`, the sums `dotHalf` twice: `vecOk_bodyL`), back to `L7` or through
  `b7` to `L8`; `loop_run`: by induction on the chunks left.
-/

namespace ProverX64V3Clmul.Pool.MleEvalPar.Eval

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Field.MleEvalParClosure0
open ProverAsm.Runtime ProverAsm.FieldE

@[expose] public section

/-- `high[i]`'s address. -/
def hiAddr (y : MleLayout) (i : Nat) : BitVec 64 := y.hp + BitVec.ofNat 64 (24 * i)

/-- `high[i]`. -/
def highF (y : MleLayout) (d : DataMem) (i : Nat) : F192 := F192.ofBV (word192 d (hiAddr y i))

/-- The weights and row `i`'s chunks. -/
def wsOf (y : MleLayout) (d : DataMem) : List Weights8 := weightsAt d y.wp y.W8
def ksOf (y : MleLayout) (d : DataMem) (i : Nat) : List (Fin 8 → BitVec 64) := rowChunks y d i

/-- The registers the run keeps or knows from the entry `m`. -/
structure RegsAt (y : MleLayout) (i : Nat) (m d : MachineData) : Prop where
  kept : ∀ r ∈ keptRegs, reg d r = reg m r
  sp : rspOf d = rspOf m - 24#64
  rcx : reg d .rcx = (highF y m.dmem i).c2
  x0 : lane64 (d.zmms.get512 .mm0) 0 = (highF y m.dmem i).c0
  x1 : lane64 (d.zmms.get512 .mm0) 1 = (highF y m.dmem i).c1

/-- Memory in the run from `m`: as at the entry outside the scratch stack, the mapped memory
kept. -/
def MemAt (S : Nat) (m : MachineData) (d : DataMem) : Prop :=
  SameOutside m.dmem d (scratch m S) ∧ Kept m.dmem d

/-- At the loop's head (`L7`) after `c` chunks. -/
structure LoopAt [Host] (k S : Nat) (y : MleLayout) (i : Nat) (m : MachineData) (c : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b6Offset)
  rax : reg st.data .rax = y.tp + BitVec.ofNat 64 (8 * (i * 2 ^ y.lv) + 64 * c + 32)
  rdx : reg st.data .rdx = y.wp + BitVec.ofNat 64 (192 * c + 160)
  r10 : reg st.data .r10 = BitVec.ofNat 64 (y.W8 - c)
  lt : c < y.W8
  regs : RegsAt y i m st.data
  acc : AccIn st.data.zmms (accN (wsOf y m.dmem) (ksOf y m.dmem i) c)
  mem : MemAt S m st.data.dmem
  df : st.data.df = false

/-- At `L8` (`b9`), every chunk summed. -/
structure AtL8 [Host] (k S : Nat) (y : MleLayout) (i : Nat) (m : MachineData)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b9Offset)
  regs : RegsAt y i m st.data
  acc : AccIn st.data.zmms (accN (wsOf y m.dmem) (ksOf y m.dmem i) y.W8)
  mem : MemAt S m st.data.dmem
  df : st.data.df = false

end

public section

theorem length_wsOf (y : MleLayout) (d : DataMem) : (wsOf y d).length = y.W8 := by
  simp [wsOf, weightsAt]

theorem length_ksOf (y : MleLayout) (d : DataMem) (i : Nat) : (ksOf y d i).length = y.W8 := by
  simp [ksOf, rowChunks]

theorem accN_succ (ws : List Weights8) (ks : List (Fin 8 → BitVec 64)) {c : Nat}
    (hw : c < ws.length) (hk : c < ks.length) :
    accN ws ks (c + 1) = dotHalf (dotHalf (accN ws ks c) ws[c] ks[c] 0) ws[c] ks[c] 1 := by
  have hz : c < (ws.zip ks).length := by simp; omega
  rw [accN, List.take_add_one, List.getElem?_eq_getElem hz, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil, List.getElem_zip]
  rfl

theorem ksOf_getElem (y : MleLayout) (d : DataMem) (i : Nat) {c : Nat}
    (h : c < (ksOf y d i).length) :
    (ksOf y d i)[c] = fun q ↦ word64 d (y.tp + BitVec.ofNat 64 (8 * (i * 2 ^ y.lv + 8 * c + q.val))) := by
  simp [ksOf, rowChunks]

theorem accN_zero (ws : List Weights8) (ks : List (Fin 8 → BitVec 64)) :
    accN ws ks 0 = fun _ ↦ 0#256 := rfl

/-- The scratch stack holds no byte the evaluation reads. -/
theorem notScratch_of_evalJ [Kraken.Labels] {y : MleLayout} {S i : Nat} {m : MachineData}
    (hpre : EvalPre y S i m) {p : BitVec 64} (hp : EvalJ y p) : ¬ scratch m S p := fun h ↦
  (hpre.2.2.2.2.2.2.2.2.1 p (by unfold scratchRet InRange; unfold scratch InRange at h; omega)).1 hp

/-- A byte the evaluation reads is as at the entry. -/
theorem MemAt.evalJ [Kraken.Labels] {y : MleLayout} {S i : Nat} {m : MachineData} {d : DataMem}
    (h : MemAt S m d) (hpre : EvalPre y S i m) {p : BitVec 64} (hp : EvalJ y p) :
    d.get? p = m.dmem.get? p :=
  h.1 p (notScratch_of_evalJ hpre hp)

end

public section
variable [Kraken.Labels] {y : MleLayout} {S i : Nat} {m : MachineData}

/-- Chunk `c`'s weights' words, as the loop's region 0 at `wp + 192 c` loads them. -/
theorem ws_load {env : Env} (hpre : EvalPre y S i m) (hmem : MemAt S m env.mem0) {c : Nat}
    (hc : c < y.W8) (hb : env.base 0 = y.wp + BitVec.ofNat 64 (192 * c)) {o : Nat}
    (ho : o + 64 ≤ 192) (q : Fin 8) :
    env.load 0 (o + 8 * q) 8 = word64 m.dmem (y.wp + BitVec.ofNat 64 (192 * c + o + 8 * q)) := by
  have hwp := hpre.2.2.2.2.1.ok.wp_lt
  rw [load_eq_wordOf, word64, hb, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 192 * c + (o + 8 * q) = 192 * c + o + 8 * q by omega]
  congr 1
  exact wordOf_congr fun t ht ↦ hmem.evalJ hpre (.inl (.inr (.inl
    (inRange_off hwp (by have := q.isLt; omega)))))

/-- Chunk `c`'s words of the row, as the loop's region 1 loads them. -/
theorem ks_load {env : Env} (hpre : EvalPre y S i m) (hmem : MemAt S m env.mem0) {c : Nat}
    (hc : c < y.W8) (hb : env.base 1 = y.tp + BitVec.ofNat 64 (8 * (i * 2 ^ y.lv) + 64 * c))
    (q : Fin 8) :
    env.load 1 (0 + 8 * q) 8 = word64 m.dmem (y.tp + BitVec.ofNat 64 (8 * (i * 2 ^ y.lv + 8 * c + q))) := by
  have hinv := hpre.2.2.2.2.1
  have hrow := row_lt hinv.ok hpre.2.2.1 hc q.isLt
  rw [load_eq_wordOf, word64, hb, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 8 * (i * 2 ^ y.lv) + 64 * c + (0 + 8 * q) = 8 * (i * 2 ^ y.lv + 8 * c + q) by ring]
  congr 1
  exact wordOf_congr fun t ht ↦ hmem.evalJ hpre (.inl (.inr (.inr
    (inRange_off hinv.ok.tp_lt (by omega)))))

end

public section
variable [Host] {k : Nat} {y : MleLayout} {S i : Nat} {m : MachineData} {Rd Wr : BitVec 64 → Prop}

omit [Host] in
/-- `n + 1` less one. -/
theorem ofNat_succ_sub_one (n : Nat) : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

/-- **One turn of the loop**: from `L7` after `c` chunks, `L7` after `c + 1`, or past the last
chunk `L8`. -/
theorem loop_step (hp : Placed code k) (hpre : EvalPre y S i m) (ha : EvalIn y S m Rd Wr) {c : Nat} {st : MachineState}
    (h : LoopAt k S y i m c st) :
    Eventually (step1Acc Rd Wr Host.exe)
      (fun st' ↦ LoopAt k S y i m (c + 1) st' ∨ AtL8 k S y i m st') st := by
  have hinv := hpre.2.2.2.2.1
  have hok := hinv.ok
  have hc := h.lt
  have hrow := row_lt hok hpre.2.2.1 hc (q := 7) (by decide)
  have hwp := hok.wp_lt
  have htp := hok.tp_lt
  let b0 := y.wp + BitVec.ofNat 64 (192 * c)
  let b1 := y.tp + BitVec.ofNat 64 (8 * (i * 2 ^ y.lv) + 64 * c)
  let env : Env :=
    { Env.ofMachine st.data [(b0, 192), (b1, 64)] (fun _ ↦ 0) 0 with roRegions := [0, 1] }
  have hmem0 : MemAt S m env.mem0 := h.mem
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun t ht ↦ ?_, ?_⟩, ⟨fun t ht ↦ ?_, ?_⟩, trivial⟩ ?_
    · have hin := inRange_off (j := t) hwp (show 192 * c + t < 192 * y.W8 by omega)
      show (st.data.dmem.get? (y.wp + BitVec.ofNat 64 (192 * c) + BitVec.ofNat 64 t)).isSome
      rw [h.mem.evalJ hpre (.inl (.inr (.inl hin)))]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hinv.low_mapped (192 * c + t) (by omega)
    · show (y.wp + BitVec.ofNat 64 (192 * c)).toNat + 192 ≤ 2 ^ 64
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · have hin := inRange_off (j := t) htp
        (show 8 * (i * 2 ^ y.lv) + 64 * c + t < 8 * y.tl by omega)
      show (st.data.dmem.get? (y.tp + BitVec.ofNat 64 (8 * (i * 2 ^ y.lv) + 64 * c) +
        BitVec.ofNat 64 t)).isSome
      rw [h.mem.evalJ hpre (.inl (.inr (.inr hin)))]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hinv.table_mapped (8 * (i * 2 ^ y.lv) + 64 * c + t) (by omega)
    · show (y.tp + BitVec.ofNat 64 (8 * (i * 2 ^ y.lv) + 64 * c)).toNat + 64 ≤ 2 ^ 64
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · intro r r' _ _ _ _ hro _ h1 _
      have : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
      exact absurd (show r ∈ [0, 1] by simp; omega) hro
  have hin : EnvIn Rd Wr env := by
    refine EnvIn.of ⟨roIn (ro := [0, 1]) (by decide) fun t ht ↦ ha.rd _ (.inl (.inr (.inl ?_))),
      roIn (ro := [0, 1]) (by decide) fun t ht ↦ ha.rd _ (.inl (.inr (.inr ?_))), trivial⟩
    · have ht : t < 192 := ht
      exact inRange_off (j := t) hwp (show 192 * c + t < 192 * y.W8 by omega)
    · have ht : t < 64 := ht
      exact inRange_off (j := t) htp (show 8 * (i * 2 ^ y.lv) + 64 * c + t < 8 * y.tl by omega)
  have hm : Match env loopS st.data := by
    have h0 := match_ofMachine_ro (m := st.data) (regions := [(b0, 192), (b1, 64)])
      (vars := fun _ ↦ 0) (ret := 0) (ro := [0, 1]) (sregions := [192, 64])
      (known := [(.rdx, .ptr 0 160), (.rax, .ptr 1 32)]) (labels := []) (bounds := [])
      (aliases := []) ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · unfold loopS accS initRo
      exact (((h0.withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)).withVReg .mm2
        (vecOk_vreg .mm2)).withVReg .mm3 (vecOk_vreg .mm3)
    · show reg st.data .rdx = b0 + BitVec.ofInt 64 160
      rw [h.rdx, show BitVec.ofInt 64 160 = BitVec.ofNat 64 160 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
    · show reg st.data .rax = b1 + BitVec.ofInt 64 32
      rw [h.rax, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
  have hk6 : b6.IsInfixAt Host.prog (k + b6Offset) := b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨hx6, hrax, hrdx, hr10, hkeep, hmem6, hv0, hv1, hv2, hv3⟩ := c6_out
  have hcw : c < (wsOf y m.dmem).length := by rw [length_wsOf]; exact hc
  have hck : c < (ksOf y m.dmem i).length := by rw [length_ksOf]; exact hc
  -- The chunk's words, as the regions load them.
  have hlo : ∀ q : Fin 8, env.load 0 (0 + 8 * q) 8 = ((wsOf y m.dmem)[c]'hcw).lo q := fun q ↦ by
    rw [ws_load hpre hmem0 hc rfl (by norm_num) q]
    simp [wsOf, weightsAt]
  have hhi : ∀ q : Fin 8, env.load 0 (64 + 8 * q) 8 = ((wsOf y m.dmem)[c]'hcw).hi q := fun q ↦ by
    rw [ws_load hpre hmem0 hc rfl (by norm_num) q]
    simp [wsOf, weightsAt]
  have hc2 : ∀ q : Fin 8, env.load 0 (128 + 8 * q) 8 = ((wsOf y m.dmem)[c]'hcw).c2 q := fun q ↦ by
    rw [ws_load hpre hmem0 hc rfl (by norm_num) q]
    simp [wsOf, weightsAt]
  have hkq : ∀ q : Fin 8, env.load 1 (0 + 8 * q) 8 = ((ksOf y m.dmem i)[c]'hck) q := fun q ↦ by
    rw [ks_load hpre hmem0 hc rfl q, ksOf_getElem]
  have hbody := vecOk_bodyL hlo hhi hc2 hkq (acc := accN (wsOf y m.dmem) (ksOf y m.dmem i) c)
    fun j hj ↦ h.acc j hj
  -- What a state after the body holds.
  have post : ∀ d : MachineData, Match env c6.out d →
      reg d .rax = y.tp + BitVec.ofNat 64 (8 * (i * 2 ^ y.lv) + 64 * (c + 1) + 32) ∧
      reg d .rdx = y.wp + BitVec.ofNat 64 (192 * (c + 1) + 160) ∧
      reg d .r10 = BitVec.ofNat 64 (y.W8 - c) - 1#64 ∧ RegsAt y i m d ∧
      AccIn d.zmms (accN (wsOf y m.dmem) (ksOf y m.dmem i) (c + 1)) ∧ MemAt S m d.dmem ∧
      d.df = false := by
    intro d hmd
    have hreg : ∀ r v, c6.out.reg r = some v → reg d r = v.eval env := fun r v hv ↦ hmd.regs r v hv
    have kreg : ∀ r ∈ (.rsp :: .rcx :: keptRegs), reg d r = reg st.data r :=
      fun r hr ↦ reg_of_keepsAll hreg hkeep hr
    refine ⟨?_, ?_, ?_, ⟨fun r hr ↦ ?_, ?_, ?_, ?_, ?_⟩, fun j hj ↦ ?_, ?_, ?_⟩
    · rw [hreg _ _ hrax]
      show b1 + BitVec.ofInt 64 96 = _
      rw [show BitVec.ofInt 64 96 = BitVec.ofNat 64 96 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      congr 2
    · rw [hreg _ _ hrdx]
      show b0 + BitVec.ofInt 64 352 = _
      rw [show BitVec.ofInt 64 352 = BitVec.ofNat 64 352 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      congr 2
    · rw [hreg _ _ hr10]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show reg st.data .r10 - 1#64 = _
      rw [h.r10]
    · exact (kreg r (by simp [hr])).trans (h.regs.kept r hr)
    · show reg d .rsp = _
      rw [kreg .rsp (by simp)]
      exact h.regs.sp
    · rw [kreg .rcx (by simp)]
      exact h.regs.rcx
    · rw [hmd.vregs .mm0 _ hv0 0 (by decide)]
      exact h.regs.x0
    · rw [hmd.vregs .mm0 _ hv0 1 (by decide)]
      exact h.regs.x1
    · obtain ⟨p0, p1, p2⟩ := body_perm j hj
      rw [accN_succ _ _ hcw hck]
      refine ⟨?_, ?_, ?_⟩
      · rw [hmd.vregs .mm3 _ hv3 j (show 64 * j < 512 by omega), eval_eq_of_perm p0, ← hbody 0 j (show 64 * j < 256 by omega)]
      · rw [hmd.vregs .mm2 _ hv2 j (show 64 * j < 512 by omega), eval_eq_of_perm p1, ← hbody 1 j (show 64 * j < 256 by omega)]
      · rw [hmd.vregs .mm1 _ hv1 j (show 64 * j < 512 by omega), eval_eq_of_perm p2, ← hbody 2 j (show 64 * j < 256 by omega)]
    · rw [hmd.dmem_eq_ro hwf hmem6]
      exact hmem0
    · rw [hmd.df]
      exact h.df
  refine exec_atIn hk6 c6.run hwf hin (fun _ hx ↦ by rw [hx6] at hx; cases hx) h.pc hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hax, hdx, h10, hregs, hacc, hmemA, hdf⟩ := post st1.data hm1
  rw [hx6] at hpc1
  simp only [PcOk] at hpc1
  have hcond : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .r10) (.lit 1)) (.lit 0))).eval env =
      decide (c + 1 < y.W8) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
    show (!(reg st.data .r10 - BitVec.ofNat 64 1 == BitVec.ofNat 64 0)) = _
    rw [h.r10, show y.W8 - c = (y.W8 - (c + 1)) + 1 by omega, ofNat_succ_sub_one]
    have hW : y.W8 < 2 ^ 64 := by omega
    by_cases hl : c + 1 < y.W8
    · rw [decide_eq_true hl]
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
      intro he
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this
      omega
    · rw [decide_eq_false hl, show y.W8 - (c + 1) = 0 by omega]
      rfl
  by_cases hl : c + 1 < y.W8
  · -- Back to `L7`.
    refine .done _ (.inl ⟨?_, hax, hdx, ?_, hl, hregs, hacc, hmemA, hdf⟩)
    · simp only [hpc1, hcond, decide_eq_true hl, ↓reduceIte]
      rw [hp.label label_7_at]
      rfl
    · rw [h10, show y.W8 - c = (y.W8 - (c + 1)) + 1 by omega, ofNat_succ_sub_one]
  · -- Past the last chunk: `b7` jumps to `L8`.
    simp only [hcond, decide_eq_false hl, Bool.false_eq_true, ↓reduceIte] at hpc1
    have hpc1' : st1.pc = Host.addrOf (k + b7Offset) := by
      rw [hpc1, Nat.add_assoc, b6_next]
    have hk7 : b7.IsInfixAt Host.prog (k + b7Offset) := b7_in_code.trans hp.1 (List.cons_ne_nil _ _)
    obtain ⟨hx7, ho7⟩ := c7_out
    refine exec_atIn hk7 c7.run hwf hin (fun _ hx ↦ by rw [hx7] at hx; cases hx) hpc1' hm1
      fun st2 hm2 hpc2 ↦ ?_
    rw [ho7] at hm2
    obtain ⟨-, -, -, hregs2, hacc2, hmem2, hdf2⟩ := post st2.data hm2
    rw [hx7] at hpc2
    simp only [PcOk] at hpc2
    refine .done _ (.inr ⟨?_, hregs2, ?_, hmem2, hdf2⟩)
    · rw [hpc2, hp.label label_8_at]
      rfl
    · rwa [show y.W8 = c + 1 by omega]

/-- **The loop**: from `L7` after `c` chunks, `L8`. -/
theorem loop_run (hp : Placed code k) (hpre : EvalPre y S i m) (ha : EvalIn y S m Rd Wr) :
    ∀ (e c : Nat) (st : MachineState), e = y.W8 - c → LoopAt k S y i m c st →
      Eventually (step1Acc Rd Wr Host.exe) (AtL8 k S y i m) st := by
  intro e
  induction e with
  | zero => intro c st he hL; have := hL.lt; omega
  | succ e ih =>
    intro c st he hL
    refine Eventually.bindR (loop_step hp hpre ha hL) fun st' h ↦ ?_
    rcases h with hL' | h8
    · exact ih (c + 1) st' (by omega) hL'
    · exact .done _ h8

end

end ProverX64V3Clmul.Pool.MleEvalPar.Eval
