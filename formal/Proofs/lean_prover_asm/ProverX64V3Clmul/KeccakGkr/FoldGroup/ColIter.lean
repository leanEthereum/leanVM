module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.ColExec

/-!
# `fold_group`'s column loop, one pass (x86-64)

`col_iter`: a pass of the column loop's body `blk`, checked by `colOk`, from a machine whose
column (32 bytes at `colWin`) and tables (512 bytes at `nibWin`) hold the bytes `c` and `T`, whose
YMM0 holds the nibble mask and whose accumulators hold `A i` (zero above 256 bits): the
accumulators become `A i` plus the images of the column's nibbles in tables `2 i` and `2 i + 1`
(`colStep`), RCX and RAX advance, nothing else changes; the pass returns to `blk` unless the
counter (`cntNext`) reaches its limit.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Mle

@[expose] public section

/-- The column's address: `RSP + RCX + colsOff` (first half), RCX (second). -/
def colWin (h colsOff : Nat) (m : MachineData) : BitVec 64 :=
  if h = 0 then reg m .rsp + reg m .rcx + BitVec.ofNat 64 colsOff else reg m .rcx

/-- The tables' address: `RAX - 480` (first half), `nibR + RAX - 480` (second). -/
def nibWin (h : Nat) (nibR : Reg64) (m : MachineData) : BitVec 64 :=
  (if h = 0 then reg m .rax else reg m nibR + reg m .rax) - 480#64

/-- The counter after the pass: RCX `+ 64` (first half), RAX `+ 1536` (second). -/
def cntNext (h : Nat) (m : MachineData) : BitVec 64 :=
  if h = 0 then 64#64 + reg m .rcx else 1536#64 + reg m .rax

/-- A register of 32 bytes. -/
def bytesYmm (f : Nat → UInt8) : BitVec 256 := ymmOfBytes fun p ↦ (f p).toBitVec

/-- **The column step** of accumulator `A` by the column `c` and the tables `t0` (low nibbles) and
`t1` (high nibbles). -/
def colStep (A : BitVec 256) (c t0 t1 : Nat → UInt8) : BitVec 256 :=
  A ^^^ (BitVec.shuffleBytes (w := .W256) (bytesYmm t0) (bytesYmm c &&& nibbleMask) ^^^
    BitVec.shuffleBytes (w := .W256) (bytesYmm t1) (srli16 (bytesYmm c) &&& nibbleMask))

end

/-! ## Lanes -/

public section

theorem lane8_byteOf (x : BitVec 64) (t : Nat) : x.lane 8 t = (Sym.byteOf x t).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.lane, BitVec.extractLsb'_toNat, Sym.byteOf, Nat.shiftRight_eq_div_pow]

theorem lane64_setWidth512 (x : BitVec 256) (j : Nat) :
    lane64 (x.setWidth 512) j = if j < 4 then lane64 x j else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_lane64, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  split_ifs with hj
  · simp [lane64, hi, show 64 * j + i < 512 by omega]
  · simp only [BitVec.getLsbD_zero]
    rw [BitVec.getLsbD_of_ge x _ (by omega)]
    simp

theorem colTwin_length (i : Nat) : (colTwin i).length = 4 := by
  unfold colTwin stepTwin v4
  split_ifs <;> simp [mkLanes]

variable [Kraken.Labels] {env : Env}

/-- A 32-byte load of bytes `f` in memory. -/
theorem vecOk_ldL {r off : Nat} {f : Nat → UInt8}
    (hmem : ∀ p < 32, env.mem0.get? (env.base r + BitVec.ofNat 64 (off + p)) = some (f p)) :
    VecOk env (ldL r off) (bytesYmm f) := by
  refine VecOk.mkLanes 4 rfl fun j hj ↦ ?_
  show lane64 (bytesYmm f) j = env.load r (off + 8 * j) 8
  refine ProverAsm.Lanes.eq_of_lane_eq 8 8 fun b hb ↦ ?_
  rw [lane64_eq_lane, byte_lane64 _ _ _ hb, bytesYmm, byte_ymmOfBytes _ (by omega),
    lane8_byteOf, byteOf_load hb (by decide), show off + 8 * j + b = off + (8 * j + b) by omega,
    hmem _ (by omega)]
  rfl

/-- Lanes whose values are those of the low 256 bits of `y`. -/
theorem vecOk_of_setWidth {ls : List Sym} {y : BitVec 512} {x : BitVec 256} (hy : y.setWidth 256 = x)
    (h : VecOk env ls y) : VecOk env ls x := fun j hj ↦ by
  rw [← h j (by omega), ← hy]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [lane64, hi, show 64 * j + i < 256 by omega]

/-- Four lanes of a 512-bit register that are those of `x`: the register is `x`, zero above. -/
theorem eq_setWidth_of_vecOk {ls : List Sym} {y : BitVec 512} {x : BitVec 256} (hl : ls.length ≤ 4)
    (hy : VecOk env ls y) (hx : VecOk env ls x) : y = x.setWidth 512 := by
  refine ProverAsm.Lanes.eq_of_lane_eq 64 8 fun j hj ↦ ?_
  rw [← lane64_eq_lane, ← lane64_eq_lane, hy j (by omega), lane64_setWidth512]
  split_ifs with h4
  · exact (hx j (by omega)).symm
  · unfold vlaneAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

/-- Two machines' registers whose lanes are the same atoms are equal. -/
theorem eq_of_vecOk_atoms {r : RegMm} {y : BitVec 512} (hy : VecOk env (atomsL r) y) :
    y = env.zmms r := by
  refine ProverAsm.Lanes.eq_of_lane_eq 64 8 fun j hj ↦ ?_
  rw [← lane64_eq_lane, ← lane64_eq_lane, hy j (by omega)]
  simp [atomsL, vlaneAt_mkLanes, hj, Sym.eval]

end

/-! ## The pass -/

public section

theorem colOk_spec {blk : List Directive} {h colsOff : Nat} {nibR : Reg64} {lim : Nat} {lbl : Label}
    (hok : colOk blk h colsOff nibR lim lbl = true) :
    ∃ S, exec blk (colS0 h colsOff nibR) = some (S, .cond (cntCond h lim) lbl) ∧ S.mem = [] ∧
      S.reg .rcx = some (.bin .add .W64 (.lit 64) (.reg .rcx)) ∧
      S.reg .rax = some (.bin .add .W64 (.lit 1536) (.reg .rax)) ∧
      (∀ r, r ≠ .rcx → r ≠ .rax → S.reg r = some (.reg r)) ∧
      S.vreg .mm0 = some (atomsL .mm0) ∧ ∀ i < 8, S.vreg (accReg i) = some (colTwin i) := by
  unfold colOk at hok
  generalize exec blk (colS0 h colsOff nibR) = res at hok ⊢
  match res, hok with
  | some (S, .cond c l), hok =>
    simp only [colEndOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true,
      List.mem_range, Bool.or_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hm⟩, hcx⟩, hax⟩, hr⟩, h0⟩, hacc⟩ := hok
    refine ⟨S, rfl, hm, hcx, hax, fun r h1 h2 ↦ ?_, h0, hacc⟩
    rcases hr r (mem_allRegs r) with (h | h) | h
    · exact absurd (Reg64.eq_of_beq h) h1
    · exact absurd (Reg64.eq_of_beq h) h2
    · exact h

theorem cntCond_eval [Kraken.Labels] (env : Env) (h lim : Nat) :
    (cntCond h lim).eval env = !(decide ((if h = 0 then 64#64 + env.regs .rcx
      else 1536#64 + env.regs .rax) = BitVec.ofNat 64 lim)) := by
  unfold cntCond
  split_ifs <;> simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64] <;>
    exact Bool.eq_iff_iff.mpr (by simp)

theorem Match.withAtoms {env : Env} [Kraken.Labels] {m : MachineData} (henv : env.zmms = m.zmms.get512) :
    ∀ (rs : List RegMm) {S : SState}, Match env S m → Match env (withAtoms S rs) m
  | [], _, hm => hm
  | r :: rs, _, hm => Match.withAtoms henv rs (hm.withVReg r (henv ▸ vecOk_vreg r))

end

public section
variable [Host]

/-- **One pass of the column loop**, checked by `colOk`. -/
theorem col_iter {blk : List Directive} {off h colsOff : Nat} {nibR : Reg64} {lim : Nat}
    {lbl : Label} (hk : blk.IsInfixAt Host.prog off) (hok : colOk blk h colsOff nibR lim lbl = true)
    (hlbl : Kraken.Labels.label! lbl = Host.addrOf off) (st : MachineState)
    (hpc : st.pc = Host.addrOf off) {c : Nat → UInt8} {T : Nat → Nat → UInt8}
    {A : Nat → BitVec 256} (hcw : NoWrap (colWin h colsOff st.data) 32)
    (hnw : NoWrap (nibWin h nibR st.data) 512)
    (hcol : ∀ p < 32, st.data.dmem.get? (colWin h colsOff st.data + BitVec.ofNat 64 p) = some (c p))
    (htab : ∀ t < 16, ∀ p < 32,
      st.data.dmem.get? (nibWin h nibR st.data + BitVec.ofNat 64 (32 * t + p)) = some (T t p))
    (hmask : (st.data.zmms.get512 .mm0).setWidth 256 = nibbleMask)
    (hacc : ∀ i < 8, st.data.zmms.get512 (accReg i) = (A i).setWidth 512) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = (if cntNext h st.data = BitVec.ofNat 64 lim then Host.addrOf (off + blk.length)
        else Host.addrOf off) ∧
      reg st'.data .rcx = 64#64 + reg st.data .rcx ∧ reg st'.data .rax = 1536#64 + reg st.data .rax ∧
      (∀ r, r ≠ .rcx → r ≠ .rax → reg st'.data r = reg st.data r) ∧
      st'.data.zmms.get512 .mm0 = st.data.zmms.get512 .mm0 ∧
      (∀ i < 8, st'.data.zmms.get512 (accReg i) =
        (colStep (A i) c (T (2 * i)) (T (2 * i + 1))).setWidth 512) ∧
      st'.data.dmem = st.data.dmem ∧ st'.data.df = st.data.df) st := by
  obtain ⟨S, hx, hmem, hcx, hax, hregs, h0, hacc'⟩ := colOk_spec hok
  set m := st.data with hmdef
  let env : Env := { Env.ofMachine m [(colWin h colsOff m, 32), (nibWin h nibR m, 512)] with
    roRegions := [0, 1] }
  have hb0 : env.base 0 = colWin h colsOff m := rfl
  have hb1 : env.base 1 = nibWin h nibR m := rfl
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ ?_, hcw⟩, ⟨fun i hi ↦ ?_, hnw⟩, trivial⟩ ?_
    · show (m.dmem.get? (colWin h colsOff m + BitVec.ofNat 64 i)).isSome = true
      rw [hcol i hi]; rfl
    · show (m.dmem.get? (nibWin h nibR m + BitVec.ofNat 64 i)).isSome = true
      rw [show i = 32 * (i / 32) + i % 32 by omega, htab _ (by omega) _ (by omega)]; rfl
    intro r r' b b' l l' hr _ h1 _
    have := (List.getElem?_eq_some_iff.mp h1).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil, List.mem_cons,
      List.not_mem_nil] at hr this
    omega
  -- The start: the aliases and the atoms.
  have hm : Match env (colS0 h colsOff nibR) m := by
    have hm0 : Match env (initRo [0, 1] [32, 512]) m :=
      match_ofMachine_ro ⟨rfl, rfl, trivial⟩ trivial trivial trivial trivial
    refine Match.withAtoms rfl colVRegs ((hm0.withAlias ?_).withAlias ?_)
    · rw [hb0]
      unfold colAlias colWin
      split_ifs
      · show reg m .rsp + reg m .rcx =
          reg m .rsp + reg m .rcx + BitVec.ofNat 64 colsOff + BitVec.ofInt 64 (-(colsOff : Int))
        rw [BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.add_assoc (reg m .rsp + reg m .rcx),
          BitVec.add_right_neg, BitVec.add_zero]
      · show reg m .rcx = reg m .rcx + BitVec.ofInt 64 0
        simp
    · rw [hb1]
      unfold nibAlias nibWin
      split_ifs <;> simp [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.sub_add_cancel] <;> rfl
  -- The inputs' lanes.
  have hmV : VecOk env (atomsL .mm0) nibbleMask := vecOk_of_setWidth hmask (vecOk_vreg .mm0)
  have hcV : VecOk env (ldL 0 0) (bytesYmm c) :=
    vecOk_ldL fun p hp ↦ by rw [hb0, Nat.zero_add]; exact hcol p hp
  have htV : ∀ t < 16, VecOk env (ldL 1 (32 * t)) (bytesYmm (T t)) := fun t ht ↦
    vecOk_ldL fun p hp ↦ by rw [hb1]; exact htab t ht p hp
  have haV : ∀ i < 8, VecOk env (atomsL (accReg i)) (A i) := fun i hi ↦
    vecOk_of_setWidth (by show BitVec.setWidth 256 (m.zmms.get512 (accReg i)) = A i; rw [hacc i hi, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq])
      (vecOk_vreg (accReg i))
  refine ProverX64V3Clmul.Pool.exec_at_ro hk hx hwf (fun l hl ↦ by cases hl) hpc hm fun st' hm' hpc' ↦ .done _
    ⟨?_, ?_, ?_, fun r h1 h2 ↦ ?_, ?_, fun i hi ↦ ?_, Match.dmem_eq_ro hm' hwf hmem, hm'.df⟩
  · simp only [PcOk] at hpc'
    have hcn : (if h = 0 then 64#64 + env.regs .rcx else 1536#64 + env.regs .rax) = cntNext h m := by
      unfold cntNext; split_ifs <;> rfl
    rw [hpc', cntCond_eval, hcn, hlbl]
    by_cases e : cntNext h m = BitVec.ofNat 64 lim <;> simp [e]
  · rw [NativeRustcX64.reg, hm'.regs .rcx _ hcx]
    simp [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  · rw [NativeRustcX64.reg, hm'.regs .rax _ hax]
    simp [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  · exact hm'.regs r _ (hregs r h1 h2)
  · exact eq_of_vecOk_atoms (hm'.vregs .mm0 _ h0)
  · exact eq_setWidth_of_vecOk (by rw [colTwin_length]) (hm'.vregs _ _ (hacc' i hi))
      (vecOk_stepTwin hmV hcV (htV _ (by omega)) (htV _ (by omega)) (haV i hi))

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
