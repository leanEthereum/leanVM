module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.TrExec

/-!
# `fold_group`'s transposes and stores (x86-64)

`tr_block`: the transpose block of half `h`, checked by `trOk`, from accumulators `A i` (zero above
256 bits): the half's 256 bytes of words at `trWin` hold the transposed accumulators, byte `i` of
row `rr` being byte `rr` of accumulator `i` (`trByte`, as `ProverAsm.Mle.storeWords_byte` has the
model's words), every other byte kept; then the next half or limb set up.

`vecOk_trSym`: `trSym`'s lanes are `transposeReg`'s; `trLane_byte`: the stored word's bytes.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Mle

@[expose] public section

/-- The half's words: `RSP + limbR + wordsOff + 256 h`. -/
def trWin (h wordsOff : Nat) (limbR : Reg64) (m : MachineData) : BitVec 64 :=
  reg m .rsp + reg m limbR + BitVec.ofNat 64 (wordsOff + 256 * h)

/-- Byte `o` of the half's words: byte `o / 8` of accumulator `o % 8`. -/
def trByte (A : Nat → BitVec 256) (o : Nat) : UInt8 := UInt8.ofBitVec ((A (o % 8)).lane 8 (o / 8))

end

/-! ## The lanes -/

public section

theorem unpackLanes_eq (high : Bool) (n : Width) (a b : List Sym) :
    unpackLanes high n 4 a b = some ((unpackLanes high n 4 a b).getD []) := by
  cases n <;> rfl

variable [Kraken.Labels] {env : Env}

theorem vecOk_unpk {high : Bool} {n : Width} {la lb : List Sym} {a b : BitVec 256}
    (ha : VecOk env la a) (hb : VecOk env lb b) (h : n.toLaneWidth.bits ≤ 256) :
    VecOk env (unpk high n la lb) (BitVec.unpack (w := .W256) n.toLaneWidth high a b h) :=
  vecOk_v4 (vecOk_unpackLanes (w := .W256) (unpackLanes_eq high n la lb) ha hb h)

/-- **The transpose's lanes.** -/
theorem vecOk_trSym {A : Nat → BitVec 256} (hA : ∀ i < 8, VecOk env (atomsL (accReg i)) (A i))
    (b1 b2 b3 : Bool) : VecOk env (trSym b1 b2 b3) (transposeReg A b1 b2 b3) :=
  vecOk_unpk (vecOk_unpk (vecOk_unpk (hA 0 (by decide)) (hA 1 (by decide)) (by decide))
      (vecOk_unpk (hA 2 (by decide)) (hA 3 (by decide)) (by decide)) (by decide))
    (vecOk_unpk (vecOk_unpk (hA 4 (by decide)) (hA 5 (by decide)) (by decide))
      (vecOk_unpk (hA 6 (by decide)) (hA 7 (by decide)) (by decide)) (by decide)) (by decide)

omit [Kraken.Labels] in
theorem beq_one_toNat {n : Nat} (h : n < 2) : (n == 1).toNat = n := by
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> rfl

/-- **Byte `i` of the word stored at row `rr`** is byte `rr` of accumulator `i`. -/
theorem trLane_byte {A : Nat → BitVec 256} (hA : ∀ i < 8, VecOk env (atomsL (accReg i)) (A i))
    {rr i : Nat} (hrr : rr < 32) (hi : i < 8) :
    ((trLane rr).eval env).lane 8 i = (A i).lane 8 rr := by
  unfold trLane
  dsimp only
  rw [← vecOk_trSym hA _ _ _ (rr % 2 + 2 * (rr / 16)) (by omega), lane64_eq_lane,
    byte_lane64 _ _ _ hi, transposeReg_byte _ _ _ _ (by omega), beq_one_toNat (by omega),
    beq_one_toNat (by omega), beq_one_toNat (by omega)]
  exact congrArg₂ (fun v n ↦ BitVec.lane 8 n v) (congrArg A (by omega)) (by omega)

end

/-! ## The block -/

public section

/-- In writes of 8 aligned bytes, the write at byte `8 rr + b` is the one at `8 rr`. -/
theorem findWrite_aligned {rr b : Nat} (hb : b < 8) : ∀ {ws : List Write},
    (∀ w ∈ ws, w.r = 0 ∧ w.n = 8 ∧ w.off % 8 = 0) →
    findWrite 0 (8 * rr + b) ws = (findWrite 0 (8 * rr) ws).map fun p ↦ (p.1, p.2 + b)
  | [], _ => rfl
  | w :: ws, hws => by
    obtain ⟨hr, hn, ho⟩ := hws w List.mem_cons_self
    rw [findWrite_cons, findWrite_cons]
    by_cases hc : w.off ≤ 8 * rr ∧ 8 * rr < w.off + w.n
    · rw [ite_eq_left ⟨hr, by omega, by omega⟩, ite_eq_left ⟨hr, hc⟩]
      show some (w.v, 8 * rr + b - w.off) = some (w.v, 8 * rr - w.off + b)
      congr 2
      omega
    · rw [ite_eq_right (fun h ↦ hc ⟨by omega, by omega⟩), ite_eq_right (fun h ↦ hc h.2),
        findWrite_aligned hb fun w hw ↦ hws w (List.mem_cons_of_mem _ hw)]

theorem trOk_spec {blk : List Directive} {h wordsOff : Nat} {limbR halfR nibR : Reg64} {lbl : Label}
    (hok : trOk blk h wordsOff limbR halfR nibR lbl = true) :
    ∃ S x, exec blk (trS0 h wordsOff limbR) = some (S, x) ∧
      (h = 0 → x = .fall ∧ S.reg .rcx = some (.reg halfR) ∧ S.reg .rax = some (.lit 0) ∧
        (∀ r, r ≠ .rcx → r ≠ .rax → S.reg r = some (.reg r)) ∧
        ∀ i < 8, S.vreg (accReg i) = some zeroL) ∧
      (h ≠ 0 → x = .cond (limbCond limbR) lbl ∧
        S.reg limbR = some (.bin .add .W64 (.lit 512) (.reg limbR)) ∧
        S.reg nibR = some (.bin .add .W64 (.lit 512) (.reg nibR)) ∧
        ∀ r, r ≠ limbR → r ≠ nibR → S.reg r = some (.reg r)) ∧
      S.vreg .mm0 = some (atomsL .mm0) ∧
      (∀ w ∈ S.mem, w.r = 0 ∧ w.n = 8 ∧ w.off % 8 = 0 ∧ w.off + 8 ≤ 256) ∧
      ∀ rr < 32, findWrite 0 (8 * rr) S.mem = some (trLane rr, 0) := by
  unfold trOk at hok
  generalize exec blk (trS0 h wordsOff limbR) = res at hok ⊢
  match res, hok with
  | some (S, x), hok =>
    simp only [trEndOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hok
    obtain ⟨⟨⟨hx, h0'⟩, hw⟩, hf⟩ := hok
    refine ⟨S, x, rfl, fun h0 ↦ ?_, fun h0 ↦ ?_, h0', fun w hm ↦ ?_, hf⟩
    · rw [ite_eq_left h0] at hx
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hx
      obtain ⟨⟨⟨⟨hx, hcx⟩, hax⟩, hr⟩, hz⟩ := hx
      refine ⟨hx, hcx, hax, fun r h1 h2 ↦ ?_, fun i hi ↦ hz i (List.mem_range.mpr hi)⟩
      rcases hr r (mem_allRegs r) with (h | h) | h
      · exact absurd (Reg64.eq_of_beq h) h1
      · exact absurd (Reg64.eq_of_beq h) h2
      · exact h
    · rw [ite_eq_right h0] at hx
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hx
      obtain ⟨⟨⟨hx, hl⟩, hn⟩, hr⟩ := hx
      refine ⟨hx, hl, hn, fun r h1 h2 ↦ ?_⟩
      rcases hr r (mem_allRegs r) with (h | h) | h
      · exact absurd (Reg64.eq_of_beq h) h1
      · exact absurd (Reg64.eq_of_beq h) h2
      · exact h
    · have := hw w hm
      exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem byteOf_eq_lane (x : BitVec 64) (t : Nat) : Sym.byteOf x t = UInt8.ofBitVec (x.lane 8 t) := by
  rw [lane8_byteOf]

theorem eq_zero_of_vecOk_zeroL [Kraken.Labels] {env : Env} {y : BitVec 512}
    (h : VecOk env zeroL y) : y = 0#512 := by
  refine ProverAsm.Lanes.eq_of_lane_eq 64 8 fun j hj ↦ ?_
  have : vlaneAt zeroL j = .lit 0 := by
    unfold vlaneAt zeroL
    rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | h2
    · rfl
    · rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      rfl
  rw [← lane64_eq_lane, h j (by omega), this]
  simp [Sym.eval]

end

public section
variable [Host]

/-- **The transpose block of half `h`**, checked by `trOk`. -/
theorem tr_block {blk : List Directive} {off h wordsOff : Nat} {limbR halfR nibR : Reg64}
    {lbl : Label} (hk : blk.IsInfixAt Host.prog off)
    (hok : trOk blk h wordsOff limbR halfR nibR lbl = true) (st : MachineState)
    (hpc : st.pc = Host.addrOf off) {A : Nat → BitVec 256}
    (hnw : NoWrap (trWin h wordsOff limbR st.data) 256)
    (hmap : Mapped st.data.dmem (trWin h wordsOff limbR st.data) 256)
    (hacc : ∀ i < 8, st.data.zmms.get512 (accReg i) = (A i).setWidth 512) :
    Eventually (step1 Host.exe) (fun st' ↦
      (h = 0 → st'.pc = Host.addrOf (off + blk.length) ∧ reg st'.data .rcx = reg st.data halfR ∧
        reg st'.data .rax = 0#64 ∧ (∀ r, r ≠ .rcx → r ≠ .rax → reg st'.data r = reg st.data r) ∧
        ∀ i < 8, st'.data.zmms.get512 (accReg i) = 0#512) ∧
      (h ≠ 0 → st'.pc = (if 512#64 + reg st.data limbR = 1536#64 then Host.addrOf (off + blk.length)
          else Kraken.Labels.label! lbl) ∧
        reg st'.data limbR = 512#64 + reg st.data limbR ∧
        reg st'.data nibR = 512#64 + reg st.data nibR ∧
        ∀ r, r ≠ limbR → r ≠ nibR → reg st'.data r = reg st.data r) ∧
      st'.data.zmms.get512 .mm0 = st.data.zmms.get512 .mm0 ∧
      (∀ a, st'.data.dmem.get? a = if (a - trWin h wordsOff limbR st.data).toNat < 256
        then some (trByte A (a - trWin h wordsOff limbR st.data).toNat) else st.data.dmem.get? a) ∧
      st'.data.df = st.data.df) st := by
  obtain ⟨S, x, hx, hh0, hh1, h0, hwr, hf⟩ := trOk_spec hok
  set m := st.data with hmdef
  set W := trWin h wordsOff limbR m with hW
  let env : Env := { Env.ofMachine m [(W, 256)] with roRegions := [] }
  have hb0 : env.base 0 = W := rfl
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hmap, hnw⟩, trivial⟩ ?_
    intro r r' b b' l l' _ hne h1 h2
    have := (List.getElem?_eq_some_iff.mp h1).1
    have := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at *
    omega
  have hm : Match env (trS0 h wordsOff limbR) m := by
    have hm0 : Match env (initRo [] [256]) m :=
      match_ofMachine_ro ⟨rfl, trivial⟩ trivial trivial trivial trivial
    refine Match.withAtoms rfl _ (hm0.withAlias ?_)
    rw [hb0, hW, trWin]
    show reg m .rsp + reg m limbR = _
    rw [BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.add_assoc (reg m .rsp + reg m limbR),
      BitVec.add_right_neg, BitVec.add_zero]
  have hA : ∀ i < 8, VecOk env (atomsL (accReg i)) (A i) := fun i hi ↦
    vecOk_of_setWidth (by
      show BitVec.setWidth 256 (m.zmms.get512 (accReg i)) = A i
      rw [hacc i hi, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq])
      (vecOk_vreg (accReg i))
  refine ProverX64V3Clmul.Pool.exec_at_ro hk hx hwf ?_ hpc hm fun st' hm' hpc' ↦ .done _
    ⟨fun hz ↦ ?_, fun hz ↦ ?_, eq_of_vecOk_atoms (hm'.vregs .mm0 _ h0), fun a ↦ ?_, hm'.df⟩
  · intro l hl
    by_cases hz : h = 0
    · rw [(hh0 hz).1] at hl; cases hl
    · rw [(hh1 hz).1] at hl; cases hl
  · obtain ⟨hx0, hcx, hax, hr, hz8⟩ := hh0 hz
    subst hx0
    refine ⟨hpc', ?_, ?_, fun r h1 h2 ↦ hm'.regs r _ (hr r h1 h2), fun i hi ↦
      eq_zero_of_vecOk_zeroL (hm'.vregs _ _ (hz8 i hi))⟩
    · exact hm'.regs .rcx _ hcx
    · exact hm'.regs .rax _ hax
  · obtain ⟨hx1, hl, hn, hr⟩ := hh1 hz
    subst hx1
    refine ⟨?_, ?_, ?_, fun r h1 h2 ↦ hm'.regs r _ (hr r h1 h2)⟩
    · simp only [PcOk] at hpc'
      rw [hpc']
      have : (limbCond limbR).eval env = !decide (512#64 + reg m limbR = 1536#64) := by
        simp only [limbCond, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64]
        exact Bool.eq_iff_iff.mpr (by simp; rfl)
      rw [this]
      by_cases e : 512#64 + reg m limbR = 1536#64 <;> simp [e]
    · rw [NativeRustcX64.reg, hm'.regs _ _ hl]
      simp [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rfl
    · rw [NativeRustcX64.reg, hm'.regs _ _ hn]
      simp [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rfl
  · -- Memory: the half's words written, the rest kept.
    have hwW : ∀ w ∈ S.mem, w.r = 0 ∧ w.n = 8 ∧ w.off % 8 = 0 := fun w hw ↦
      ⟨(hwr w hw).1, (hwr w hw).2.1, (hwr w hw).2.2.1⟩
    by_cases hin : (a - W).toNat < 256
    · rw [ite_eq_left hin]
      set o := (a - W).toNat with ho
      have ha : a = W + BitVec.ofNat 64 o := by
        rw [ho, BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
      rw [ha, hm'.mem 0 W 256 rfl o hin, memByte, show o = 8 * (o / 8) + o % 8 by omega,
        findWrite_aligned (Nat.mod_lt _ (by decide)) hwW, hf _ (by omega)]
      simp only [Option.map_some, Nat.zero_add]
      congr 1
      rw [byteOf_eq_lane, trLane_byte hA (by omega) (Nat.mod_lt _ (by decide)), trByte,
        show (8 * (o / 8) + o % 8) % 8 = o % 8 by omega, show (8 * (o / 8) + o % 8) / 8 = o / 8 by omega]
    · rw [ite_eq_right hin]
      refine hm'.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hin ?_
      obtain ⟨hr, hn, -, hend⟩ := hwr w hw
      rw [hr] at hb
      simp only [env, Env.ofMachine] at hb
      obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
      omega

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
