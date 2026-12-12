module

public import NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.KeccakGkr.FirstClaim.Windows

/-! Both window loops add one shifted field weight at a time; they use different registers. -/

namespace NativeRustcVmArm.KeccakGkr.FirstClaim

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeVm.Math.Keccak
open NativeRustcVmArm.Vm.FirstClaim NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open LeanVM.Protocol.Verifier
open NativeRustcVm (Region EWAt addr_add_add addr_add_zero)
open NativeRustcVm.KeccakGkr (weightsBytes)

@[expose] public section

inductive Pass where | first | second

def Pass.readBlock : Pass → List Directive | .first => b7 | .second => b13
def Pass.storeBlock : Pass → List Directive | .first => b8 | .second => b14
def Pass.head : Pass → Nat | .first => b7Offset | .second => b13Offset
def Pass.store : Pass → Nat | .first => b8Offset | .second => b14Offset
def Pass.exit : Pass → Nat | .first => b9Offset | .second => b15Offset
def Pass.back : Pass → Label | .first => ".LFirstClaim_7" | .second => ".LFirstClaim_12"
def Pass.shift : Pass → XReg | .first => .X29 | .second => .X24
def Pass.stop : Pass → XReg | .first => .X25 | .second => .X22
def Pass.oldLo : Pass → XReg | .first => .X26 | .second => .X25
def Pass.oldHi : Pass → XReg | .first => .X20 | .second => .X29
def Pass.kept : Pass → List XReg | .first => [.X22, .X23, .X24] | .second => [.X23]

private abbrev rd (p : Pass) := after p.readBlock bitS
private abbrev wr (p : Pass) := after p.storeBlock bitS

private theorem read_run (p : Pass) : exec p.readBlock bitS =
    some (rd p, .call NativeRustcVmArm.Vm.EWMul.entryLabel) := by cases p; exact e7; exact e13

private theorem write_run (p : Pass) : exec p.storeBlock bitS =
    some (wr p, .cond (.not (.cmp .eq .W64 (.ptr 0 16) (.reg p.stop))) p.back) := by
  cases p; exact e8; exact e14

private theorem read_in (p : Pass) : p.readBlock.IsInfixAt code p.head := by
  cases p; exact b7_in_code; exact b13_in_code
private theorem write_in (p : Pass) : p.storeBlock.IsInfixAt code p.store := by
  cases p; exact b8_in_code; exact b14_in_code
private theorem read_nonempty (p : Pass) : p.readBlock ≠ [] := by cases p <;> decide
private theorem write_nonempty (p : Pass) : p.storeBlock ≠ [] := by cases p <;> decide
private theorem read_next (p : Pass) : p.head + p.readBlock.length = p.store := by cases p <;> decide
private theorem write_next (p : Pass) : p.store + p.storeBlock.length = p.exit := by cases p <;> decide

variable [Host] {inst segment output : Array EW} {m0 : MachineData} {k : Nat}

private theorem back_at (p : Pass) (hp : Placed code k) :
    Labels.label p.back = Host.addrOf (k + p.head) := by
  cases p
  · exact hp.label (j := b7Offset) label_7_at
  · exact hp.label (j := b13Offset) label_12_at

omit [Host] in
private theorem read_regs (p : Pass) :
    (rd p).reg .X0 = some (.reg .X27) ∧ (rd p).reg .X1 = some (.reg .X28) ∧
    (rd p).reg .X2 = some (.bin .lslv .W64 (.reg .X21) (.reg p.shift)) ∧
    (rd p).reg .X3 = some (.lit 0) ∧
    (rd p).reg p.oldLo = some (.load 0 0 8) ∧ (rd p).reg p.oldHi = some (.load 0 8 8) ∧
    (rd p).reg p.shift = some (.bin .add .W64 (.reg p.shift) (.lit 1)) := by cases p <;> decide +kernel

omit [Host] in
private theorem read_stable (p : Pass) :
    ([.X19, .X21, .X27, .X28, p.stop] ++ p.kept).all
      (fun r ↦ (bitS.reg r).isSome && (rd p).reg r == bitS.reg r) = true := by cases p <;> decide +kernel

omit [Host] in
private theorem write_stable (p : Pass) :
    ([.X21, .X27, .X28, p.stop, p.shift] ++ p.kept).all
      (fun r ↦ (bitS.reg r).isSome && (wr p).reg r == bitS.reg r) = true := by cases p <;> decide +kernel

omit [Host] in
private theorem write_words (p : Pass) : ∀ i < 8,
    findWrite 0 (0 + i) (wr p).mem = some (.bin .eor .W64 (.reg .X0) (.reg p.oldLo), i) ∧
    findWrite 0 (8 + i) (wr p).mem = some (.bin .eor .W64 (.reg .X1) (.reg p.oldHi), i) := by
  cases p <;> decide +kernel

omit [Host] in
private theorem shl_one {n : Nat} (hn : n < 64) :
    UInt64.ofBitVec (BinOp.apply .lslv .W64 (1#64) (BitVec.ofNat 64 n)) =
      (1 : UInt64) <<< n.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  simp only [BinOp.apply, low_W64, ext_W64, UInt64.toBitVec_shiftLeft]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt hn]

omit [Host] in
private theorem update_weights {d d' : DataMem} {a : BitVec 64} {row : Array EW}
    {win : Window} {j : Nat} {scale : EW}
    (hs : row.size = 1600) (hj : firstBit win + j < 1600)
    (h : ElemsAt d a ((addPrefix row win j scale).getD · 0) 1600)
    (hwrite : EWAt d' (a + BitVec.ofNat 64 (16 * (firstBit win + j)))
      ((addPrefix row win j scale).getD (firstBit win + j) 0 + scale * EW.ofNat (2 ^ (win.toBit + j))))
    (hchange : SameOutside d d' (InRange (a + BitVec.ofNat 64 (16 * (firstBit win + j))) 16)) :
    ElemsAt d' a ((addPrefix row win (j + 1) scale).getD · 0) 1600 := by
  intro i hi
  have hsize := (windowPrefix_size row (firstBit win) win.toBit j scale).trans hs
  change EWAt d' _ ((windowPrefix row (firstBit win) win.toBit (j + 1) scale).getD i 0)
  rw [windowPrefix_succ]
  by_cases he : i = firstBit win + j
  · subst i
    simpa [Array.getD_eq_getD_getElem?, Array.getElem_modify_self, show firstBit win + j <
      (addPrefix row win j scale).size by rw [hsize]; exact hj] using hwrite
  · have hget : ((addPrefix row win j scale).modify (firstBit win + j)
        (· + scale * EW.ofNat (2 ^ (win.toBit + j)))).getD i 0 = (addPrefix row win j scale).getD i 0 := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Ne.symm he]
    rw [hget]
    refine NativeRustcVm.BytesAt.of_sameOutside (h i hi) hchange fun l hl hbad ↦ ?_
    rw [NativeRustcVm.length_ewBytes] at hl
    rw [addr_add_add] at hbad
    exact not_inRange_off (by omega) (by omega) (by omega) hbad

/-- The state before or after a window bit's update. -/
structure BitInv (p : Pass) (m0 origin : MachineData) (row : Array EW) (win : Window)
    (scale : EW) (j : Nat) (st : MachineData) : Prop where
  body : Body m0 st
  args : Args m0 st
  ptr : st.regs.X19.toBitVec = wtsA m0 + BitVec.ofNat 64 (16 * (firstBit win + j))
  stop : (st.regs.getXReg p.stop).toBitVec = wtsA m0 + BitVec.ofNat 64 (16 * (firstBit win + win.len))
  shift : (st.regs.getXReg p.shift).toBitVec = BitVec.ofNat 64 (win.toBit + j)
  one : st.regs.X21.toBitVec = 1#64
  lo : st.regs.X27 = scale.c0
  hi : st.regs.X28 = scale.c1
  keep : ∀ r ∈ p.kept, st.regs.getXReg r = origin.regs.getXReg r
  weights : ElemsAt st.dmem (wtsA m0) ((addPrefix row win j scale).getD · 0) 1600

private theorem bit_step (p : Pass) (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {origin : MachineData} {row : Array EW} {win : Window} {scale : EW}
    (hs : row.size = 1600) (hend : firstBit win + win.len ≤ 1600) (hshift : win.toBit + win.len ≤ 64)
    {j : Nat} (hj : j < win.len) {s : MachineState} (hpc : s.pc = Host.addrOf (k + p.head))
    (h : BitInv p m0 origin row win scale j s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + if j + 1 = win.len then p.exit else p.head) ∧
      BitInv p m0 origin row win scale (j + 1) s'.data) s := by
  let a := wtsA m0 + BitVec.ofNat 64 (16 * (firstBit win + j))
  have hw : (⟨wtsA m0, weightsBytes⟩ : Region) ∈ wsOf m0 := by simp
  have hok := Areas.ok (pre_areas hpre) (Or.inl hw)
  have hidx : firstBit win + j < 1600 := by omega
  obtain ⟨hm, hn⟩ := sub_ok hok (o := 16 * (firstBit win + j)) (n := 16) (by unfold weightsBytes; omega)
  have hmatch : ∀ {d : MachineData}, Body m0 d → d.regs.X19.toBitVec = a →
      (Env.ofMachine d [(a, 16)]).WF ∧ Match (Env.ofMachine d [(a, 16)]) bitS d := by
    intro d hb hx
    refine ⟨wf_one (Mapped.kept' hm hb.kept) hn, match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
      ⟨by
        show (d.regs.getXReg .X19).toBitVec = a + 0#64
        rw [BitVec.add_zero]; exact hx, trivial⟩
      trivial trivial trivial⟩
  obtain ⟨hwf, hm0⟩ := hmatch h.body h.ptr
  refine exec_at ((read_in p).trans hp.1 (read_nonempty p)) (read_run p) hwf hpc hm0
    fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨r0, r1, r2, r3, rlo, rhi, rsh⟩ := read_regs p
  have hb1 := h.body.of_block hm0 hm1 hwf rfl all_slots (by cases p <;> decide)
  have k1 := KeccakGkr.Match.regs_keep hm0 hm1 _ (read_stable p)
  have hd1 := hm1.dmem_eq hwf (by cases p <;> decide)
  have hOld := h.weights (firstBit win + j) hidx
  let old := (addPrefix row win j scale).getD (firstBit win + j) 0
  have lbs := load_ew (env := Env.ofMachine s.data [(a, 16)]) (r := 0) (o := 0)
    (by change EWAt _ (a + BitVec.ofNat 64 0) old; rw [addr_add_zero]; exact hOld)
  have hmlo : s1.data.regs.X0 = scale.c0 := UInt64.toBitVec_inj.mp ((hm1.regs _ _ r0).trans (congrArg UInt64.toBitVec h.lo))
  have hmhi : s1.data.regs.X1 = scale.c1 := UInt64.toBitVec_inj.mp ((hm1.regs _ _ r1).trans (congrArg UInt64.toBitVec h.hi))
  have hmshift : s1.data.regs.X2 = (1 : UInt64) <<< (win.toBit + j).toUInt64 := by
    rw [← shl_one (show win.toBit + j < 64 by omega)]
    apply UInt64.toBitVec_inj.mp
    show (s1.data.regs.getXReg .X2).toBitVec = _
    rw [hm1.regs _ _ r2]
    show BinOp.apply .lslv .W64 s.data.regs.X21.toBitVec (s.data.regs.getXReg p.shift).toBitVec = _
    rw [h.one, h.shift, UInt64.toBitVec_ofBitVec]
  have hmzero : s1.data.regs.X3 = 0 := UInt64.toBitVec_inj.mp (hm1.regs _ _ r3)
  refine call_then hpc1 hmul (hb1.stackOk hpre.1 (by decide) (by decide)) fun s2 hpc2 hpost ↦ ?_
  obtain ⟨hp0, hp1, hsame2, hsv⟩ := hpost
  have hb2 := hb1.call hpre.1 (n := ewMulStack) (by decide) slots_le' (wsOff hpre) hsame2
    (fun _ hw' ↦ Or.inl hw') hsv
  have ha1 : Args m0 s1.data := by
    intro i hi
    rw [hd1]
    exact h.args i hi
  have ha2 : Args m0 s2.data :=
    ha1.keep hpre hb1 (n := ewMulStack) (o := 0) (k := 0) (by decide) (by decide)
      (by decide) hsame2 fun _ hp' ↦ Or.inl hp'
  have hCoe : (⟨s2.data.regs.X0, s2.data.regs.X1⟩ : EW) = scale * EW.ofNat (2 ^ (win.toBit + j)) := by
    rw [hp0, hp1, hmlo, hmhi, hmshift, hmzero, ← ofK_shift_eq_ofNat (by omega)]
    cases scale
    rfl
  have hold0 : (s2.data.regs.getXReg p.oldLo).toBitVec = old.c0.toBitVec := by
    rw [hsv.1 _ (by cases p <;> rfl), hm1.regs _ _ rlo]; exact lbs.1
  have hold1 : (s2.data.regs.getXReg p.oldHi).toBitVec = old.c1.toBitVec := by
    rw [hsv.1 _ (by cases p <;> rfl), hm1.regs _ _ rhi]; exact lbs.2
  have hk2 : ∀ r ∈ ([.X19, .X21, .X27, .X28, p.stop] ++ p.kept),
      s2.data.regs.getXReg r = s.data.regs.getXReg r := by
    intro r hr
    have hs : ∀ r ∈ ([.X19, .X21, .X27, .X28, p.stop] ++ p.kept), calleeSaved r = true := by
      cases p <;> decide
    rw [hsv.1 _ (hs r hr), k1 r hr]
  obtain ⟨hwf2, hm2⟩ := hmatch hb2 (by rw [show s2.data.regs.X19 = _ from hk2 .X19 (by simp)]; exact h.ptr)
  have hpc2' : s2.pc = Host.addrOf (k + p.store) := by
    simpa only [Nat.add_assoc, read_next] using hpc2
  refine exec_at ((write_in p).trans hp.1 (write_nonempty p)) (write_run p) hwf2 hpc2' hm2
    fun s3 hm3 hpc3 ↦ .done _ ?_
  have hwrites : ∀ p', Written (Env.ofMachine s2.data [(a, 16)]) (wr p) p' → InRange a 16 p' :=
    fun _ ↦ Written.inRange_le (r := 0) rfl hn (by decide) (by cases p <;> decide)
  have hs3 : SameOutside s2.data.dmem s3.data.dmem (InRange a 16) :=
    fun _ hp' ↦ hm3.sameOutside hwf2 _ fun hw' ↦ hp' (hwrites _ hw')
  have hR : ∀ p', InRange a 16 p' → NativeRustcVm.InAny (wsOf m0) p' := fun p' hp' ↦
    ⟨_, hw, inRange_mono hp' (by change 16 * (firstBit win + j) + 16 ≤ 25600; omega)⟩
  have hb3 := hb2.write hpre.1 (by decide) slots_le' (wsOff hpre) hm2 hm3 hwf2 rfl all_slots
    (by cases p <;> decide) fun p' hp' ↦ hR p' (hwrites p' hp')
  have ha3 := ha2.keep hpre hb2 (n := 0) (o := 0) (k := 0) (by decide) (by decide) (by decide)
    hs3 fun p' hp' ↦ Or.inr (Or.inl (hR p' hp'))
  have hnew := KeccakGkr.Match.ewAt_write hm3 (r := 0) (o := 0) rfl (by decide)
    (fun i hi ↦ (write_words p i hi).1) (fun i hi ↦ (write_words p i hi).2)
  rw [addr_add_zero] at hnew
  have hnew' : EWAt s3.data.dmem a (old + scale * EW.ofNat (2 ^ (win.toBit + j))) := by
    rw [← hCoe]
    convert hnew using 1
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, hold0, hold1]
    simp only [← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec]
    change (⟨old.c0 ^^^ s2.data.regs.X0, old.c1 ^^^ s2.data.regs.X1⟩ : EW) =
      ⟨s2.data.regs.X0 ^^^ old.c0, s2.data.regs.X1 ^^^ old.c1⟩
    rw [UInt64.xor_comm old.c0, UInt64.xor_comm old.c1]
  have hweights := ws_keep_call hpre hb1 hw (n := ewMulStack) (N := 1600) (by decide)
    (show 16 * 1600 ≤ weightsBytes by decide) (by rw [hd1]; exact h.weights) hsame2
  have k3 := KeccakGkr.Match.regs_keep hm2 hm3 _ (write_stable p)
  have hnext : a + BitVec.ofNat 64 16 = wtsA m0 + BitVec.ofNat 64 (16 * (firstBit win + (j + 1))) := by
    rw [addr_add_add]; congr 2
  have hstop : (s2.data.regs.getXReg p.stop).toBitVec = wtsA m0 + BitVec.ofNat 64 (16 * (firstBit win + win.len)) := by
    rw [hk2 _ (by simp)]; exact h.stop
  have heq : (a + 16#64 == (s2.data.regs.getXReg p.stop).toBitVec) = decide (j + 1 = win.len) := by
    rw [hstop, hnext, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro he
      have he' : BitVec.ofNat 64 (16 * (firstBit win + (j + 1))) =
          BitVec.ofNat 64 (16 * (firstBit win + win.len)) := by bv_omega
      have := congrArg BitVec.toNat he'
      simp only [BitVec.toNat_ofNat] at this
      omega
    · intro he; rw [he]
  simp only [PcOk] at hpc3
  sym_simp at hpc3
  change s3.pc = (if !(a + 16#64 == (s2.data.regs.getXReg p.stop).toBitVec) then Labels.label p.back
    else Host.addrOf (k + p.store + p.storeBlock.length)) at hpc3
  rw [heq, Nat.add_assoc, write_next] at hpc3
  refine ⟨?_, hb3, ha3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, update_weights hs hidx hweights hnew' hs3⟩
  · by_cases hf : j + 1 = win.len
    · simpa [hf] using hpc3
    · simp only [hf, decide_false, Bool.not_false, ↓reduceIte] at hpc3 ⊢
      exact hpc3.trans (back_at p hp)
  · have hr : (wr p).reg .X19 = some (.ptr 0 16) := by cases p <;> decide
    exact (hm3.regs _ _ hr).trans hnext
  · rw [k3 _ (by simp)]; exact hstop
  · rw [k3 _ (by simp), hsv.1 _ (by cases p <;> rfl), hm1.regs _ _ rsh]
    sym_simp
    rw [Env.ofMachine_regs, h.shift, ← BitVec.ofNat_add]
    rfl
  · change (s3.data.regs.getXReg .X21).toBitVec = _
    rw [k3 .X21 (by simp), hk2 .X21 (by simp)]
    exact h.one
  · change s3.data.regs.getXReg .X27 = _
    rw [k3 .X27 (by simp), hk2 .X27 (by simp)]
    exact h.lo
  · change s3.data.regs.getXReg .X28 = _
    rw [k3 .X28 (by simp), hk2 .X28 (by simp)]
    exact h.hi
  · intro r hr; rw [k3 r (by simp [hr]), hk2 r (by simp [hr])]; exact h.keep r hr

/-- A nonempty window's bit loop performs exactly its `windowPrefix` update. -/
theorem bit_loop (p : Pass) (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {origin : MachineData} {row : Array EW} {win : Window} {scale : EW}
    (hs : row.size = 1600) (hend : firstBit win + win.len ≤ 1600) (hshift : win.toBit + win.len ≤ 64) :
    ∀ j ≤ win.len, ∀ {s : MachineState},
    s.pc = Host.addrOf (k + if j = win.len then p.exit else p.head) →
    BitInv p m0 origin row win scale j s.data →
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + p.exit) ∧
      BitInv p m0 origin row win scale win.len s'.data) s := by
  intro j hj
  induction h : win.len - j generalizing j with
  | zero =>
    have he : j = win.len := by omega
    subst j
    intro s hpc hI
    exact .done _ ⟨by simpa using hpc, hI⟩
  | succ n ih =>
    intro s hpc hI
    have hlt : j < win.len := by omega
    exact (bit_step p hp hpre hmul hs hend hshift hlt (by simpa [Nat.ne_of_lt hlt] using hpc) hI).bind
      fun _ ⟨hpc', hn⟩ ↦ ih (j + 1) (by omega) (by omega) hpc' hn

end

end NativeRustcVmArm.KeccakGkr.FirstClaim
