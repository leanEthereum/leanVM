module

public import Bridge.NativeRustcVmArm.Code.Vm.Kmul.Names
public import NativeRustcVmArm.KeccakGkr.FirstClaim.Windows

/-! Both window loops scale a cubic field element by a base-field bit, using one `kmul` per limb. -/

namespace NativeRustcVmArm.KeccakGkr.FirstClaim

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeVm.Math.Keccak
open NativeRustcVmArm.Vm.FirstClaim NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open LeanVM.Protocol.Verifier
open NativeRustcVm (Region EWAt WordAt addr_add_add addr_add_zero)
open NativeRustcVm.KeccakGkr (weightsBytes)

@[expose] public section

abbrev KmulSpec [Host] := Spec (Labels.label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost

inductive Pass where | first | second

def Pass.callBlock : Pass → Fin 3 → List Directive
  | .first, i => [b7, b8, b9][i.val]
  | .second, i => [b15, b16, b17][i.val]

def Pass.callOff : Pass → Fin 3 → Nat
  | .first, i => [b7Offset, b8Offset, b9Offset][i.val]
  | .second, i => [b15Offset, b16Offset, b17Offset][i.val]

def Pass.storeBlock : Pass → List Directive | .first => b10 | .second => b18
def Pass.head (p : Pass) : Nat := p.callOff 0
def Pass.store : Pass → Nat | .first => b10Offset | .second => b18Offset
def Pass.exit : Pass → Nat | .first => b11Offset | .second => b19Offset
def Pass.back : Pass → Label | .first => ".LFirstClaim_6" | .second => ".LFirstClaim_11"
/-- The weight's address. -/
def Pass.ptr : Pass → XReg | .first => .X25 | .second => .X23
/-- The bit of the output word. -/
def Pass.shift : Pass → XReg | .first => .X24 | .second => .X25
/-- The scale's first limb, at the loop's head. -/
def Pass.lo : Pass → XReg | .first => .X10 | .second => .X28
/-- The scale's third limb, at the loop's head. -/
def Pass.last : Pass → XReg | .first => .X20 | .second => .X26
def Pass.bit : Pass → Sym | .first => .lit 1 | .second => .reg .X13
def Pass.old0 : Pass → XReg | .first => .X19 | .second => .X27
def Pass.old1 : Pass → XReg | .first => .X23 | .second => .X19
def Pass.old2 : Pass → XReg | .first => .X27 | .second => .X24
def Pass.start (p : Pass) : SState := bitS p.ptr

private abbrev rd (p : Pass) (i : Fin 3) := after (p.callBlock i) p.start
private abbrev wr (p : Pass) := after p.storeBlock p.start

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private theorem call_run (p : Pass) (i : Fin 3) : exec (p.callBlock i) p.start =
    some (rd p i, .call NativeRustcVmArm.Vm.Kmul.entryLabel) := by
  cases p <;> rcases fin3_cases i with rfl | rfl | rfl
  · exact e7
  · exact e8
  · exact e9
  · exact e15
  · exact e16
  · exact e17

private theorem write_run (p : Pass) : exec p.storeBlock p.start =
    some (wr p, .cond (.not (.cmp .eq .W64 (.ptr 1 24) (.load 0 96 8))) p.back) := by
  cases p; exact e10; exact e18

private theorem call_in (p : Pass) (i : Fin 3) : (p.callBlock i).IsInfixAt code (p.callOff i) := by
  cases p <;> rcases fin3_cases i with rfl | rfl | rfl
  · exact b7_in_code
  · exact b8_in_code
  · exact b9_in_code
  · exact b15_in_code
  · exact b16_in_code
  · exact b17_in_code

private theorem write_in (p : Pass) : p.storeBlock.IsInfixAt code p.store := by
  cases p; exact b10_in_code; exact b18_in_code

private def afterCall (p : Pass) (i : Fin 3) : Nat :=
  if h : i.val + 1 < 3 then p.callOff ⟨i.val + 1, h⟩ else p.store

private theorem call_next (p : Pass) (i : Fin 3) : p.callOff i + (p.callBlock i).length = afterCall p i := by
  cases p <;> rcases fin3_cases i with rfl | rfl | rfl <;> decide

private theorem write_next (p : Pass) : p.store + p.storeBlock.length = p.exit := by cases p <;> decide

private theorem call_nonempty (p : Pass) (i : Fin 3) : p.callBlock i ≠ [] := by
  revert i; cases p <;> decide

private theorem call_no_write (p : Pass) (i : Fin 3) : (rd p i).mem = [] := by
  revert i; cases p <;> decide +kernel

private theorem call_keep_sp (p : Pass) (i : Fin 3) : keepsAll p.start (rd p i) [] = true := by
  revert i; cases p <;> decide +kernel

private theorem write_words (p : Pass) : ∀ i < 8,
    findWrite 1 (0 + i) (wr p).mem = some (.bin .eor .W64 (.reg .X21) (.reg p.old0), i) ∧
    findWrite 1 (8 + i) (wr p).mem = some (.bin .eor .W64 (.reg .X22) (.reg p.old1), i) ∧
    findWrite 1 (16 + i) (wr p).mem = some (.bin .eor .W64 (.reg .X0) (.reg p.old2), i) := by
  cases p <;> decide +kernel

private theorem prepare₀ (p : Pass) :
    (rd p 0).reg .X0 = some (.bin .lslv .W64 p.bit (.reg p.shift)) ∧
    (rd p 0).reg .X20 = some (.bin .lslv .W64 p.bit (.reg p.shift)) ∧
    (rd p 0).reg .X1 = some (.reg p.lo) ∧ (rd p 0).reg .X28 = some (.reg p.lo) ∧
    (rd p 0).reg .X26 = some (.reg p.last) ∧
    (rd p 0).reg p.old0 = some (.load 1 0 8) ∧
    (rd p 0).reg p.old1 = some (.load 1 8 8) ∧
    (rd p 0).reg p.old2 = some (.load 1 16 8) ∧
    (rd p 0).reg p.shift = some (.bin .add .W64 (.reg p.shift) (.lit 1)) := by
  cases p <;> decide +kernel

private theorem prepare₁ (p : Pass) :
    (rd p 1).reg .X0 = some (.reg .X20) ∧ (rd p 1).reg .X1 = some (.reg .X22) ∧
    (rd p 1).reg .X21 = some (.reg .X0) := by cases p <;> decide +kernel

private theorem prepare₂ (p : Pass) :
    (rd p 2).reg .X0 = some (.reg .X20) ∧ (rd p 2).reg .X1 = some (.reg .X26) ∧
    (rd p 2).reg .X22 = some (.reg .X0) := by cases p <;> decide +kernel

private def Pass.keeps (p : Pass) (i : Fin 3) : List XReg :=
  [p.ptr] ++ (match i.val with
    | 0 => [.X22]
    | 1 => [.X20, .X22, .X26, .X28, p.shift, p.old0, p.old1, p.old2]
    | _ => [.X21, .X26, .X28, p.shift, p.old0, p.old1, p.old2]) ++
    (match p with
      | .first => []
      | .second => [.X29])

private theorem call_keeps (p : Pass) (i : Fin 3) :
    (p.keeps i).all (fun r ↦ (p.start.reg r).isSome && (rd p i).reg r == p.start.reg r && calleeSaved r) = true := by
  revert i; cases p <;> decide +kernel

private theorem shl_one {n : Nat} (hn : n < 64) :
    UInt64.ofBitVec (BinOp.apply .lslv .W64 (1#64) (BitVec.ofNat 64 n)) =
      (1 : UInt64) <<< n.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  simp only [BinOp.apply, low_W64, ext_W64, UInt64.toBitVec_shiftLeft]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt hn]

private theorem scaled_bit (scale : EW) {n : Nat} (hn : n < 64) :
    EW.scale ((1 : UInt64) <<< n.toUInt64) scale = scale * EW.ofNat (2 ^ n) := by
  rw [← ofK_shift_eq_ofNat hn]
  have hz (x : UInt64) : kmul x 0 = 0 := by
    rw [kmul, show LeanVM.Parameters.K.ofLane 0 = 0 from rfl, mul_zero]
    rfl
  cases scale
  simp [EW.scale, EW.ofK, HMul.hMul, Mul.mul, EW.mul, kmul_comm, hz]

private theorem update_weights {d d' : DataMem} {a : BitVec 64} {row : Array EW}
    {win : Window} {j : Nat} {scale : EW}
    (hs : row.size = 1600) (hj : firstBit win + j < 1600)
    (h : ElemsAt d a ((addPrefix row win j scale).getD · 0) 1600)
    (hwrite : EWAt d' (a + BitVec.ofNat 64 (24 * (firstBit win + j)))
      ((addPrefix row win j scale).getD (firstBit win + j) 0 + scale * EW.ofNat (2 ^ (win.toBit + j))))
    (hchange : SameOutside d d' (InRange (a + BitVec.ofNat 64 (24 * (firstBit win + j))) 24)) :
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
  ptr : (st.regs.getXReg p.ptr).toBitVec = wtsA m0 + BitVec.ofNat 64 (24 * (firstBit win + j))
  stop : WordAt st.dmem (fbA m0 + 96#64)
    (UInt64.ofBitVec (wtsA m0 + BitVec.ofNat 64 (24 * (firstBit win + win.len))))
  shift : (st.regs.getXReg p.shift).toBitVec = BitVec.ofNat 64 (win.toBit + j)
  one : p = .second → st.regs.X13.toBitVec = 1#64
  lo : st.regs.getXReg p.lo = scale.c0
  hi : st.regs.X22 = scale.c1
  last : st.regs.getXReg p.last = scale.c2
  holdLo : j ≠ 0 → st.regs.X28 = scale.c0
  holdHi : j ≠ 0 ∨ p = .second → st.regs.X29 = scale.c1
  holdLast : j ≠ 0 → st.regs.X26 = scale.c2
  locals : NativeRustcVm.Layout.Same origin.dmem st.dmem (fbA m0 + 64#64) 32
  weights : ElemsAt st.dmem (wtsA m0) ((addPrefix row win j scale).getD · 0) 1600

private abbrev bitEnv (m st : MachineData) (a : BitVec 64) :=
  Env.ofMachine st [(fbA m, 1344), (a, 24)]

variable [Host] {inst segment output : Array EW} {m0 : MachineData} {k : Nat}

private theorem kmul_start (p : Pass) (i : Fin 3) (hp : Placed code k)
    (hpre : FirstClaimPre inst segment output m0) (hkmul : KmulSpec)
    {a : BitVec 64} {st : MachineState} (hb : Body m0 st.data)
    (hwf : (bitEnv m0 st.data a).WF) (hm : Match (bitEnv m0 st.data a) p.start st.data)
    (hpc : st.pc = Host.addrOf (k + p.callOff i))
    {G : MachineState → Prop}
    (next : ∀ (u v : MachineState), Match (bitEnv m0 st.data a) (rd p i) u.data →
      v.pc = Host.addrOf (k + afterCall p i) → Body m0 v.data → KmulPost u.data v.data →
      SameOutside st.data.dmem v.data.dmem (InRange (stackBelow st.data kmulStack) kmulStack) →
      (∀ r ∈ p.keeps i, v.data.regs.getXReg r = st.data.regs.getXReg r) →
      (∀ r, calleeSaved r = true → ∀ e, (rd p i).reg r = some e →
        (v.data.regs.getXReg r).toBitVec = e.eval (bitEnv m0 st.data a)) →
      Eventually (step1 Host.exe) G v) : Eventually (step1 Host.exe) G st := by
  refine exec_at ((call_in p i).trans hp.1 (call_nonempty p i)) (call_run p i) hwf hpc hm fun u hu hpu ↦ ?_
  have hbu := hb.of_block hm hu hwf rfl all_slots (call_keep_sp p i)
  have hdm : u.data.dmem = st.data.dmem := hu.dmem_eq hwf (call_no_write p i)
  refine call_then hpu hkmul (hbu.stackOk hpre.1 (by decide) (by decide)) fun v hpv hv ↦ ?_
  have hbv := hbu.call hpre.1 (n := kmulStack) (by decide) slots_le' (wsOff hpre) hv.2.1
    (fun _ hh ↦ Or.inl hh) hv.2.2
  have hsp : u.data.regs.SP.toBitVec = st.data.regs.SP.toBitVec := hbu.sp.trans hb.sp.symm
  refine next u v hu (by simpa only [Nat.add_assoc, call_next] using hpv) hbv hv ?_ ?_ ?_
  · simpa only [hdm, stackBelow, hsp] using hv.2.1
  · intro r hr
    have h := List.all_eq_true.mp (call_keeps p i) r hr
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h.1.1
    rw [hv.2.2.1 r h.2, Match.reg_eq hm hu he (h.1.2.trans he)]
  · intro r hr e he
    rw [hv.2.2.1 r hr]
    exact hu.regs r e he

omit [Host] in
private theorem offset_eq {b : BitVec 64} {n i j : Nat} (hi : n + i ≤ 1600) (hj : n + j ≤ 1600) :
    (b + BitVec.ofNat 64 (24 * (n + i)) == b + BitVec.ofNat 64 (24 * (n + j))) =
      decide (i = j) := by
  have h₁ : 24 * (n + i) < 2 ^ 64 := by omega
  have h₂ : 24 * (n + j) < 2 ^ 64 := by omega
  rw [Bool.eq_iff_iff, beq_iff_eq, BitVec.add_right_inj, ← BitVec.toNat_inj, decide_eq_true_eq,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂]
  omega

private theorem bit_step (p : Pass) (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    (hkmul : KmulSpec) {origin : MachineData} {row : Array EW} {win : Window} {scale : EW}
    (hs : row.size = 1600) (hend : firstBit win + win.len ≤ 1600) (hshift : win.toBit + win.len ≤ 64)
    {j : Nat} (hj : j < win.len) {s : MachineState} (hpc : s.pc = Host.addrOf (k + p.head))
    (h : BitInv p m0 origin row win scale j s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + if j + 1 = win.len then p.exit else p.head) ∧
      BitInv p m0 origin row win scale (j + 1) s'.data) s := by
  let a := wtsA m0 + BitVec.ofNat 64 (24 * (firstBit win + j))
  let z := win.toBit + j
  let b := (1 : UInt64) <<< z.toUInt64
  let stop := wtsA m0 + BitVec.ofNat 64 (24 * (firstBit win + win.len))
  have hw : (⟨wtsA m0, weightsBytes⟩ : Region) ∈ wsOf m0 := by simp
  have hok := Areas.ok (pre_areas hpre) (Or.inl hw)
  have hidx : firstBit win + j < 1600 := by omega
  have hf := frame_word_ok hpre
  have hwsub : 24 * (firstBit win + j) + 24 ≤ weightsBytes := by unfold weightsBytes; omega
  obtain ⟨hm, hn⟩ := sub_ok hok hwsub
  have hap : Apart (fbA m0) 1344 a 24 := by
    have h := (Areas.apart_stack (pre_areas hpre) hw).symm
    have e : stackBelow m0 firstClaimStack + BitVec.ofNat 64 (firstClaimStack - 1344) = fbA m0 := by
      rw [stack_eq]; unfold stackBelow fbA; bv_omega
    rw [← e]
    exact Apart.sub h (noWrap_stackBelow hpre.1) hok.2 (by decide) hwsub (by decide) (by decide)
  have hmatch : ∀ {d : MachineData}, Body m0 d → (d.regs.getXReg p.ptr).toBitVec = a →
      (bitEnv m0 d a).WF ∧ Match (bitEnv m0 d a) p.start d := by
    intro d hb hx
    refine ⟨Env.wf_of ⟨⟨Mapped.kept' hf.1 hb.kept, hf.2⟩, ⟨Mapped.kept' hm hb.kept, hn⟩, trivial⟩
      (List.Pairwise.cons (by simp only [List.mem_singleton, forall_eq]; exact hap)
        (List.pairwise_singleton _ _)), ?_⟩
    exact match_ofMachine
      ⟨rfl, fun _ ↦ frame_aligned hpre.1 (F := 1344) (by decide) rfl, rfl, nofun, trivial⟩
      (by rw [hb.sp]; simp [Sym.eval]) ⟨by
        change (d.regs.getXReg p.ptr).toBitVec = a + 0#64
        rwa [BitVec.add_zero], trivial⟩ trivial trivial trivial
  let old := (addPrefix row win j scale).getD (firstBit win + j) 0
  obtain ⟨wf0, m0'⟩ := hmatch h.body h.ptr
  obtain ⟨a0, amask, a1, alo, alast, o0, o1, o2, ash⟩ := prepare₀ p
  obtain ⟨b0, b1, bacc⟩ := prepare₁ p
  obtain ⟨c0, c1, cacc⟩ := prepare₂ p
  have hload := load_ew (env := bitEnv m0 s.data a) (r := 1) (o := 0)
    (by change EWAt _ (a + 0#64) old; rw [BitVec.add_zero]; exact h.weights _ hidx)
  have maskEval : (Sym.bin .lslv .W64 p.bit (.reg p.shift)).eval (bitEnv m0 s.data a) = b.toBitVec := by
    have hbit : p.bit.eval (bitEnv m0 s.data a) = 1#64 := by
      cases p
      · rfl
      · exact h.one rfl
    change _ = ((1 : UInt64) <<< z.toUInt64).toBitVec
    rw [← shl_one (show z < 64 by omega), UInt64.toBitVec_ofBitVec]
    change BinOp.apply .lslv .W64 (p.bit.eval _) (s.data.regs.getXReg p.shift).toBitVec = _
    rw [hbit, h.shift]
  refine kmul_start p 0 hp hpre hkmul h.body wf0 m0' hpc fun u v mu pv bv kv mv sv rv ↦ ?_
  have m0val : u.data.regs.X0 = b := UInt64.toBitVec_inj.mp ((mu.regs _ _ a0).trans maskEval)
  have l0val : u.data.regs.X1 = scale.c0 :=
    UInt64.toBitVec_inj.mp ((mu.regs _ _ a1).trans (congrArg UInt64.toBitVec h.lo))
  have v0 : v.data.regs.X0 = kmul b scale.c0 := by rw [kv.1, m0val, l0val]
  have vMask : v.data.regs.X20 = b :=
    UInt64.toBitVec_inj.mp ((rv .X20 rfl _ amask).trans maskEval)
  have vLo : v.data.regs.X28 = scale.c0 :=
    UInt64.toBitVec_inj.mp ((rv .X28 rfl _ alo).trans (congrArg UInt64.toBitVec h.lo))
  have vLast : v.data.regs.X26 = scale.c2 :=
    UInt64.toBitVec_inj.mp ((rv .X26 rfl _ alast).trans (congrArg UInt64.toBitVec h.last))
  have vHi : v.data.regs.X22 = scale.c1 := (sv .X22 (by cases p <;> simp [Pass.keeps])).trans h.hi
  have vOld0 : (v.data.regs.getXReg p.old0).toBitVec = old.c0.toBitVec :=
    (rv _ (by cases p <;> rfl) _ o0).trans hload.1
  have vOld1 : (v.data.regs.getXReg p.old1).toBitVec = old.c1.toBitVec :=
    (rv _ (by cases p <;> rfl) _ o1).trans hload.2.1
  have vOld2 : (v.data.regs.getXReg p.old2).toBitVec = old.c2.toBitVec :=
    (rv _ (by cases p <;> rfl) _ o2).trans hload.2.2
  have vShift : (v.data.regs.getXReg p.shift).toBitVec = BitVec.ofNat 64 (z + 1) := by
    rw [rv _ (by cases p <;> rfl) _ ash]
    sym_simp
    rw [Env.ofMachine_regs, h.shift, ← BitVec.ofNat_add]
  have vptr : (v.data.regs.getXReg p.ptr).toBitVec = a := by
    exact (congrArg UInt64.toBitVec (sv _ (by cases p <;> simp [Pass.keeps]))).trans h.ptr
  obtain ⟨wfv, mmv⟩ := hmatch bv vptr
  refine kmul_start p 1 hp hpre hkmul bv wfv mmv (by cases p <;> exact pv)
    fun u' w mu' pw bw kw mw sw rw' ↦ ?_
  have w1 : w.data.regs.X0 = kmul b scale.c1 := by
    have f0 : u'.data.regs.X0 = b := UInt64.toBitVec_inj.mp ((mu'.regs _ _ b0).trans (congrArg UInt64.toBitVec vMask))
    have f1 : u'.data.regs.X1 = scale.c1 := UInt64.toBitVec_inj.mp ((mu'.regs _ _ b1).trans (congrArg UInt64.toBitVec vHi))
    rw [kw.1, f0, f1]
  have wAcc : w.data.regs.X21 = kmul b scale.c0 :=
    UInt64.toBitVec_inj.mp ((rw' .X21 rfl _ bacc).trans (congrArg UInt64.toBitVec v0))
  have wptr : (w.data.regs.getXReg p.ptr).toBitVec = a :=
    (congrArg UInt64.toBitVec (sw _ (by cases p <;> simp [Pass.keeps]))).trans vptr
  have stack_eq_of (d : MachineData) (hd : Body m0 d) :
      stackBelow d kmulStack = stackBelow s.data kmulStack := by
    unfold stackBelow
    rw [hd.sp, h.body.sp]
  have sameW : SameOutside s.data.dmem w.data.dmem (InRange (stackBelow s.data kmulStack) kmulStack) :=
    fun q hq ↦ (by rw [mw q (by rwa [stack_eq_of _ bv]), mv q hq])
  have wLast : w.data.regs.X26 = scale.c2 := (sw .X26 (by cases p <;> simp [Pass.keeps])).trans vLast
  obtain ⟨wfw, mmw⟩ := hmatch bw wptr
  refine kmul_start p 2 hp hpre hkmul bw wfw mmw (by cases p <;> exact pw)
    fun u'' x mu'' px bx kx mx sx rx ↦ ?_
  have x0 : x.data.regs.X0 = kmul b scale.c2 := by
    have f0 : u''.data.regs.X0 = b := UInt64.toBitVec_inj.mp ((mu''.regs _ _ c0).trans
      (congrArg UInt64.toBitVec ((sw .X20 (by cases p <;> simp [Pass.keeps])).trans vMask)))
    have f1 : u''.data.regs.X1 = scale.c2 := UInt64.toBitVec_inj.mp ((mu''.regs _ _ c1).trans (congrArg UInt64.toBitVec wLast))
    rw [kx.1, f0, f1]
  have xAcc0 : x.data.regs.X21 = kmul b scale.c0 := (sx .X21 (by cases p <;> simp [Pass.keeps])).trans wAcc
  have xAcc1 : x.data.regs.X22 = kmul b scale.c1 :=
    UInt64.toBitVec_inj.mp ((rx .X22 rfl _ cacc).trans (congrArg UInt64.toBitVec w1))
  have xLo : x.data.regs.X28 = scale.c0 :=
    (sx .X28 (by cases p <;> simp [Pass.keeps])).trans ((sw .X28 (by cases p <;> simp [Pass.keeps])).trans vLo)
  have xLast : x.data.regs.X26 = scale.c2 := (sx .X26 (by cases p <;> simp [Pass.keeps])).trans wLast
  have xNext : x.data.regs.getXReg p.last = scale.c2 := by
    cases p
    · exact UInt64.toBitVec_inj.mp ((rx .X20 rfl (.reg .X26) (by decide)).trans
        (congrArg UInt64.toBitVec wLast))
    · exact xLast
  have xHi : x.data.regs.X29 = scale.c1 := by
    cases p
    · exact UInt64.toBitVec_inj.mp ((rx .X29 rfl (.reg .X22) (by decide)).trans
        (congrArg UInt64.toBitVec ((sw .X22 (by simp [Pass.keeps])).trans vHi)))
    · exact (sx .X29 (by simp [Pass.keeps])).trans ((sw .X29 (by simp [Pass.keeps])).trans
        ((sv .X29 (by simp [Pass.keeps])).trans (h.holdHi (.inr rfl))))
  have xptr : (x.data.regs.getXReg p.ptr).toBitVec = a :=
    (congrArg UInt64.toBitVec (sx _ (by cases p <;> simp [Pass.keeps]))).trans wptr
  have xOld0 : (x.data.regs.getXReg p.old0).toBitVec = old.c0.toBitVec := by
    rw [sx _ (by cases p <;> simp [Pass.keeps]), sw _ (by cases p <;> simp [Pass.keeps])]
    exact vOld0
  have xOld1 : (x.data.regs.getXReg p.old1).toBitVec = old.c1.toBitVec := by
    rw [sx _ (by cases p <;> simp [Pass.keeps]), sw _ (by cases p <;> simp [Pass.keeps])]
    exact vOld1
  have xOld2 : (x.data.regs.getXReg p.old2).toBitVec = old.c2.toBitVec := by
    rw [sx _ (by cases p <;> simp [Pass.keeps]), sw _ (by cases p <;> simp [Pass.keeps])]
    exact vOld2
  have xShift : (x.data.regs.getXReg p.shift).toBitVec = BitVec.ofNat 64 (z + 1) := by
    rw [sx _ (by cases p <;> simp [Pass.keeps]), sw _ (by cases p <;> simp [Pass.keeps])]
    exact vShift
  have sameX : SameOutside s.data.dmem x.data.dmem (InRange (stackBelow s.data kmulStack) kmulStack) :=
    fun q hq ↦ (by rw [mx q (by rwa [stack_eq_of _ bw]), sameW q hq])
  have xStop : WordAt x.data.dmem (fbA m0 + 96#64) (UInt64.ofBitVec stop) :=
    local_keep hpre h.body h.stop (by rw [NativeRustcVm.length_wordBytes]; decide) (n := kmulStack) (by decide) sameX
      (fun _ hh ↦ Or.inl hh)
  obtain ⟨wfx, mmx⟩ := hmatch bx xptr
  refine exec_at ((write_in p).trans hp.1 (by cases p <;> decide)) (write_run p) wfx
    (by cases p <;> exact px) mmx fun y my py ↦ .done _ ?_
  have hwrites : ∀ q, Written (bitEnv m0 x.data a) (wr p) q → InRange a 24 q :=
    fun _ ↦ Written.inRange_le (r := 1) rfl hn (by decide) (by cases p <;> decide)
  have hy : SameOutside x.data.dmem y.data.dmem (InRange a 24) :=
    fun q hq ↦ my.sameOutside wfx q (fun hh ↦ hq (hwrites q hh))
  have within : ∀ q, InRange a 24 q → NativeRustcVm.InAny (wsOf m0) q :=
    fun q hq ↦ ⟨_, hw, inRange_mono hq hwsub⟩
  have by' := bx.write hpre.1 (by decide) slots_le' (wsOff hpre) mmx my wfx rfl all_slots
    (by cases p <;> decide) fun q hq ↦ within q (hwrites q hq)
  have hnew := KeccakGkr.Match.ewAt_write my (r := 1) (o := 0) rfl (by decide)
    (fun i hi ↦ (write_words p i hi).1) (fun i hi ↦ (write_words p i hi).2.1)
    (fun i hi ↦ (write_words p i hi).2.2)
  rw [addr_add_zero] at hnew
  have hval : EWAt y.data.dmem a (old + scale * EW.ofNat (2 ^ z)) := by
    rw [← scaled_bit scale (show z < 64 by omega)]
    convert hnew using 1
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, xOld0, xOld1, xOld2]
    change _ = (⟨UInt64.ofBitVec (x.data.regs.X21.toBitVec ^^^ old.c0.toBitVec),
      UInt64.ofBitVec (x.data.regs.X22.toBitVec ^^^ old.c1.toBitVec),
      UInt64.ofBitVec (x.data.regs.X0.toBitVec ^^^ old.c2.toBitVec)⟩ : EW)
    simp only [← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec, xAcc0, xAcc1, x0]
    cases old
    cases scale
    simp [b, EW.scale, HAdd.hAdd, Add.add, EW.add, UInt64.xor_comm]
  have hweights := ws_keep_call hpre h.body hw (n := kmulStack) (N := 1600) (by decide)
    (show 24 * 1600 ≤ weightsBytes by decide) h.weights sameX
  have keepWord {o : Nat} {v : UInt64} (hword : WordAt s.data.dmem (fbA m0 + BitVec.ofNat 64 o) v)
      (ho : o + 8 ≤ 1344) : WordAt y.data.dmem (fbA m0 + BitVec.ofNat 64 o) v :=
    local_keep hpre bx (local_keep hpre h.body hword (by rwa [NativeRustcVm.length_wordBytes]) (n := kmulStack) (by decide) sameX
      (fun _ hh ↦ Or.inl hh)) (by rwa [NativeRustcVm.length_wordBytes]) (n := 0) (by decide) hy (fun q hq ↦ Or.inr (within q hq))
  have ha := (h.args.keep hpre h.body (n := kmulStack) (o := 0) (k := 0) (by decide) (by decide)
    (by decide) sameX (fun _ hh ↦ .inl hh)).keep hpre bx (n := 0) (o := 0) (k := 0)
    (by decide) (by decide) (by decide) hy (fun q hq ↦ Or.inr (Or.inl (within q hq)))
  have localsX := local_same hpre h.body (o := 64) (n := 32) (o' := 0) (n' := 0) (s := kmulStack)
    (by decide) (by decide) (by decide) (by decide) sameX (fun _ hh ↦ .inl hh)
  have localsY := local_same hpre bx (o := 64) (n := 32) (o' := 0) (n' := 0) (s := 0)
    (by decide) (by decide) (by decide) (by decide) hy (fun q hh ↦ Or.inr (Or.inl (within q hh)))
  have stopEval : (bitEnv m0 x.data a).load 0 96 8 = stop :=
    (load_word xStop).trans (UInt64.toBitVec_ofBitVec _)
  have hnext : a + 24#64 = wtsA m0 + BitVec.ofNat 64 (24 * (firstBit win + (j + 1))) := by
    dsimp only [a]
    rw [addr_add_add, show 24 * (firstBit win + j) + 24 = 24 * (firstBit win + (j + 1)) by omega]
  have hdone : (a + 24#64 == stop) = decide (j + 1 = win.len) := by
    rw [hnext]
    exact offset_eq (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt hj) _) hend) hend
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64] at py
  change y.pc = (if !(a + 24#64 == (bitEnv m0 x.data a).load 0 96 8) then Labels.label p.back
    else Host.addrOf (k + p.store + p.storeBlock.length)) at py
  rw [stopEval, hdone, Nat.add_assoc, write_next] at py
  refine ⟨?_, by', ha, ?_, keepWord h.stop (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun q hq ↦ (localsY q hq).trans ((localsX q hq).trans (h.locals q hq)),
    update_weights hs hidx hweights hval hy⟩
  · by_cases hf : j + 1 = win.len
    · simpa [hf] using py
    · simp only [hf, decide_false, Bool.not_false, ↓reduceIte] at py ⊢
      refine py.trans ?_
      cases p
      · exact hp.label (j := b7Offset) label_6_at
      · exact hp.label (j := b15Offset) label_11_at
  · exact (my.regs _ (.ptr 1 24) (by cases p <;> decide)).trans hnext
  · exact (my.regs _ (.reg p.shift) (by cases p <;> decide)).trans xShift
  · intro e
    subst p
    exact my.regs .X13 (.lit 1) (by decide)
  · exact UInt64.toBitVec_inj.mp ((my.regs _ (.reg .X28) (by cases p <;> decide)).trans
      (congrArg UInt64.toBitVec xLo))
  · exact UInt64.toBitVec_inj.mp ((my.regs .X22 (.reg .X29) (by cases p <;> decide)).trans
      (congrArg UInt64.toBitVec xHi))
  · exact UInt64.toBitVec_inj.mp ((my.regs _ (.reg p.last) (by cases p <;> decide)).trans
      (congrArg UInt64.toBitVec xNext))
  · intro _
    exact UInt64.toBitVec_inj.mp ((my.regs .X28 (.reg .X28) (by cases p <;> decide)).trans
      (congrArg UInt64.toBitVec xLo))
  · intro _
    exact UInt64.toBitVec_inj.mp ((my.regs .X29 (.reg .X29) (by cases p <;> decide)).trans
      (congrArg UInt64.toBitVec xHi))
  · intro _
    exact UInt64.toBitVec_inj.mp ((my.regs .X26 (.reg .X26) (by cases p <;> decide)).trans
      (congrArg UInt64.toBitVec xLast))

/-- A nonempty window's bit loop performs exactly its `windowPrefix` update. -/
theorem bit_loop (p : Pass) (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    (hkmul : KmulSpec) {origin : MachineData} {row : Array EW} {win : Window} {scale : EW}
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
    exact (bit_step p hp hpre hkmul hs hend hshift hlt (by simpa [Nat.ne_of_lt hlt] using hpc) hI).bind
      fun _ ⟨hpc', hn⟩ ↦ ih (j + 1) (by omega) (by omega) hpc' hn

end

end NativeRustcVmArm.KeccakGkr.FirstClaim
