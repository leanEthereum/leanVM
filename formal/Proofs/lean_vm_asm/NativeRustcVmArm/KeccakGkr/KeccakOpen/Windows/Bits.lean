module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows.Frame
public meta import Bridge.NativeRustcVmArm.Code.Vm.KeccakOpen

/-! Each input window updates the committed slice row, scaling its cubic factor by a base-field bit. -/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open NativeRustcVmArm.Vm.KeccakOpen NativeVm.Math.Keccak LeanVM.Protocol.Verifier
open NativeRustcVm (Region EWAt WordAt addr_add_add addr_add_zero)
open NativeRustcVm.KeccakGkr (off)

@[expose] public section

inductive Pass where | first | second

def Pass.callBlock : Pass → Fin 3 → List Directive
  | .first, i => [b23, b24, b25][i.val]
  | .second, i => [b30, b31, b32][i.val]

def Pass.callOff : Pass → Fin 3 → Nat
  | .first, i => [b23Offset, b24Offset, b25Offset][i.val]
  | .second, i => [b30Offset, b31Offset, b32Offset][i.val]

def Pass.storeBlock : Pass → List Directive | .first => b26 | .second => b33
def Pass.head (p : Pass) : Nat := p.callOff 0
def Pass.store : Pass → Nat | .first => b26Offset | .second => b33Offset
def Pass.exit : Pass → Nat | .first => b27Offset | .second => b34Offset
def Pass.back : Pass → Label | .first => ".LKeccakOpen_13" | .second => ".LKeccakOpen_16"
def Pass.ptr : Pass → XReg | .first => .X21 | .second => .X20
def Pass.shift : Pass → XReg := fun _ ↦ .X19
def Pass.bit : Pass → Sym | .first => .lit 1 | .second => .reg .X24
def Pass.mask : Pass → XReg | .first => .X24 | .second => .X25
def Pass.old0 : Pass → XReg | .first => .X23 | .second => .X21
def Pass.old1 : Pass → XReg | .first => .X22 | .second => .X28
def Pass.old2 : Pass → XReg | .first => .X20 | .second => .X23
def Pass.res0 : Pass → XReg | .first => .X25 | .second => .X27
def Pass.res1 : Pass → XReg | .first => .X27 | .second => .X24
/-- The factor's low limb: in `x28` for the first window, spilled to `sp + 120` for the second. -/
def Pass.c0 : Pass → Sym | .first => .reg .X28 | .second => .load 0 120 8
/-- The registers a pass keeps besides the pointer and the factor's two high limbs: the first
window's low limb, the second window's output pointer. -/
def Pass.extra : Pass → List XReg | .first => [.X28] | .second => [.X22]

private def bstate (p : Pass) : SState := init [(448, true), (24, false)] (.ptr 0 0) [(p.ptr, .ptr 1 0)]

end

set_option Elab.async false

sym_block bit23 := exec b23 (bstate .first)
sym_block bit24 := exec b24 (bstate .first)
sym_block bit25 := exec b25 (bstate .first)
sym_block bit26 := exec b26 (bstate .first)
sym_block bit30 := exec b30 (bstate .second)
sym_block bit31 := exec b31 (bstate .second)
sym_block bit32 := exec b32 (bstate .second)
sym_block bit33 := exec b33 (bstate .second)

public section

private abbrev rd (p : Pass) (i : Fin 3) := after (p.callBlock i) (bstate p)
private abbrev wr (p : Pass) := after p.storeBlock (bstate p)

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private theorem call_run (p : Pass) (i : Fin 3) : exec (p.callBlock i) (bstate p) =
    some (rd p i, .call NativeRustcVmArm.Vm.Kmul.entryLabel) := by
  cases p <;> rcases fin3_cases i with rfl | rfl | rfl
  · exact bit23
  · exact bit24
  · exact bit25
  · exact bit30
  · exact bit31
  · exact bit32

private theorem write_run (p : Pass) : exec p.storeBlock (bstate p) =
    some (wr p, .cond (.not (.cmp .eq .W64 (.ptr 1 24) (.load 0 144 8))) p.back) := by
  cases p; exact bit26; exact bit33

private theorem call_in (p : Pass) (i : Fin 3) : (p.callBlock i).IsInfixAt code (p.callOff i) := by
  cases p <;> rcases fin3_cases i with rfl | rfl | rfl
  · exact b23_in_code
  · exact b24_in_code
  · exact b25_in_code
  · exact b30_in_code
  · exact b31_in_code
  · exact b32_in_code

private theorem write_in (p : Pass) : p.storeBlock.IsInfixAt code p.store := by
  cases p; exact b26_in_code; exact b33_in_code

private def afterCall (p : Pass) (i : Fin 3) : Nat :=
  if h : i.val + 1 < 3 then p.callOff ⟨i.val + 1, h⟩ else p.store

private theorem call_next (p : Pass) (i : Fin 3) : p.callOff i + (p.callBlock i).length = afterCall p i := by
  cases p <;> rcases fin3_cases i with rfl | rfl | rfl <;> native_decide

private theorem write_next (p : Pass) : p.store + p.storeBlock.length = p.exit := by cases p <;> native_decide

private theorem call_nonempty (p : Pass) (i : Fin 3) : p.callBlock i ≠ [] := by
  revert i; cases p <;> native_decide

private theorem call_no_write (p : Pass) (i : Fin 3) : (rd p i).mem = [] := by
  revert i; cases p <;> native_decide

private theorem call_keep_sp (p : Pass) (i : Fin 3) : keepsAll (bstate p) (rd p i) [] = true := by
  revert i; cases p <;> native_decide

private theorem write_words (p : Pass) : ∀ i < 8,
    findWrite 1 (0 + i) (wr p).mem = some (.bin .eor .W64 (.reg p.res0) (.reg p.old0), i) ∧
    findWrite 1 (8 + i) (wr p).mem = some (.bin .eor .W64 (.reg p.res1) (.reg p.old1), i) ∧
    findWrite 1 (16 + i) (wr p).mem = some (.bin .eor .W64 (.reg .X0) (.reg p.old2), i) := by
  cases p <;> native_decide

private theorem prepare₀ (p : Pass) :
    (rd p 0).reg .X0 = some (.bin .lslv .W64 p.bit (.reg p.shift)) ∧
    (rd p 0).reg p.mask = some (.bin .lslv .W64 p.bit (.reg p.shift)) ∧
    (rd p 0).reg .X1 = some p.c0 ∧
    (rd p 0).reg p.old0 = some (.load 1 0 8) ∧ (rd p 0).reg p.old1 = some (.load 1 8 8) ∧
    (rd p 0).reg p.old2 = some (.load 1 16 8) ∧
    (rd p 0).reg p.shift = some (.bin .add .W64 (.reg p.shift) (.lit 1)) := by
  cases p <;> native_decide

private theorem prepare₁ (p : Pass) :
    (rd p 1).reg .X0 = some (.reg p.mask) ∧ (rd p 1).reg .X1 = some (.reg .X29) ∧
    (rd p 1).reg p.res0 = some (.reg .X0) := by cases p <;> native_decide

private theorem prepare₂ (p : Pass) :
    (rd p 2).reg .X0 = some (.reg p.mask) ∧ (rd p 2).reg .X1 = some (.reg .X26) ∧
    (rd p 2).reg p.res1 = some (.reg .X0) := by cases p <;> native_decide

private def Pass.keeps (p : Pass) (i : Fin 3) : List XReg :=
  [p.ptr, .X26, .X29] ++ p.extra ++
    (if i.val = 0 then [] else [p.shift, p.old0, p.old1, p.old2]) ++
    (if i.val = 1 then [p.mask] else []) ++ (if i.val = 2 then [p.res0] else [])

private theorem call_keeps (p : Pass) (i : Fin 3) :
    (p.keeps i).all (fun r ↦ ((bstate p).reg r).isSome && (rd p i).reg r == (bstate p).reg r && calleeSaved r) = true := by
  revert i; cases p <;> native_decide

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

abbrev bitPrefix (row : Array EW) (win : Window) (j : Nat) (factor : EW) : Array EW :=
  windowPrefix row win.fromBit win.toBit j factor

private theorem update_row {d d' : DataMem} {m : MachineData} {row : Array EW}
    {win : Window} {j : Nat} {factor : EW}
    (hs : row.size = 64) (hj : win.fromBit + j < 64)
    (h : NativeRustcVm.EWsAt d (comRowA m) (bitPrefix row win j factor).toList)
    (hwrite : EWAt d' (cell m (win.fromBit + j))
      ((bitPrefix row win j factor).getD (win.fromBit + j) 0 + factor * EW.ofNat (2 ^ (win.toBit + j))))
    (hchange : SameOutside d d' (InRange (cell m (win.fromBit + j)) 24)) :
    NativeRustcVm.EWsAt d' (comRowA m) (bitPrefix row win (j + 1) factor).toList := by
  have hsize := (windowPrefix_size row win.fromBit win.toBit j factor).trans hs
  have hsize' := (windowPrefix_size row win.fromBit win.toBit (j + 1) factor).trans hs
  refine ElemsAt.ewsAt ?_
  intro i hi
  rw [Array.length_toList, hsize'] at hi
  have hi' : i < (bitPrefix row win (j + 1) factor).size := by rwa [hsize']
  dsimp only
  have hl : (bitPrefix row win (j + 1) factor).toList.getD i 0 = (bitPrefix row win (j + 1) factor).getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa only [Array.length_toList] using hi'),
      Option.getD_some, Array.getElem_toList, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hi', Option.getD_some]
  rw [hl]
  rw [show bitPrefix row win (j + 1) factor = (bitPrefix row win j factor).modify (win.fromBit + j)
      (· + factor * EW.ofNat (2 ^ (win.toBit + j))) from windowPrefix_succ ..]
  by_cases he : i = win.fromBit + j
  · subst i
    simpa [Array.getD_eq_getD_getElem?, Array.getElem_modify_self, show win.fromBit + j <
      (bitPrefix row win j factor).size by rw [hsize]; exact hj] using hwrite
  · have hget : ((bitPrefix row win j factor).modify (win.fromBit + j)
        (· + factor * EW.ofNat (2 ^ (win.toBit + j)))).getD i 0 =
          (bitPrefix row win j factor).getD i 0 := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Ne.symm he]
    rw [hget]
    refine NativeRustcVm.BytesAt.of_sameOutside
      (ewsAt_getD h (by rwa [hsize])) hchange fun l hl hbad ↦ ?_
    rw [NativeRustcVm.length_ewBytes] at hl
    rw [addr_add_add] at hbad
    exact not_inRange_off (by omega) (by omega) (by omega) hbad

structure BitInv (p : Pass) (m : MachineData) (row : Array EW) (win : Window)
    (factor : EW) (j : Nat) (st : MachineData) : Prop where
  body : Body m st
  ptr : (st.regs.getXReg p.ptr).toBitVec = cell m (win.fromBit + j)
  stop : WordAt st.dmem (loc m 144) (UInt64.ofBitVec (cell m (win.fromBit + win.len)))
  shift : (st.regs.getXReg p.shift).toBitVec = BitVec.ofNat 64 (win.toBit + j)
  one : j ≠ 0 ∨ p = .second → st.regs.X24.toBitVec = 1#64
  c0r : p = .first → st.regs.X28 = factor.c0
  c0m : p = .second → WordAt st.dmem (loc m 120) factor.c0
  c1 : st.regs.X29 = factor.c1
  c2 : st.regs.X26 = factor.c2
  x22 : p = .second → st.regs.X22.toBitVec = oA m
  row : NativeRustcVm.EWsAt st.dmem (comRowA m) (bitPrefix row win j factor).toList

private abbrev benv (m st : MachineData) (a : BitVec 64) :=
  Env.ofMachine st [(fbA m, 448), (a, 24)]

variable [Host] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {m : MachineData} {k : Nat}

private theorem kstart (p : Pass) (i : Fin 3) (hp : Placed code k)
    (h : KeccakOpenPre a s inst first claim iw m) (hkmul : KmulSpec)
    {b : BitVec 64} {st : MachineState} (hb : Body m st.data)
    (hwf : (benv m st.data b).WF) (hm : Match (benv m st.data b) (bstate p) st.data)
    (hpc : st.pc = Host.addrOf (k + p.callOff i))
    {G : MachineState → Prop}
    (next : ∀ (u v : MachineState), Match (benv m st.data b) (rd p i) u.data →
      v.pc = Host.addrOf (k + afterCall p i) → Body m v.data → KmulPost u.data v.data →
      Kept st.data.dmem v.data.dmem →
      SameOutside st.data.dmem v.data.dmem (InRange (mulBase m) ewMulStack) →
      (∀ r ∈ p.keeps i, v.data.regs.getXReg r = st.data.regs.getXReg r) →
      (∀ r, calleeSaved r = true → ∀ e, (rd p i).reg r = some e →
        (v.data.regs.getXReg r).toBitVec = e.eval (benv m st.data b)) →
      Eventually (step1 Host.exe) G v) : Eventually (step1 Host.exe) G st := by
  refine exec_at ((call_in p i).trans hp.1 (call_nonempty p i)) (call_run p i) hwf hpc hm fun u hu hpu ↦ ?_
  have hbu := hb.of_block hm hu hwf rfl all_slots (call_keep_sp p i)
  have hdm : u.data.dmem = st.data.dmem := hu.dmem_eq hwf (call_no_write p i)
  refine call_then hpu hkmul (hbu.stackOk h.1 (by native_decide) (by native_decide)) fun v hpv hv ↦ ?_
  have hbv := hbu.call h.1 (n := kmulStack) (by native_decide) (fun p hh ↦ (slots_le p hh).2)
    (wsOff_of_areas (pre_areas h) h.1) hv.2.1 (fun _ hh ↦ Or.inl hh) hv.2.2
  have hf : stackBelow u.data kmulStack = mulBase m + BitVec.ofNat 64 (ewMulStack - kmulStack) := by
    unfold stackBelow mulBase
    rw [hbu.sp]
    change fbA m - BitVec.ofNat 64 kmulStack = _
    have h₀ : BitVec.ofNat 64 kmulStack = 112#64 := rfl
    have h₁ : BitVec.ofNat 64 ewMulStack = 592#64 := rfl
    have h₂ : BitVec.ofNat 64 (ewMulStack - kmulStack) = 480#64 := rfl
    rw [h₀, h₁, h₂]
    bv_omega
  refine next u v hu (by simpa only [Nat.add_assoc, call_next] using hpv) hbv hv ?_ ?_ ?_ ?_
  · rw [← hdm]; exact hv.2.2.2.2
  · rw [← hdm]
    exact NativeRustcVm.SameOutside.mono hv.2.1 (fun q hh ↦
      inRange_mono (hf ▸ hh) (by native_decide))
  · intro r hr
    have h := List.all_eq_true.mp (call_keeps p i) r hr
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h.1.1
    rw [hv.2.2.1 r h.2, Match.reg_eq hm hu he (h.1.2.trans he)]
  · intro r hr e he
    rw [hv.2.2.1 r hr]
    exact hu.regs r e he


omit [Host] in
private theorem offset_eq {b : BitVec 64} {n i j : Nat} (hi : n + i ≤ 64) (hj : n + j ≤ 64) :
    (b + BitVec.ofNat 64 (24 * (n + i)) == b + BitVec.ofNat 64 (24 * (n + j))) =
      decide (i = j) := by
  have h₁ : 24 * (n + i) < 2 ^ 64 := by omega
  have h₂ : 24 * (n + j) < 2 ^ 64 := by omega
  rw [Bool.eq_iff_iff, beq_iff_eq, BitVec.add_right_inj, ← BitVec.toNat_inj, decide_eq_true_eq,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂]
  omega

private theorem bit_step (p : Pass) (hp : Placed code k) (hpre : KeccakOpenPre a s inst first claim iw m)
    (hkmul : KmulSpec) {row : Array EW} {win : Window} {factor : EW}
    (hs : row.size = 64) (hend : win.fromBit + win.len ≤ 64) (hshift : win.toBit + win.len ≤ 64)
    {j : Nat} (hj : j < win.len) {st : MachineState} (hpc : st.pc = Host.addrOf (k + p.head))
    (h : BitInv p m row win factor j st.data) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Host.addrOf (k + if j + 1 = win.len then p.exit else p.head) ∧
      BitInv p m row win factor (j + 1) st'.data ∧
      Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (BitWrites m)) st := by
  let a' := cell m (win.fromBit + j)
  let z := win.toBit + j
  let b := (1 : UInt64) <<< z.toUInt64
  let stop := cell m (win.fromBit + win.len)
  have hidx : win.fromBit + j < 64 := by omega
  have hk := cell_ok hpre hidx
  have hf := frame_ok hpre.1 frame_le
  have hfull := (Areas.ok (pre_areas hpre) (.inl mem_rows)).2
  have hap : Apart (fbA m) 448 a' 24 := by
    have h := (Areas.apart_stack (pre_areas hpre) (mem_rows (m0 := m))).symm
    have e : stackBelow m keccakOpenStack + BitVec.ofNat 64 (keccakOpenStack - 448) = fbA m := by
      unfold stackBelow fbA
      rw [show keccakOpenStack = 2768 from rfl]
      bv_omega
    have ea : a' = off (inRowA m) (1536 + 24 * (win.fromBit + j)) := by
      change off (comRowA m) (24 * (win.fromBit + j)) = _
      rw [← comRow_split]
      exact addr_add_add (inRowA m) 1536 (24 * (win.fromBit + j))
    rw [← e, ea]
    exact Apart.sub (o := keccakOpenStack - 448) (n := 448)
      (o' := 1536 + 24 * (win.fromBit + j)) (n' := 24) h (noWrap_stackBelow hpre.1) hfull
      (by native_decide) (show 1536 + 24 * (win.fromBit + j) + 24 ≤ 3072 by omega) (by native_decide) (by native_decide)
  have hmatch : ∀ {d : MachineData}, Body m d → (d.regs.getXReg p.ptr).toBitVec = a' →
      (benv m d a').WF ∧ Match (benv m d a') (bstate p) d := by
    intro d hb hx
    refine ⟨Env.wf_of ⟨⟨Mapped.kept' hf.1 hb.kept, hf.2.1⟩, ⟨Mapped.kept' hk.1 hb.kept, hk.2⟩, trivial⟩
      (List.Pairwise.cons (by simp only [List.mem_singleton, forall_eq]; exact hap)
        (List.pairwise_singleton _ _)), ?_⟩
    exact match_ofMachine
      ⟨rfl, fun _ ↦ frame_aligned hpre.1 (F := 448) (by native_decide) rfl, rfl, nofun, trivial⟩
      (by rw [hb.sp]; simp [Sym.eval]) ⟨by
        change (d.regs.getXReg p.ptr).toBitVec = a' + 0#64
        rwa [BitVec.add_zero], trivial⟩ trivial trivial trivial
  let old := (bitPrefix row win j factor).getD (win.fromBit + j) 0
  obtain ⟨wf0, m0'⟩ := hmatch h.body h.ptr
  obtain ⟨a0, amask, a1, o0, o1, o2, ash⟩ := prepare₀ p
  obtain ⟨b0, b1, bacc⟩ := prepare₁ p
  obtain ⟨c0, c1, cacc⟩ := prepare₂ p
  have hsize : (bitPrefix row win j factor).size = 64 := (windowPrefix_size ..).trans hs
  have hidx' : win.fromBit + j < (bitPrefix row win j factor).size := by rw [hsize]; exact hidx
  have hew : EWAt st.data.dmem a' old :=
    ewsAt_getD (a := comRowA m) (xs := bitPrefix row win j factor) h.row hidx'
  have hload := load_ew (env := benv m st.data a') (r := 1) (o := 0)
    (by change EWAt _ (a' + 0#64) old; rw [BitVec.add_zero]; exact hew)
  have maskEval : (Sym.bin .lslv .W64 p.bit (.reg p.shift)).eval (benv m st.data a') = b.toBitVec := by
    have hbit : p.bit.eval (benv m st.data a') = 1#64 := by
      cases p
      · rfl
      · exact h.one (.inr rfl)
    change _ = ((1 : UInt64) <<< z.toUInt64).toBitVec
    rw [← shl_one (show z < 64 by omega), UInt64.toBitVec_ofBitVec]
    change BinOp.apply .lslv .W64 (p.bit.eval _) (st.data.regs.getXReg p.shift).toBitVec = _
    rw [hbit, h.shift]
  refine kstart p 0 hp hpre hkmul h.body wf0 m0' hpc fun u v mu pv bv kv vk mv sv rv ↦ ?_
  have m0val : u.data.regs.X0 = b := UInt64.toBitVec_inj.mp ((mu.regs _ _ a0).trans maskEval)
  have l0val : u.data.regs.X1 = factor.c0 := by
    refine UInt64.toBitVec_inj.mp ((mu.regs _ _ a1).trans ?_)
    cases p
    · exact congrArg UInt64.toBitVec (h.c0r rfl)
    · exact load_word (env := benv m st.data a') (r := 0) (off := 120) (h.c0m rfl)
  have v0 : v.data.regs.X0 = kmul b factor.c0 := by rw [kv.1, m0val, l0val]
  have vMask : v.data.regs.getXReg p.mask = b :=
    UInt64.toBitVec_inj.mp ((rv _ (by cases p <;> rfl) _ amask).trans maskEval)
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
  have vptr : (v.data.regs.getXReg p.ptr).toBitVec = a' :=
    (congrArg UInt64.toBitVec (sv _ (by cases p <;> simp [Pass.keeps]))).trans h.ptr
  obtain ⟨wfv, mmv⟩ := hmatch bv vptr
  refine kstart p 1 hp hpre hkmul bv wfv mmv (by cases p <;> exact pv)
    fun u' w mu' pw bw kw wk mw sw rw' ↦ ?_
  have w1 : w.data.regs.X0 = kmul b factor.c1 := by
    have f0 : u'.data.regs.X0 = b := UInt64.toBitVec_inj.mp ((mu'.regs _ _ b0).trans (congrArg UInt64.toBitVec vMask))
    have f1 : u'.data.regs.X1 = factor.c1 := UInt64.toBitVec_inj.mp ((mu'.regs _ _ b1).trans
      (congrArg UInt64.toBitVec ((sv .X29 (by cases p <;> simp [Pass.keeps])).trans h.c1)))
    rw [kw.1, f0, f1]
  have wAcc : w.data.regs.getXReg p.res0 = kmul b factor.c0 :=
    UInt64.toBitVec_inj.mp ((rw' _ (by cases p <;> rfl) _ bacc).trans (congrArg UInt64.toBitVec v0))
  have wptr : (w.data.regs.getXReg p.ptr).toBitVec = a' :=
    (congrArg UInt64.toBitVec (sw _ (by cases p <;> simp [Pass.keeps]))).trans vptr
  obtain ⟨wfw, mmw⟩ := hmatch bw wptr
  refine kstart p 2 hp hpre hkmul bw wfw mmw (by cases p <;> exact pw)
    fun u'' x mu'' px bx kx xk mx sx rx ↦ ?_
  have x0 : x.data.regs.X0 = kmul b factor.c2 := by
    have f0 : u''.data.regs.X0 = b := UInt64.toBitVec_inj.mp ((mu''.regs _ _ c0).trans
      (congrArg UInt64.toBitVec ((sw _ (by cases p <;> simp [Pass.keeps])).trans vMask)))
    have f1 : u''.data.regs.X1 = factor.c2 := UInt64.toBitVec_inj.mp ((mu''.regs _ _ c1).trans
      (congrArg UInt64.toBitVec ((sw .X26 (by cases p <;> simp [Pass.keeps])).trans
        ((sv .X26 (by cases p <;> simp [Pass.keeps])).trans h.c2))))
    rw [kx.1, f0, f1]
  have xAcc0 : x.data.regs.getXReg p.res0 = kmul b factor.c0 :=
    (sx _ (by cases p <;> simp [Pass.keeps])).trans wAcc
  have xAcc1 : x.data.regs.getXReg p.res1 = kmul b factor.c1 :=
    UInt64.toBitVec_inj.mp ((rx _ (by cases p <;> rfl) _ cacc).trans (congrArg UInt64.toBitVec w1))
  have xptr : (x.data.regs.getXReg p.ptr).toBitVec = a' :=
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
  have sameX : SameOutside st.data.dmem x.data.dmem (InRange (mulBase m) ewMulStack) :=
    fun q hq ↦ (mx q hq).trans ((mw q hq).trans (mv q hq))
  have bitX : SameOutside st.data.dmem x.data.dmem (BitWrites m) :=
    NativeRustcVm.SameOutside.mono sameX (fun _ hh ↦ .inl hh)
  have xStop := word_keep_bits hpre (o := 144) (by native_decide) h.stop bitX
  obtain ⟨wfx, mmx⟩ := hmatch bx xptr
  refine exec_at ((write_in p).trans hp.1 (by cases p <;> native_decide)) (write_run p) wfx
    (by cases p <;> exact px) mmx fun y my py ↦ .done _ ?_
  have hwrites : ∀ q, Written (benv m x.data a') (wr p) q → InRange a' 24 q :=
    fun _ ↦ Written.inRange_le (r := 1) rfl hk.2 (show 24 ≤ 24 by native_decide) (by cases p <;> native_decide)
  have hy : SameOutside x.data.dmem y.data.dmem (InRange a' 24) :=
    fun q hq ↦ my.sameOutside wfx q (fun hh ↦ hq (hwrites q hh))
  have hwithin : ∀ q, InRange a' 24 q → InRange (comRowA m) 1536 q :=
    fun _ hh ↦ inRange_mono hh (by omega)
  have hwins : ∀ q, InRange a' 24 q → NativeRustcVm.InAny (wsOf m) q := by
    intro q hq
    have hr : InRange (off (inRowA m) 1536) 1536 q := by rw [comRow_split]; exact hwithin q hq
    exact ⟨_, mem_rows, inRange_mono hr (show 1536 + 1536 ≤ 3072 by native_decide)⟩
  have by' := bx.write hpre.1 frame_le (fun p hh ↦ (slots_le p hh).2) (wsOff_of_areas (pre_areas hpre) hpre.1)
    mmx my wfx rfl all_slots (by cases p <;> native_decide) fun q hq ↦ hwins q (hwrites q hq)
  have hnew := KeccakGkr.Match.ewAt_write my (r := 1) (o := 0) rfl (by native_decide)
    (fun i hi ↦ (write_words p i hi).1) (fun i hi ↦ (write_words p i hi).2.1)
    (fun i hi ↦ (write_words p i hi).2.2)
  rw [addr_add_zero] at hnew
  have hval : EWAt y.data.dmem a' (old + factor * EW.ofNat (2 ^ z)) := by
    rw [← scaled_bit factor (show z < 64 by omega)]
    convert hnew using 1
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, xOld0, xOld1, xOld2,
      ← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec, xAcc0, xAcc1, show x.data.regs.getXReg .X0 = _ from x0]
    cases old
    cases factor
    simp [b, EW.scale, HAdd.hAdd, Add.add, EW.add, UInt64.xor_comm]
  have hrow := row_keep_call hpre hsize h.row h.body (by
    unfold stackBelow
    rw [h.body.sp]
    exact sameX)
  have bitY : SameOutside x.data.dmem y.data.dmem (BitWrites m) :=
    NativeRustcVm.SameOutside.mono hy (fun q hh ↦ Or.inr (hwithin q hh))
  have hnext : a' + 24#64 = cell m (win.fromBit + (j + 1)) := by
    change comRowA m + BitVec.ofNat 64 (24 * (win.fromBit + j)) + 24#64 = _
    rw [addr_add_add, show 24 * (win.fromBit + j) + 24 = 24 * (win.fromBit + (j + 1)) by omega]
  have hdone : (a' + 24#64 == stop) = decide (j + 1 = win.len) := by
    rw [hnext]
    exact offset_eq (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt hj) _) hend) hend
  have loadStop : (benv m x.data a').load 0 144 8 = stop :=
    (load_word xStop).trans (UInt64.toBitVec_ofBitVec _)
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64] at py
  change y.pc = (if !(a' + 24#64 == (benv m x.data a').load 0 144 8) then Labels.label p.back
    else Host.addrOf (k + p.store + p.storeBlock.length)) at py
  rw [loadStop, hdone, Nat.add_assoc, write_next] at py
  have keep {r : XReg} (hr : r ∈ [.X26, .X29] ++ p.extra) :
      (y.data.regs.getXReg r).toBitVec = (st.data.regs.getXReg r).toBitVec := by
    have e : ∀ r ∈ [.X26, .X29] ++ p.extra, (wr p).reg r = some (.reg r) := by
      cases p <;> native_decide
    rw [my.regs r _ (e r hr)]
    have hs : ∀ i : Fin 3, r ∈ p.keeps i := by
      intro i
      cases p <;> simp only [Pass.extra, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hr <;> rcases hr with rfl | rfl | rfl <;> simp [Pass.keeps, Pass.extra]
    exact congrArg UInt64.toBitVec ((sx r (hs 2)).trans ((sw r (hs 1)).trans (sv r (hs 0))))
  have yone : y.data.regs.X24.toBitVec = 1#64 := by
    cases p
    · exact (my.regs .X24 (.reg .X24) (by native_decide)).trans (rx .X24 rfl (.lit 1) (by native_decide))
    · exact my.regs .X24 (.lit 1) (by native_decide)
  refine ⟨?_, ⟨by', (my.regs _ (.ptr 1 24) (by cases p <;> native_decide)).trans hnext,
    word_keep_bits hpre (by native_decide) xStop bitY,
    (my.regs _ (.reg p.shift) (by cases p <;> native_decide)).trans xShift,
    fun _ ↦ yone,
    fun e ↦ by
      subst e
      exact UInt64.toBitVec_inj.mp ((keep (r := .X28) (by simp [Pass.extra])).trans
        (congrArg UInt64.toBitVec (h.c0r rfl))),
    fun e ↦ word_keep_bits hpre (by native_decide) (h.c0m e) (fun q hq ↦ (bitY q hq).trans (bitX q hq)),
    UInt64.toBitVec_inj.mp ((keep (r := .X29) (by simp)).trans (congrArg UInt64.toBitVec h.c1)),
    UInt64.toBitVec_inj.mp ((keep (r := .X26) (by simp)).trans (congrArg UInt64.toBitVec h.c2)),
    fun e ↦ by subst e; exact (keep (r := .X22) (by simp [Pass.extra])).trans (h.x22 rfl),
    update_row hs hidx hrow hval hy⟩, fun q hq ↦ my.kept wfx q (xk q (wk q (vk q hq))),
    fun q hq ↦ (bitY q hq).trans (bitX q hq)⟩
  by_cases hf : j + 1 = win.len
  · simpa [hf] using py
  · simp only [hf, decide_false, Bool.not_false, ↓reduceIte] at py ⊢
    refine py.trans ?_
    cases p
    · exact hp.label (j := b23Offset) label_13_at
    · exact hp.label (j := b30Offset) label_16_at

/-- Execute the bit loop, keeping all other data away from its row and callee stack. -/
theorem bit_loop (p : Pass) (hp : Placed code k) (hpre : KeccakOpenPre a s inst first claim iw m)
    (hkmul : KmulSpec) {row : Array EW} {win : Window} {factor : EW}
    (hs : row.size = 64) (hend : win.fromBit + win.len ≤ 64) (hshift : win.toBit + win.len ≤ 64) :
    ∀ j ≤ win.len, ∀ {st : MachineState},
    st.pc = Host.addrOf (k + if j = win.len then p.exit else p.head) →
    BitInv p m row win factor j st.data →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + p.exit) ∧
      BitInv p m row win factor win.len st'.data ∧ Kept st.data.dmem st'.data.dmem ∧
      SameOutside st.data.dmem st'.data.dmem (BitWrites m)) st := by
  intro j hj
  induction h : win.len - j generalizing j with
  | zero =>
    have he : j = win.len := by omega
    subst j
    intro st hpc hI
    exact .done _ ⟨by simpa using hpc, hI, fun _ hh ↦ hh, fun _ _ ↦ rfl⟩
  | succ n ih =>
    intro st hpc hI
    have hlt : j < win.len := by omega
    refine (bit_step p hp hpre hkmul hs hend hshift hlt (by simpa [Nat.ne_of_lt hlt] using hpc) hI).bind
      fun _ ⟨hpc', hn, hk₁, hw₁⟩ ↦
      (ih (j + 1) (by omega) (by omega) hpc' hn).bind fun _ ⟨hpc'', hI', hk₂, hw₂⟩ ↦
        .done _ ⟨hpc'', hI', fun q hh ↦ hk₂ q (hk₁ q hh), fun q hh ↦ (hw₂ q hh).trans (hw₁ q hh)⟩

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows
