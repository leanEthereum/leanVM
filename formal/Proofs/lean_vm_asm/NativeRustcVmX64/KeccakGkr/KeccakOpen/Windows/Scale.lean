module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows.Inner
public import NativeRustcVmX64.Arrays.Common

/-! Read the selected window and prepare a cubic scale and the bit-loop's end pointer. -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows

open NativeRustcX64 hiding SameOutside Apart InRange NoWrap
open NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm.Transcript hiding rowsBytes
open NativeRustcVm (Region SameOutside Apart InRange NoWrap EWAt WordAt)
open NativeVm.Model NativeVm.Math.Keccak LeanVM.Protocol.Verifier

set_option linter.concreteInstances false

@[expose] public section

abbrev wnat (n : Nat) := BitVec.ofNat 64 n
abbrev times24 (i : Sym) : Sym := .bin .mul .W64 (.bin .add .W64 i (.bin .mul .W64 i (.lit 2))) (.lit 8)
abbrev indexed24 (base i : Sym) : Sym := .bin .add .W64 base (times24 i)
abbrev emulLabel := NativeRustcVmX64.Vm.EWMul.entryLabel
abbrev WinRun [Host] (R : MachineState → Prop) (st : MachineState) := Eventually (step1 Host.exe) R st
abbrev prepOff (b : Bool) := if b then b29Offset else b22Offset

/-- The window after its field multiplication but before spilling its limbs for the inner loop. -/
structure Scaled (b : Bool) (m d : MachineData) (w : Window) (value : EW) : Prop where
  body : Body m d
  product : EWAt d.dmem (off (fbA m) 24) value
  r14 : reg d .r14 = if b then wnat w.len else cell m w.fromBit
  rbx : reg d .rbx = wnat (if b then w.toBit else w.len)
  /-- The first window's output bit, read from the table before the multiplication. -/
  r15 : b = false → reg d .r15 = wnat w.toBit
  committedPtr : frameWord m d 48 (committedA m)

end

public section

theorem times24_eval [Labels] {E : Env} {i : Sym} {n : Nat} (hi : i.eval E = wnat n) :
    (times24 i).eval E = wnat (24 * n) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hi]
  change ((wnat n + wnat n * wnat 2) * wnat 8) = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 1; omega

theorem indexed24_eval [Labels] {E : Env} {x i : Sym} {n : Nat} {p : BitVec 64}
    (hx : x.eval E = p) (hi : i.eval E = wnat n) : (indexed24 x i).eval E = off p (24 * n) := by
  change x.eval E + (times24 i).eval E = _
  rw [hx, times24_eval hi]

theorem table_word {d : MachineData} [Labels] {v j : Nat} (hd : InputWindowsAt d) (hv : v < 27)
    (hj : j < (NativeRustcVm.Data.windowWords (firstWindow v) ++ NativeRustcVm.Data.windowWords (secondWindow v)).length) :
    WordAt d.dmem (off (tableA v) (8 * j))
      (NativeRustcVm.Data.windowWords (firstWindow v) ++ NativeRustcVm.Data.windowWords (secondWindow v))[j] :=
  (table_at hd hv).getElem hj

variable [Labels] {a : Region} {s : TState} {inst rho : Array EW} {first claim : KeccakClaimW}
  {m d d' : MachineData}

/-- Use a twenty-four-byte element of an external argument as a cubic operand. -/
theorem mul_external (h : PreOk a s inst first claim rho m) (hb : BodyAt m 0 d) {r : Region}
    (hr : r.Ok m.dmem) (hap : Apart r.addr r.size (stackBelow m N) (N + 8)) {o : Nat}
    (ho : o + 24 ≤ r.size) : EWArgOk d (off r.addr o) ewMulStack := by
  have hn : r.addr.toNat + r.size ≤ 2 ^ 64 := hr.2
  have he := toNat_off (b := r.addr) (j := o) (by omega)
  have ap : Apart (off r.addr o) 24 (stackBelow m N) (N + 8) := by
    apply hap.mono _ _ (Nat.le_refl _) (Nat.le_refl _)
    · rw [he]; omega
    · rw [he]; omega
  exact NativeRustcVmX64.Arrays.ewArgOk_offStack (F := F) h.stack (by native_decide) (by native_decide)
    (by simpa only [off_zero] using hb.fr.sp) hb.fr.kept ⟨mapped_off hr.1 ho, hr.2.sub ho⟩ ap

theorem mul_local (h : PreOk a s inst first claim rho m) (hb : BodyAt m 0 d) {o : Nat}
    (h8 : 8 ≤ o) (ho : o + 24 ≤ F) : EWArgOk d (off (fbA m) o) ewMulStack :=
  NativeRustcVmX64.Arrays.ewArgOk_local h.stack (by native_decide) h8 ho
    (by simpa only [off_zero] using hb.fr.sp) hb.fr.kept

end

public section

variable [Host] {a : Region} {s : TState} {inst rho : Array EW} {first claim : KeccakClaimW} {m : MachineData}

/-- Apply the exact pointer ABI of a cubic multiplication writing into a local temporary. -/
theorem mul_into {E : Env} {next : Int64} (h : PreOk a s inst first claim rho m) (hmul : MulSpec)
    {t : MachineState} (hp : PcOk E (.call emulLabel) next t) (hb : BodyAt m 0 t.data)
    {o : Nat} (h8 : 8 ≤ o) (ho : o + 24 ≤ 400) {W : List Nat}
    (hW : o ∈ W ∧ o + 8 ∈ W ∧ o + 16 ∈ W)
    (hd : reg t.data .rdi = off (fbA m) o)
    (hL : EWArgOk t.data (reg t.data .rsi) ewMulStack) (hR : EWArgOk t.data (reg t.data .rdx) ewMulStack)
    {left right : EW} (hl : EWAt t.data.dmem (reg t.data .rsi) left) (hr : EWAt t.data.dmem (reg t.data .rdx) right) :
    WinRun (fun u ↦ u.pc = next ∧ Body m u.data ∧ EWAt u.data.dmem (off (fbA m) o) (left * right) ∧
      SameOutside t.data.dmem u.data.dmem (StackChanged m W) ∧ Saved t.data u.data) t := by
  refine call_then hp hmul ⟨hb.callStack h.stack (by native_decide), ?_, hL, hR⟩
    fun u hu hsp ⟨he, hs, hsv⟩ ↦ .done _ ?_
  · rw [hd]; exact mul_local h hb h8 (ho.trans (by native_decide))
  · rw [hd] at hs he
    rw [NativeRustcVm.ewOf_of_ewAt hl, NativeRustcVm.ewOf_of_ewAt hr] at he
    exact ⟨hu, mul_body h hb ho hsv hsp hs, he, mul_changes h hb ho hW hs, hsv⟩

end

private def prepB : Bool → List Directive | false => b22 | true => b29
private abbrev endSym (b : Bool) := indexed24 (if b then .load 0 56 8 else .reg .r14) (.reg (if b then .r14 else .rbx))

private theorem prep_cert (b : Bool) : exec (prepB b) frameS = some (after (prepB b) frameS, .fall) := by
  cases b
  · exact e22.trans (by simp only [prepB, after_eq e22])
  · exact e29.trans (by simp only [prepB, after_eq e29])

private theorem prep_ok (b : Bool) :
    let S := after (prepB b) frameS
    mid 8 S ∧ frameWrites S ∧ writesOnly S [64, 72, 80, 88] ∧
      S.reg (curReg b) = some (if b then .load 0 56 8 else .reg .r14) ∧
      S.reg (bitReg b) = some (if b then .reg .rbx else .reg .r15) ∧
      winWord S 0 88 (endSym b) ∧ winWord S 0 80 (.load 0 24 8) ∧
      winWord S 0 72 (.load 0 32 8) ∧ winWord S 0 64 (.load 0 40 8) := by
  cases b
  · dsimp only [prepB]; rw [after_eq e22]; native_decide
  · dsimp only [prepB]; rw [after_eq e29]; native_decide

variable [Host] {k : Nat} {a : Region} {s : TState} {inst rho : Array EW} {first claim : KeccakClaimW} {m : MachineData}

/-- Spill the scale and install the end pointer and first bit index. -/
public theorem prepare (hp : Placed code k) (h : PreOk a s inst first claim rho m) (b : Bool)
    {w : Window} {v : EW} (hbase : b = true → w.fromBit = 0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + prepOff b)) (hi : Scaled b m st.data w v) :
    WinRun (fun u ↦ u.pc = Host.addrOf (k + startOff b) ∧ BitSetup b m u.data w.fromBit w.len v ∧
      reg u.data (bitReg b) = wnat w.toBit ∧
      SameOutside st.data.dmem u.data.dmem (StackChanged m [64, 72, 80, 88]) ∧ Kept st.data.dmem u.data.dmem) st := by
  let E := frameEnv m st.data F [] (fun _ ↦ 0) 0
  have hwf : E.WF := frame_only_wf h.stack hi.body.fr.kept
  have hm : Match E frameS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hi.body.fr.rsp_eval, trivial⟩ trivial trivial trivial
  have hblk : (prepB b).IsInfixAt Host.prog (k + prepOff b) := by
    cases b
    · exact infix_of b22_in_code (by change b22 ≠ []; simp [b22]) hp
    · exact infix_of b29_in_code (by change b29 ≠ []; simp [b29]) hp
  refine exec_at hblk (prep_cert b) hwf nofun hpc hm fun u hu hpu ↦ .done _ ?_
  obtain ⟨hmid, hfw, hwr, h14, hbit', hstop, hlo, hhi, htop⟩ := prep_ok b
  have hb := hi.body.frameBlock h.stack hwf hu hmid hfw
  obtain ⟨q0, q1, q2⟩ := NativeRustcVm.ewAt_iff.mp hi.product
  have he0 : E.load 0 24 8 = v.c0.toBitVec := load_of_wordAt q0
  have he1 : E.load 0 32 8 = v.c1.toBitVec := by
    apply load_of_wordAt
    change WordAt st.data.dmem (off (fbA m) 32) v.c1
    rw [← off_off (fbA m) 24 8]
    exact q1
  have he2 : E.load 0 40 8 = v.c2.toBitVec := by
    apply load_of_wordAt
    change WordAt st.data.dmem (off (fbA m) 40) v.c2
    rw [← off_off (fbA m) 24 16]
    exact q2
  have endV : (endSym b).eval E = cell m (w.fromBit + w.len) := by
    cases b
    · change (indexed24 (.reg .r14) (.reg .rbx)).eval E = _
      have he := indexed24_eval (E := E) (x := .reg .r14) (i := .reg .rbx)
        (n := w.len) (p := cell m w.fromBit) hi.r14 hi.rbx
      rw [he, cell, cell, off_off, Nat.mul_add]
    · change (indexed24 (.load 0 56 8) (.reg .r14)).eval E = _
      have he := indexed24_eval (E := E) (x := .load 0 56 8) (i := .reg .r14)
        (n := w.len) (p := committedA m) (load_frame hi.committedPtr) hi.r14
      rw [he, hbase rfl, Nat.zero_add]
  have hstop' : frameWord m u.data 80 (cell m (w.fromBit + w.len)) := by
    have he := wordAt_write hu (r := 0) (o := 88) rfl (by native_decide) hstop
    rwa [endV] at he
  have hptr : reg u.data (curReg b) = cell m w.fromBit := by
    change u.data.regs.get64 (curReg b) = _
    rw [hu.regs _ _ h14]
    cases b
    · exact hi.r14
    · change E.load 0 56 8 = _
      rw [hbase rfl, cell, Nat.mul_zero, off_zero]
      exact load_frame hi.committedPtr
  have hidx : reg u.data (bitReg b) = wnat w.toBit := by
    change u.data.regs.get64 (bitReg b) = _
    rw [hu.regs _ _ hbit']
    cases b
    · exact hi.r15 rfl
    · exact hi.rbx
  have hn : prepOff b + (prepB b).length = startOff b := by cases b <;> native_decide
  exact ⟨by simpa only [PcOk, Nat.add_assoc, hn] using hpu,
    ⟨hb, hptr, hstop',
      by simpa only [Sym.eval, he0] using wordAt_write hu (r := 0) (o := 80) rfl (by native_decide) hlo,
      by simpa only [Sym.eval, he1] using wordAt_write hu (r := 0) (o := 72) rfl (by native_decide) hhi,
      by simpa only [Sym.eval, he2] using wordAt_write hu (r := 0) (o := 64) rfl (by native_decide) htop⟩,
    hidx, frame_stack_writes hwf hu hwr (by native_decide), hu.kept hwf⟩

end NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows
