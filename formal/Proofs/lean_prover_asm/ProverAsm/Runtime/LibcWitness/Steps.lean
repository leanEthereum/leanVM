module

public import ProverAsm.Runtime.LibcWitness.Confine
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverAsm.Runtime.LibcWitness.Common
import all Kraken.Mem

/-!
# One instruction of the witness's code, exactly

For each instruction form that `Once::call` and the allocating job use, one lemma: a step whose accesses are confined to a
footprint, to one exact state (`lea_step`, `movi_step`, `store_step`, `store32_step`, `load_step`, `call_step`, `callr_step`,
`retq_step`). `put` is the memory after an 8-byte store, `put4` after a 4-byte one.
-/

@[expose] public section

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

theorem get?_storeInt_in {d : DataMem} {a p : BitVec 64} {n : Nat} (v : Int) (hn : n ≤ 2 ^ 64)
    (h : (p - a).toNat < n) : (Mem.storeInt d a n v).get? p = (Int.toBytes n v)[(p - a).toNat]? := by
  unfold Mem.storeInt
  rw [NativeRustcX64.Sym.get?_storeBytes _ _ _ _ (by rw [Int.toBytes_length]; exact hn), Int.toBytes_length]
  exact ite_eq_left h

theorem loadInt_congr {d d' : DataMem} {q : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (q + BitVec.ofNat 64 i) = d.get? (q + BitVec.ofNat 64 i)) :
    Mem.loadInt d' q n = Mem.loadInt d q n := by
  unfold Mem.loadInt Mem.loadBytes
  congr 2
  exact List.map_congr_left fun i hi ↦ h i (List.mem_range.mp hi)

theorem loadInt_mapped {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) : ∃ i, Mem.loadInt d a n = some i := by
  refine ⟨_, NativeRustcX64.Sym.loadInt_of_get? d a n (fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi ↦ ?_⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h i hi)
  rw [hb]
  rfl

theorem retOf_congr {m m' : MachineData} (hr : rspOf m' = rspOf m)
    (h : ∀ q, InRange (rspOf m) 8 q → m'.dmem.get? q = m.dmem.get? q) : retOf m' = retOf m := by
  unfold retOf
  rw [hr, loadInt_congr (d := m.dmem) fun i hi ↦ h _ (inRange_ofNat hi (by decide))]

section
variable {Rd Wr : BitVec 64 → Prop} {post : MachineState → Prop} {s : MachineData} {k : Nat}

theorem step1In_at [Host] {i : Instr} (hd : Host.prog[k]? = some (.instr i))
    (h : AllIn Rd Wr post (i.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' ↦ .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' ↦ .done ⟨s', a⟩))) :
    step1In Host.exe Rd Wr ⟨s, Host.addrOf k⟩ post := by
  have hsucc := Host.addrOf_succ hd
  have hz : 0 < Host.layout.size k := by
    unfold Kraken.Layout.size
    rw [hd]
    exact Host.layout.instrSize_pos k
  unfold step1In Executable.step
  dsimp only
  rw [show Host.exe = Host.prog.toExecutable from rfl,
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
      (Host.directivesAtAddress_addrOf hd hz)]
  simp only [Directives.interp, hsucc] at h ⊢
  exact h

/-- An access of 8 bytes that does not wrap around. -/
theorem allIn_read {a : BitVec 64} {ok : Unit → Effects} (hw : NoWrap a 8) (hr : ∀ q, InRange a 8 q → Rd q)
    (h : AllIn Rd Wr post (ok ())) :
    AllIn Rd Wr post (Kraken.require_access Kraken.Effects.require_read_access a (UInt64.ofNat 8) ok) := by
  unfold NoWrap at hw
  have h8 : (UInt64.ofNat 8).toNat = 8 := by decide
  have hs : UInt64.size = 2 ^ 64 := rfl
  unfold Kraken.require_access
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true (by simp only [Fin.val_castSucc, BitVec.val_toFin, h8, hs]; exact hw))]
  refine ⟨fun q h1 h2 ↦ hr q ?_, h⟩
  simp only [Fin.val_castSucc, BitVec.val_toFin, h8] at h1 h2
  unfold InRange
  rw [BitVec.toNat_sub]
  have := q.isLt
  have := a.isLt
  omega

theorem allIn_write {a : BitVec 64} {ok : Unit → Effects} (hw : NoWrap a 8) (hr : ∀ q, InRange a 8 q → Wr q)
    (h : AllIn Rd Wr post (ok ())) :
    AllIn Rd Wr post (Kraken.require_access Kraken.Effects.require_write_access a (UInt64.ofNat 8) ok) := by
  unfold NoWrap at hw
  have h8 : (UInt64.ofNat 8).toNat = 8 := by decide
  have hs : UInt64.size = 2 ^ 64 := rfl
  unfold Kraken.require_access
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true (by simp only [Fin.val_castSucc, BitVec.val_toFin, h8, hs]; exact hw))]
  refine ⟨fun q h1 h2 ↦ hr q ?_, h⟩
  simp only [Fin.val_castSucc, BitVec.val_toFin, h8] at h1 h2
  unfold InRange
  rw [BitVec.toNat_sub]
  have := q.isLt
  have := a.isLt
  omega

/-- An access of 4 bytes that does not wrap around. -/
theorem allIn_read4 {a : BitVec 64} {ok : Unit → Effects} (hw : NoWrap a 4) (hr : ∀ q, InRange a 4 q → Rd q)
    (h : AllIn Rd Wr post (ok ())) :
    AllIn Rd Wr post (Kraken.require_access Kraken.Effects.require_read_access a (UInt64.ofNat 4) ok) := by
  unfold NoWrap at hw
  have h4 : (UInt64.ofNat 4).toNat = 4 := by decide
  have hs : UInt64.size = 2 ^ 64 := rfl
  unfold Kraken.require_access
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true (by simp only [Fin.val_castSucc, BitVec.val_toFin, h4, hs]; exact hw))]
  refine ⟨fun q h1 h2 ↦ hr q ?_, h⟩
  simp only [Fin.val_castSucc, BitVec.val_toFin, h4] at h1 h2
  unfold InRange
  rw [BitVec.toNat_sub]
  have := q.isLt
  have := a.isLt
  omega

theorem allIn_write4 {a : BitVec 64} {ok : Unit → Effects} (hw : NoWrap a 4) (hr : ∀ q, InRange a 4 q → Wr q)
    (h : AllIn Rd Wr post (ok ())) :
    AllIn Rd Wr post (Kraken.require_access Kraken.Effects.require_write_access a (UInt64.ofNat 4) ok) := by
  unfold NoWrap at hw
  have h4 : (UInt64.ofNat 4).toNat = 4 := by decide
  have hs : UInt64.size = 2 ^ 64 := rfl
  unfold Kraken.require_access
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true (by simp only [Fin.val_castSucc, BitVec.val_toFin, h4, hs]; exact hw))]
  refine ⟨fun q h1 h2 ↦ hr q ?_, h⟩
  simp only [Fin.val_castSucc, BitVec.val_toFin, h4] at h1 h2
  unfold InRange
  rw [BitVec.toNat_sub]
  have := q.isLt
  have := a.isLt
  omega

end

/-- The memory after an 8-byte store of `v` at `a`. -/
def put (d : DataMem) (a v : BitVec 64) : DataMem := Mem.storeInt d a 8 v.toInt

theorem put_out {d : DataMem} {a v p : BitVec 64} (h : ¬ InRange a 8 p) : (put d a v).get? p = d.get? p :=
  get?_storeInt_out _ (by decide) (Nat.le_of_not_lt h)

theorem put_kept (d : DataMem) (a v : BitVec 64) : Kept d (put d a v) := fun _ h ↦
  isSome_storeInt _ _ (by decide) h

theorem put_word (d : DataMem) (a v : BitVec 64) : WordAt (put d a v) a 8 v.toNat := by
  refine wordAt_of_digits (by have := v.isLt; omega) fun i hi ↦ ?_
  have e : (a + BitVec.ofNat 64 i - a).toNat = i := by bv_omega
  rw [put, get?_storeInt_in _ (by decide) (by rw [e]; exact hi), e, ← byteOf_eq]
  have := toBytes_setWidth v 8 i hi
  rwa [show v.setWidth (8 * 8) = v from BitVec.setWidth_eq _] at this

/-- The integer that an 8-byte load of the word `v` gives. -/
theorem loadInt_word {d : DataMem} {a v : BitVec 64} (h : WordAt d a 8 v.toNat) :
    ∃ i, Mem.loadInt d a 8 = some i ∧ BitVec.ofInt 64 i = v := by
  refine ⟨_, loadInt_of_get? d a 8 (fun i ↦ byteOf v (0 + i)) fun i hi ↦ ?_, ?_⟩
  · rw [Nat.zero_add, byteOf_eq]
    exact h.byte hi
  · rw [ofBytes_byteOf]
    apply BitVec.eq_of_toNat_eq
    have := v.isLt
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    rw [show ((v.toNat % 2 ^ (8 * 8) : Nat) : Int) = ((v.toNat : Nat) : Int) by omega, BitVec.ofInt_natCast,
      BitVec.toNat_ofNat]
    omega

/-- The memory after a 4-byte store of `v`'s low half at `a`. -/
def put4 (d : DataMem) (a v : BitVec 64) : DataMem := Mem.storeInt d a 4 (v.setWidth 32).toInt

theorem put4_out {d : DataMem} {a v p : BitVec 64} (h : ¬ InRange a 4 p) : (put4 d a v).get? p = d.get? p :=
  get?_storeInt_out _ (by decide) (Nat.le_of_not_lt h)

theorem put4_kept (d : DataMem) (a v : BitVec 64) : Kept d (put4 d a v) := fun _ h ↦ isSome_storeInt _ _ (by decide) h

theorem put4_word (d : DataMem) (a : BitVec 64) {v : BitVec 64} (hv : v.toNat < 2 ^ 32) : WordAt (put4 d a v) a 4 v.toNat := by
  refine wordAt_of_digits (by omega) fun i hi ↦ ?_
  have e : (a + BitVec.ofNat 64 i - a).toNat = i := by bv_omega
  rw [put4, get?_storeInt_in _ (by decide) (by rw [e]; exact hi), e, ← byteOf_eq]
  exact toBytes_setWidth v 4 i hi

/-- The return address is the word at RSP. -/
theorem retOf_word {m : MachineData} {x : BitVec 64} (h : WordAt m.dmem (rspOf m) 8 x.toNat) : retOf m = Int64.ofBitVec x := by
  obtain ⟨i, hi, hv⟩ := loadInt_word h
  have e : retOf m = Int64.ofBitVec (BitVec.ofInt 64 i) := by
    unfold retOf; rw [hi]; rfl
  rw [e, hv]

/-- An address with a base register, and no index. -/
theorem base_addr [Kraken.Labels] (regs : Reg64s) (r : Reg64) (i : Int64) (p : Std.Rco Int64) :
    operandAddr .W64 ⟨some (.reg r), none, .int64 i⟩ regs p = regs.get64 r + i.toBitVec := by
  simp [operandAddr, AddrExpr.interp, BitVec.toAddressSize, BitVec.signed, ConstExpr.interp!, BitVec.take]
  rw [BitVec.ofInt_add, BitVec.ofInt_toInt]
  exact congrArg _ BitVec.ofInt_toInt

section
variable [Host] {Rd Wr : BitVec 64 → Prop} {post : MachineState → Prop} {s : MachineData} {k : Nat}

/-- `lea e, r`. -/
theorem lea_step {r : Reg64} {e : AddrExpr} (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 (.lea (.low r .W64) e))))
    {v : BitVec 64} (hv : ∀ p, operandAddr .W64 e s.regs p = v)
    (h : post ⟨{ s with regs := s.regs.set64 r v }, Host.addrOf (k + 1)⟩) : step1In Host.exe Rd Wr ⟨s, Host.addrOf k⟩ post := by
  refine step1In_at hd ?_
  have hv' := hv ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
  simp only [operandAddr] at hv'
  simp only [Instr.interp, Kraken.X64.Operation.interp, AllIn]
  exact hv' ▸ h

/-- `mov $i, r`. -/
theorem movi_step {r : Reg64} {i : Int64}
    (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low r .W64)) (.imm (.int64 i))))))
    (h : post ⟨{ s with regs := s.regs.set64 r i.toBitVec }, Host.addrOf (k + 1)⟩) :
    step1In Host.exe Rd Wr ⟨s, Host.addrOf k⟩ post := by
  refine step1In_at hd ?_
  simp only [Instr.interp, Kraken.X64.Operation.interp, Operand.interp, MachineData.set, ConstExpr.interp!, AllIn]
  have e : BitVec.setWidth Width.W64.bits i.toBitVec = i.toBitVec := BitVec.setWidth_eq _
  first
    | exact h
    | (simp only [e]; exact h)

/-- `mov r', e`. -/
theorem store_step {r : Reg64} {e : AddrExpr}
    (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 (.mov (.mem e) (.regOrMem (.reg (.low r .W64)))))))
    {a : BitVec 64} (ha : ∀ p, operandAddr .W64 e s.regs p = a) (hm : Mapped s.dmem a 8) (hw : NoWrap a 8)
    (hr : ∀ q, InRange a 8 q → Wr q) (h : post ⟨{ s with dmem := put s.dmem a (s.regs.get64 r) }, Host.addrOf (k + 1)⟩) :
    step1In Host.exe Rd Wr ⟨s, Host.addrOf k⟩ post := by
  refine step1In_at hd ?_
  obtain ⟨i, hi⟩ := loadInt_mapped hm
  have ha' := ha ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
  simp only [operandAddr] at ha'
  simp only [Instr.interp, Kraken.X64.Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set, MachineData.store,
    ha', get_low, low_W64]
  refine allIn_write hw hr ?_
  have hi' : Mem.loadInt s.dmem a Width.W64.bytes = some i := hi
  simp only [hi', AllIn]
  exact h

/-- `movl $i, e`. -/
theorem store32_step {i : Int64} {e : AddrExpr}
    (hd : Host.prog[k]? = some (.instr (.regular .W64 .W32 (.mov (.mem e) (.imm (.int64 i))))))
    {a : BitVec 64} (ha : ∀ p, operandAddr .W64 e s.regs p = a) (hm : Mapped s.dmem a 4) (hw : NoWrap a 4)
    (hr : ∀ q, InRange a 4 q → Wr q) (h : post ⟨{ s with dmem := put4 s.dmem a i.toBitVec }, Host.addrOf (k + 1)⟩) :
    step1In Host.exe Rd Wr ⟨s, Host.addrOf k⟩ post := by
  refine step1In_at hd ?_
  obtain ⟨j, hi⟩ := loadInt_mapped hm
  have ha' := ha ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
  simp only [operandAddr] at ha'
  simp only [Instr.interp, Kraken.X64.Operation.interp, Operand.interp, ConstExpr.interp!, MachineData.set, MachineData.store, ha']
  refine allIn_write4 hw hr ?_
  have hi' : Mem.loadInt s.dmem a Width.W32.bytes = some j := hi
  simp only [hi', AllIn]
  exact h

/-- `mov r', r`. -/
theorem movr_step {r r' : Reg64}
    (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low r .W64)) (.regOrMem (.reg (.low r' .W64)))))))
    (h : post ⟨{ s with regs := s.regs.set64 r (s.regs.get64 r') }, Host.addrOf (k + 1)⟩) :
    step1In Host.exe Rd Wr ⟨s, Host.addrOf k⟩ post := by
  refine step1In_at hd ?_
  simp only [Instr.interp, Kraken.X64.Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set, AllIn, get_low, low_W64]
  exact h

/-- `mov e, r`. -/
theorem load_step {r : Reg64} {e : AddrExpr}
    (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low r .W64)) (.regOrMem (.mem e))))))
    {a v : BitVec 64} (ha : ∀ p, operandAddr .W64 e s.regs p = a) (hm : WordAt s.dmem a 8 v.toNat) (hw : NoWrap a 8)
    (hr : ∀ q, InRange a 8 q → Rd q) (h : post ⟨{ s with regs := s.regs.set64 r v }, Host.addrOf (k + 1)⟩) :
    step1In Host.exe Rd Wr ⟨s, Host.addrOf k⟩ post := by
  refine step1In_at hd ?_
  obtain ⟨i, hi, hv⟩ := loadInt_word hm
  have ha' := ha ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
  simp only [operandAddr] at ha'
  simp only [Instr.interp, Kraken.X64.Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set, MachineData.load, ha']
  refine allIn_read hw hr ?_
  have hi' : Mem.loadInt s.dmem a Width.W64.bytes = some i := hi
  simp only [hi', AllIn]
  have hv' : BitVec.ofInt Width.W64.bits i = v := hv
  exact hv' ▸ h

/-- `ret`. -/
theorem retq_step (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 .ret))) (hm : Mapped s.dmem (rspOf s) 8)
    (hw : NoWrap (rspOf s) 8) (hr : ∀ q, InRange (rspOf s) 8 q → Rd q)
    (h : post ⟨{ s with regs := s.regs.set64 .rsp (rspOf s + 8) }, retOf s⟩) :
    step1In Host.exe Rd Wr ⟨s, Host.addrOf k⟩ post := by
  refine step1In_at hd ?_
  obtain ⟨i, hi⟩ := loadInt_mapped hm
  simp only [Instr.interp, Kraken.X64.Operation.interp, MachineData.load, AllIn]
  refine allIn_read hw hr ?_
  have hi' : Mem.loadInt s.dmem (s.regs.get64 .rsp) Width.W64.bytes = some i := hi
  simp only [hi', AllIn]
  have e : retOf s = Int64.ofBitVec (BitVec.ofInt 64 i) := by
    unfold retOf; rw [hi]; rfl
  exact e ▸ h

/-- `call l`. -/
theorem call_step {l : Label}
    (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction))))))
    (hm : Mapped s.dmem (rspOf s - 8#64) 8) (hw : NoWrap (rspOf s - 8#64) 8) (hr : ∀ q, InRange (rspOf s - 8#64) 8 q → Wr q)
    (h : post ⟨{ s with regs := s.regs.set64 .rsp (rspOf s - 8#64), dmem := put s.dmem (rspOf s - 8#64) (Host.addrOf (k + 1)).toBitVec },
      Kraken.label! l⟩) :
    step1In Host.exe Rd Wr ⟨s, Host.addrOf k⟩ post := by
  refine step1In_at hd ?_
  obtain ⟨i, hi⟩ := loadInt_mapped hm
  have hb : (Width.W64.bytesv : BitVec 64) = 8#64 := by decide
  have ht : ∀ a b : Int64, Int64.ofBitVec (a + (b - a)).toBitVec = b := fun a b ↦ by
    rw [Int64.ofBitVec_toBitVec, Int64.add_comm, Int64.sub_add_cancel]
  simp only [Instr.interp, Kraken.X64.Operation.interp, RelRegOrMem.interp, ConstExpr.interp!, MachineData.store, hb, ht]
  refine allIn_write hw hr ?_
  have hi' : Mem.loadInt s.dmem (s.regs.get64 .rsp - 8#64) Width.W64.bytes = some i := hi
  simp only [hi', AllIn]
  exact h

/-- `call *r`. -/
theorem callr_step {r : Reg64}
    (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 (.call (.reg (.low r .W64))))))
    (hm : Mapped s.dmem (rspOf s - 8#64) 8) (hw : NoWrap (rspOf s - 8#64) 8) (hr : ∀ q, InRange (rspOf s - 8#64) 8 q → Wr q)
    (h : post ⟨{ s with regs := s.regs.set64 .rsp (rspOf s - 8#64), dmem := put s.dmem (rspOf s - 8#64) (Host.addrOf (k + 1)).toBitVec },
      Int64.ofBitVec (s.regs.get64 r)⟩) :
    step1In Host.exe Rd Wr ⟨s, Host.addrOf k⟩ post := by
  refine step1In_at hd ?_
  obtain ⟨i, hi⟩ := loadInt_mapped hm
  have hb : (Width.W64.bytesv : BitVec 64) = 8#64 := by decide
  simp only [Instr.interp, Kraken.X64.Operation.interp, RelRegOrMem.interp, MachineData.store, hb, get_low, low_W64]
  refine allIn_write hw hr ?_
  have hi' : Mem.loadInt s.dmem (s.regs.get64 .rsp - 8#64) Width.W64.bytes = some i := hi
  simp only [hi', AllIn]
  exact h


/-- `lock xadd r, e`: the word at `a` goes from `v` to `v + r`, and `r` gets `v`. -/
theorem xadd_step {r : Reg64} {e : AddrExpr} (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 (.lock (.xadd (.low r .W64)) e))))
    {a v : BitVec 64} (ha : ∀ p, operandAddr .W64 e s.regs p = a) (hm : WordAt s.dmem a 8 v.toNat) (hw : NoWrap a 8)
    (hr : ∀ q, InRange a 8 q → Rd q ∧ Wr q)
    (h : ∀ fl, post ⟨{ s with regs := s.regs.set64 r v, dmem := put s.dmem a (v + s.regs.get64 r), status := fl }, Host.addrOf (k + 1)⟩) :
    step1In Host.exe Rd Wr ⟨s, Host.addrOf k⟩ post := by
  refine step1In_at hd ?_
  obtain ⟨i, hi, hv⟩ := loadInt_word hm
  have ha' := ha ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
  simp only [operandAddr] at ha'
  simp only [Instr.interp, Kraken.X64.Operation.interp, MachineData.rmw, Kraken.Effects.rmw, ha']
  refine allIn_read hw (fun q hq ↦ (hr q hq).1) (allIn_write hw (fun q hq ↦ (hr q hq).2) ?_)
  have hi' : Mem.loadInt s.dmem a Width.W64.bytes = some i := hi
  have hv' : BitVec.ofInt Width.W64.bits i = v := hv
  simp only [hi', AllIn, hv', get_low, low_W64]
  exact h _

omit [Host] in
theorem sub_zero_eq {a b : BitVec 64} (h : a - b = 0#64) : a = b := by bv_omega

/-- `cmp r', r`: the zero flag says whether the two registers are equal. -/
theorem cmp_step {r r' : Reg64} (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 (.cmp (.reg (.low r .W64)) (.regOrMem (.reg (.low r' .W64)))))))
    (h : ∀ fl : StatusFlags, (fl.zf = true ↔ s.regs.get64 r = s.regs.get64 r') → post ⟨{ s with status := fl }, Host.addrOf (k + 1)⟩) :
    step1In Host.exe Rd Wr ⟨s, Host.addrOf k⟩ post := by
  refine step1In_at hd ?_
  simp only [Instr.interp, Kraken.X64.Operation.interp, Operand.interp, RegOrMem.interp, AllIn, get_low, low_W64]
  refine h _ ?_
  simp only [StatusFlags.from_result]
  constructor
  · intro hz
    exact sub_zero_eq (by simpa using hz)
  · intro hz
    simp [hz]

/-- `jne l`. -/
theorem jne_step {l : Label} (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 (.jcc .nz l))))
    (h : post ⟨s, if s.status.zf = true then Host.addrOf (k + 1) else Kraken.label! l⟩) : step1In Host.exe Rd Wr ⟨s, Host.addrOf k⟩ post := by
  refine step1In_at hd ?_
  simp only [Instr.interp, Kraken.X64.Operation.interp, AllIn]
  split
  · rename_i h1
    have h1 : (!s.status.zf) = true := h1
    rw [ite_eq_right (by simpa using h1)] at h
    exact h
  · rename_i h1
    have h1 : ¬ (!s.status.zf) = true := h1
    rw [ite_eq_left (by simpa using h1)] at h
    exact h

end

end ProverAsm.Runtime.LibcWitness

end
