module

public import NativeRustcX64.Code.Common.Memset.Names

public import NativeRustcX64.XmssVerify.Fold.Exec
public import NativeRustcX64.XmssVerify.Fold.Model

/-!
# The fold's level: the loop head (x86-64)

At the loop head `b62` at level `z` (`Run.AtFold z cur`): the children (`Run.children`) go to
`1336` (`head_children`), the node's address (`address (Run.nodeTw z)`) to `1680`
(`head_adrs`), RBX becomes `z + 1`, then `memset` zeroes hasher A (`head`, to `AtHead`). The
level's registers (`Regs`) stay through a call (`Regs.of_saved`).
-/

namespace NativeRustcX64.XmssVerifyProof.Fold

open NativeRustc NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify LeanVM.Protocol.KeccakHash
  Native.Keccak

@[expose] public section

/-- **The level's registers** after `b62` at level `z`: RBX `z + 1`, R13 the path's node `z`, R14
the leaf index, R12 hasher A, R15 hasher B, RBP `P`'s address. -/
def Regs (r : Run) (z : Nat) (m : MachineData) : Prop :=
  Run.RegIs m .rbx (BitVec.ofNat 64 (z + 1)) ∧ Run.RegIs m .r13 (r.off (3836 + 16 * z)) ∧
    Run.RegIs m .r14 r.eReg ∧ Run.RegIs m .r12 (r.off 1776) ∧ Run.RegIs m .r15 (r.off 280) ∧
    Run.RegIs m .rbp (r.off 96)

/-- **After the level's `memset`**: the current node's 16 bytes, the frame, the inputs, the
level's registers, hasher A zero, the node's address at `1680`, the children of `cur` at `1336`. -/
def AtHead (r : Run) (z : Nat) (cur : List UInt8) (m : MachineData) : Prop :=
  z < 32 ∧ cur.length = 16 ∧ r.Frame m ∧ r.Inputs m ∧ Regs r z m ∧
    BytesAt m.dmem (r.off 1776) (List.replicate 344 0) ∧
    BytesAt m.dmem (r.off 1680) (NativeRustc.Xmss.address (r.nodeTw z)) ∧
    BytesAt m.dmem (r.off 1336) (r.children cur z)

end

public section

theorem Regs.of_saved {r : Run} {z : Nat} {m m' : MachineData} (hS : Saved m m') (h : Regs r z m) :
    Regs r z m' :=
  ⟨RegIs.of_saved hS rfl h.1, RegIs.of_saved hS rfl h.2.1, RegIs.of_saved hS rfl h.2.2.1,
    RegIs.of_saved hS rfl h.2.2.2.1, RegIs.of_saved hS rfl h.2.2.2.2.1,
    RegIs.of_saved hS rfl h.2.2.2.2.2⟩

/-! ## Bytes -/

/-- A value's `n` low bytes are its little-endian bytes. -/
theorem byteOf_map_eq_leBytes (x : BitVec 64) (n : Nat) :
    (List.range n).map (byteOf x) = leBytes x.toNat n := by
  unfold leBytes
  apply List.map_congr_left
  intro t _
  rw [byteOf, pow_mul]
  rfl

/-- The level's bytes `z + 1` as a `u32`'s low three. -/
theorem lv_bytes {z : Nat} (hz : z < 32) :
    (u32Bytes (z + 1).toUInt32).take 3 = leBytes (z + 1) 2 ++ leBytes 0 1 := by
  have h1 : (z + 1).toUInt32.toNat = z + 1 := by simp; omega
  rw [u32Bytes, h1]
  simp [leBytes, List.range_succ, Nat.div_eq_of_lt (show z + 1 < 65536 by omega)]

theorem length_leBytes (x n : Nat) : (leBytes x n).length = n := by simp [leBytes]

/-! ## Arithmetic of `b62` -/

theorem shiftCount_small (w : Width) {z : Nat} (hz : z < 32) :
    shiftCount w (BitVec.ofNat 64 z) = z := by
  have : (Sym.low .W8 (BitVec.ofNat 64 z)).toNat = z := by
    simp [Sym.low, Width.bits]; omega
  have h31 : z &&& 31 = z := by
    rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have h63 : z &&& 63 = z := by
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  cases w <;> simp only [shiftCount, shiftMask, this] <;> assumption

theorem shr_and_one (n z : Nat) : (n >>> z &&& 1 = 0) ↔ n.testBit z = false := by
  rw [Nat.testBit, Nat.and_comm]
  cases h : 1 &&& n >>> z == 0 <;> simp_all

theorem two_pow_and_eq_zero (n z : Nat) : (2 ^ z &&& n = 0) ↔ n.testBit z = false := by
  constructor
  · intro h
    have := congrArg (fun v ↦ Nat.testBit v z) h
    simpa [Nat.testBit_and, Nat.testBit_two_pow_self] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : z = i
    · subst hi; simp [h]
    · simp [hi]

section
variable [Labels] {r : Run} {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {z : Nat}

theorem eval_pathSym (h : Run.RegIs m .rbx (BitVec.ofNat 64 z)) :
    pathSym.eval (r.env m vars ret) = r.off (3836 + 16 * z) := by
  have h' : m.regs.get64 .rbx = BitVec.ofNat 64 z := h
  simp only [pathSym, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h', Run.off]
  show r.base + BitVec.ofInt 64 3836 + _ = _
  apply BitVec.eq_of_toNat_eq
  have hb : r.base.toNat < 2 ^ 64 := r.base.isLt
  simp [BitVec.toNat_add, BitVec.toNat_mul]
  omega

theorem eval_z1 (h : Run.RegIs m .rbx (BitVec.ofNat 64 z)) :
    z1S.eval (r.env m vars ret) = BitVec.ofNat 64 (z + 1) := by
  have h' : m.regs.get64 .rbx = BitVec.ofNat 64 z := h
  simp only [z1S, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h']
  rw [BitVec.ofNat_add]

theorem eval_idx (hz : z < 32) (h : Run.RegIs m .rbx (BitVec.ofNat 64 z)) :
    (idxS.eval (r.env m vars ret)).toNat = 16 * z := by
  have h' : m.regs.get64 .rbx = BitVec.ofNat 64 z := h
  simp only [idxS, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h']
  simp [BitVec.toNat_mul]
  omega

/-- The bit test: bit `z` of the leaf index is `0`. -/
theorem eval_bitC (hz : z < 32) (h : Run.RegIs m .rbx (BitVec.ofNat 64 z))
    (h14 : Run.RegIs m .r14 r.eReg) :
    bitC.eval (r.env m vars ret) = decide (r.e.toNat >>> z &&& 1 = 0) := by
  have h' : m.regs.get64 .rbx = BitVec.ofNat 64 z := h
  have h14' : m.regs.get64 .r14 = BitVec.ofNat 64 r.e.toNat := h14
  simp only [bitC, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
    Env.ofMachine_regs, h', h14', shiftCount_small _ hz]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  have hx := r.e.toNat_lt
  have hz2 : 2 ^ z < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hz
  simp only [ext, Sym.low, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.zero_mod, show Width.W32.bits = 32 from rfl]
  have a1 : 2 ^ z % 2 ^ 64 = 2 ^ z := Nat.mod_eq_of_lt (by omega)
  have a2 : 2 ^ z % 2 ^ 32 = 2 ^ z := Nat.mod_eq_of_lt hz2
  have b1 : r.e.toNat % 2 ^ 64 = r.e.toNat := Nat.mod_eq_of_lt (by omega)
  have b2 : r.e.toNat % 2 ^ 32 = r.e.toNat := Nat.mod_eq_of_lt hx
  have c : (2 ^ z &&& r.e.toNat) < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.and_le_left hz2
  have c1 : (2 ^ z &&& r.e.toNat) % 2 ^ 64 = 2 ^ z &&& r.e.toNat := Nat.mod_eq_of_lt (by omega)
  have c2 : (2 ^ z &&& r.e.toNat) % 2 ^ 32 = 2 ^ z &&& r.e.toNat := Nat.mod_eq_of_lt c
  rw [Nat.one_shiftLeft, a1, a2, b1, b2, c1, c2, shr_and_one, two_pow_and_eq_zero]

/-- The address's index: `e >> (z + 1)`. -/
theorem eval_adrLo (hz : z < 32) (h : Run.RegIs m .rbx (BitVec.ofNat 64 z))
    (h14 : Run.RegIs m .r14 r.eReg) :
    (adrLoS.eval (r.env m vars ret)).toNat = r.e.toNat >>> (z + 1) := by
  have h' : m.regs.get64 .rbx = BitVec.ofNat 64 z := h
  have h14' : m.regs.get64 .r14 = BitVec.ofNat 64 r.e.toNat := h14
  have hx := r.e.toNat_lt
  simp only [adrLoS, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h', h14',
    shiftCount_small _ hz, shiftCount_small _ (show 1 < 32 by decide)]
  simp [ext, Sym.low, Width.bits, BitVec.toNat_ushiftRight, Nat.shiftRight_add]
  have h1 : r.e.toNat >>> z < 4294967296 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]

/-- The address's level, low 16 bits: `z + 1`. -/
theorem eval_adrLv (hz : z < 32) (h : Run.RegIs m .rbx (BitVec.ofNat 64 z)) :
    (adrLvS.eval (r.env m vars ret)).toNat = z + 1 := by
  have h' : m.regs.get64 .rbx = BitVec.ofNat 64 z := h
  simp only [adrLvS, z1S, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64,
    Env.ofMachine_regs, h']
  simp [ext, Sym.low, Width.bits]
  omega

/-- The address's level, third byte: `0`. -/
theorem eval_adrHi (hz : z < 32) (h : Run.RegIs m .rbx (BitVec.ofNat 64 z)) :
    (adrHiS.eval (r.env m vars ret)).toNat = 0 := by
  have h' : m.regs.get64 .rbx = BitVec.ofNat 64 z := h
  simp only [adrHiS, z1S, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64,
    Env.ofMachine_regs, h', shiftCount_small _ (show 16 < 32 by decide)]
  simp [ext, Sym.low, Width.bits, BitVec.toNat_ushiftRight]
  rw [show (z + 1) % 4294967296 % 18446744073709551616 = z + 1 by omega,
    Nat.shiftRight_eq_div_pow]
  omega

/-- **8 bytes loaded** from the frame: the bytes. -/
theorem bytes_load8 {o : Nat} {bs : List UInt8} (h : BytesAt m.dmem (r.off o) bs)
    (hl : bs.length = 8) : (List.range 8).map (byteOf ((r.env m vars ret).load 0 o 8)) = bs := by
  rw [Env.load_of_bytesAt hl h]
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [Hasher.byteOf_ofBytes_of_le _ (by omega)]
  simp [List.getD_eq_getElem?_getD, h2]

/-- **8 bytes a block wrote**, `v`'s. -/
theorem write8 {m' : MachineData} {S : SState} (hm : Match (r.env m vars ret) S m') {o : Nat}
    (ho : o + 8 ≤ frameRegion) {v : Sym} (hw : covers S.mem 0 o 8 v = true) {bs : List UInt8}
    (h : (List.range 8).map (byteOf (v.eval (r.env m vars ret))) = bs) :
    BytesAt m'.dmem (r.off o) bs :=
  h ▸ frame_write_val hm ho hw

theorem eval_ite_pos {env : Env} {c : SBool} (h : c.eval env = true) (a b : Sym) :
    (Sym.ite c a b).eval env = a.eval env := by
  simp [Sym.eval, h]

theorem eval_ite_neg {env : Env} {c : SBool} (h : c.eval env = false) (a b : Sym) :
    (Sym.ite c a b).eval env = b.eval env := by
  simp [Sym.eval, h]

/-- **The children** from `b62`'s writes: the current node from RCX, RDX, the path's node `z`
loaded by its index, in the order bit `z` of the leaf index says. -/
theorem head_children {cur : List UInt8} {m' : MachineData} {S : SState}
    (hm : Match (r.env m vars ret) S m') (hz : z < 32) (hI : r.Inputs m)
    (hcur : wordsBytes [UInt64.ofBitVec (reg m .rcx), UInt64.ofBitVec (reg m .rdx)] = cur)
    (hrbx : Run.RegIs m .rbx (BitVec.ofNat 64 z)) (hr14 : Run.RegIs m .r14 r.eReg)
    (w0 : covers S.mem 0 1336 8 (.ite bitC (.reg .rcx) sibLo) = true)
    (w1 : covers S.mem 0 1344 8 (.ite bitC (.reg .rdx) sibHi) = true)
    (w2 : covers S.mem 0 1352 8 (.ite bitC sibLo (.reg .rcx)) = true)
    (w3 : covers S.mem 0 1360 8 (.ite bitC sibHi (.reg .rdx)) = true) :
    BytesAt m'.dmem (r.off 1336) (r.children cur z) := by
  have hl := length_sibling r hz
  have hsib : BytesAt m.dmem (r.off (3836 + 16 * z)) (r.sibling z) := by
    have := BytesAt.slice hI.2 (1024 + 16 * z) 16
    rwa [Run.off_add, sigMem_sibling r hz, show 2812 + (1024 + 16 * z) = 3836 + 16 * z by omega]
      at this
  have sLo : (List.range 8).map (byteOf (sibLo.eval (r.env m vars ret))) = (r.sibling z).take 8 := by
    show (List.range 8).map (byteOf ((r.env m vars ret).load 0 (3836 + (idxS.eval _).toNat) 8)) = _
    rw [eval_idx hz hrbx]
    exact bytes_load8 (take_of_bytesAt hsib 8) (by simp [hl])
  have sHi : (List.range 8).map (byteOf (sibHi.eval (r.env m vars ret))) = (r.sibling z).drop 8 := by
    show (List.range 8).map (byteOf ((r.env m vars ret).load 0 (3844 + (idxS.eval _).toNat) 8)) = _
    have := BytesAt.slice hsib 8 8
    rw [Run.off_add, List.take_of_length_le (by simp [hl])] at this
    rw [eval_idx hz hrbx, show 3844 + 16 * z = 3836 + 16 * z + 8 by omega]
    exact bytes_load8 this (by simp [hl])
  have cLo : (List.range 8).map (byteOf ((Sym.reg .rcx).eval (r.env m vars ret))) =
      wordBytes (UInt64.ofBitVec (reg m .rcx)) := (Hasher.wordBytes_ofBitVec _).symm
  have cHi : (List.range 8).map (byteOf ((Sym.reg .rdx).eval (r.env m vars ret))) =
      wordBytes (UInt64.ofBitVec (reg m .rdx)) := (Hasher.wordBytes_ofBitVec _).symm
  have hcur' : cur = wordBytes (UInt64.ofBitVec (reg m .rcx)) ++
      wordBytes (UInt64.ofBitVec (reg m .rdx)) := by
    rw [← hcur]
    simp [wordsBytes]
  have hcl : cur.length = 16 := by rw [hcur']; simp [length_wordBytes]
  have hbit := eval_bitC (r := r) (vars := vars) (ret := ret) hz hrbx hr14
  unfold Run.children
  split
  · next hb =>
    have hc : bitC.eval (r.env m vars ret) = true := by rw [hbit]; exact decide_eq_true hb
    have hA : BytesAt m'.dmem (r.off 1336) cur := by
      rw [hcur']
      exact BytesAt.cat (write8 hm (by decide) w0 (by rw [eval_ite_pos hc]; exact cLo))
        (write8 hm (by decide) w1 (by rw [eval_ite_pos hc]; exact cHi)) (by simp [length_wordBytes])
    have hB : BytesAt m'.dmem (r.off 1352) (r.sibling z) := by
      rw [← List.take_append_drop 8 (r.sibling z)]
      exact BytesAt.cat (write8 hm (by decide) w2 (by rw [eval_ite_pos hc]; exact sLo))
        (write8 hm (by decide) w3 (by rw [eval_ite_pos hc]; exact sHi)) (by simp [hl])
    exact BytesAt.cat hA hB (by rw [hcl])
  · next hb =>
    have hc : bitC.eval (r.env m vars ret) = false := by rw [hbit]; exact decide_eq_false hb
    have hA : BytesAt m'.dmem (r.off 1336) (r.sibling z) := by
      rw [← List.take_append_drop 8 (r.sibling z)]
      exact BytesAt.cat (write8 hm (by decide) w0 (by rw [eval_ite_neg hc]; exact sLo))
        (write8 hm (by decide) w1 (by rw [eval_ite_neg hc]; exact sHi)) (by simp [hl])
    have hB : BytesAt m'.dmem (r.off 1352) cur := by
      rw [hcur']
      exact BytesAt.cat (write8 hm (by decide) w2 (by rw [eval_ite_neg hc]; exact cLo))
        (write8 hm (by decide) w3 (by rw [eval_ite_neg hc]; exact cHi)) (by simp [length_wordBytes])
    exact BytesAt.cat hA hB (by rw [hl])

/-- **The node's address** from `b62`'s writes. -/
theorem head_adrs {m' : MachineData} {S : SState} (hm : Match (r.env m vars ret) S m')
    (hz : z < 32) (hrbx : Run.RegIs m .rbx (BitVec.ofNat 64 z)) (hr14 : Run.RegIs m .r14 r.eReg)
    (w0 : covers S.mem 0 1680 4 adrLoS = true) (w1 : covers S.mem 0 1684 2 adrLvS = true)
    (w2 : covers S.mem 0 1686 1 adrHiS = true) (w3 : covers S.mem 0 1687 1 (.lit 3) = true)
    (w4 : covers S.mem 0 1688 8 (.lit 0) = true) :
    BytesAt m'.dmem (r.off 1680) (NativeRustc.Xmss.address (r.nodeTw z)) := by
  have b0 := frame_write_val hm (by decide) w0
  rw [byteOf_map_eq_leBytes, eval_adrLo hz hrbx hr14] at b0
  have b1 := frame_write_val hm (by decide) w1
  rw [byteOf_map_eq_leBytes, eval_adrLv hz hrbx] at b1
  have b2 := frame_write_val hm (by decide) w2
  rw [byteOf_map_eq_leBytes, eval_adrHi hz hrbx] at b2
  have b3 := frame_write_val hm (by decide) w3
  rw [show (List.range 1).map (byteOf ((Sym.lit 3).eval (r.env m vars ret))) = [3] by
    simp [Sym.eval, byteOf, List.range_succ]] at b3
  have b4 := frame_write_val hm (by decide) w4
  rw [show (List.range 8).map (byteOf ((Sym.lit 0).eval (r.env m vars ret))) =
    List.replicate 8 0 by simp [Sym.eval, byteOf, List.range_succ, List.replicate_succ]] at b4
  have hj : u32Bytes (r.e.toNat >>> (z + 1)).toUInt32 = leBytes (r.e.toNat >>> (z + 1)) 4 := by
    have hx := r.e.toNat_lt
    have h1 : r.e.toNat >>> (z + 1) < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx
    rw [u32Bytes]
    congr 1
    simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt h1
  rw [address_node, lv_bytes hz, hj]
  simp only [List.append_assoc]
  exact BytesAt.cat b0 (BytesAt.cat b1 (BytesAt.cat b2 (BytesAt.cat b3 b4 rfl)
    (by simp [length_leBytes])) (by simp [length_leBytes])) (by simp [length_leBytes])

end

/-! ## The loop head -/

variable [Host] {r : Run}

/-- **`b62` and `memset`**: from the loop head at level `z` to `b63`. -/
theorem head (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {z : Nat} {cur : List UInt8}
    {m : MachineData} (h : r.AtFold z cur m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b63Offset ∧ AtHead r z cur st.data)
      ⟨m, r.pc b62Offset⟩ := by
  obtain ⟨hz, hF, hI, hcur, hrax, hrbx, hr14, hr13, hr12, hr15, hrbp⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (b62Offset + b62.length)).toBitVec
  have hrbx' : m.regs.get64 .rbx = BitVec.ofNat 64 z := hrbx
  have hm0 : Match (r.env m (fun _ ↦ 0) (r.pc (b62Offset + b62.length)).toBitVec) headS m :=
    r.match_frame hpre hF
      ⟨hrax.trans hrbx.symm, hr13.trans (eval_pathSym hrbx).symm, known_ptr hr12, known_ptr hr15,
        known_ptr hrbp, trivial⟩
      trivial ⟨by show (m.regs.get64 .rbx).toNat < 32; rw [hrbx']; simp; omega, trivial⟩ trivial
  refine blk r hp b62_in_code (List.cons_ne_nil _ _) run_b62 hwf (fun _ _ ↦ rfl) hm0
    fun st hm hpc ↦ ?_
  have hc1 := Run.AtCall.of_match r hpre hF hm hwf rfl (by decide)
  have r0 : Run.RegIs st.data .rdi (r.off 1776) := regIs_ptr hm rfl
  have r1 : Run.RegIs st.data .rsi (BitVec.ofNat 64 0) := regIs_lit hm rfl
  have r2 : (reg st.data .rdx).toNat = 344 := toNat_of_lit hm rfl (by decide)
  have g : Regs r z st.data :=
    ⟨(hm.regs .rbx z1S rfl).trans (eval_z1 hrbx), (hm.regs .r13 pathSym rfl).trans (eval_pathSym hrbx),
      regIs_reg hm rfl hr14, regIs_ptr hm rfl, regIs_ptr hm rfl, regIs_ptr hm rfl⟩
  have hC := head_children hm hz hI hcur hrbx hr14 (by decide) (by decide) (by decide) (by decide)
  have hA := head_adrs hm hz hrbx hr14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsl := length_sigMem r
  have hI1 : r.Inputs st.data :=
    ⟨r.bytesAt_kept hpre hm hwf (by rw [r.hpk]; decide) hI.1 (by rw [r.hpk]; decide),
      r.bytesAt_kept hpre hm hwf (by rw [hsl]; decide) hI.2 (by rw [hsl]; decide)⟩
  refine call_then hpc hc.2.1 (r.memset_pre hpre hc1 r0 r2 (by decide)) fun st' hpc' hsp' hpost ↦ ?_
  obtain ⟨hz0, hout, hS⟩ := r.memset_out r0 r2 hpost
  have h0 : UInt8.ofNat (reg st.data .rsi).toNat = 0 := by
    rw [show reg st.data .rsi = 0#64 from r1]; rfl
  rw [h0] at hz0
  have kc : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 4776 →
      (o + bs.length ≤ 1776 ∨ 1776 + 344 ≤ o) → BytesAt st.data.dmem (r.off o) bs →
      BytesAt st'.data.dmem (r.off o) bs := fun ho hd hb ↦
    r.bytesAt_of_call hpre hc1 (by decide) (Nat.zero_le _) hout ho hd hb
  have hlA : (NativeRustc.Xmss.address (r.nodeTw z)).length = 16 := by
    rw [address_node]; simp [length_u32Bytes]
  have hcl : cur.length = 16 := by rw [← hcur]; simp [wordsBytes, length_wordBytes]
  have hlC : (r.children cur z).length = 32 := length_children r hz hcl
  refine .done _ ⟨hpc'.trans (by rw [b62_next]), hz, hcl,
    r.frame_of_call hpre hc1 hS hsp' (a := 1776) (n := 344) (N := 0) (by decide) (Nat.zero_le _) hout,
    ⟨kc (by rw [r.hpk]; decide) (by rw [r.hpk]; decide) hI1.1,
      kc (by rw [hsl]; decide) (by rw [hsl]; decide) hI1.2⟩,
    Regs.of_saved hS g, hz0, kc (by rw [hlA]; decide) (by rw [hlA]; decide) hA,
    kc (by rw [hlC]; decide) (by rw [hlC]; decide) hC⟩

end

end NativeRustcX64.XmssVerifyProof.Fold
