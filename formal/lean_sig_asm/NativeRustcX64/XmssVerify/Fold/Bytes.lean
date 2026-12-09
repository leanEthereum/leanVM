module

public import NativeRustcX64.XmssVerify.Fold.State

/-!
# The fold's bytes in their places (x86-64)

A byte at a place (`HoldsByte`), the node's bytes at places (`Holds`); a block moving them
(`moves_sound`, `movesFrom_sound`); the bytes of a frame range as places (`holds_memLocs`). What
`b53` writes: the children (`child_bytes`: the current node assembled from its places, `nodeW`,
or the path's node), the node address's words (`be32_bswap`, `eval_levelWord`,
`eval_indexWord`) after the bit test (`eval_bitC`).
-/

namespace NativeRustcX64.XmssVerifyProof.Fold

open NativeRustc NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The byte `b` at place `l` of `m`. -/
def HoldsByte (r : Run) (m : MachineData) : Loc → UInt8 → Prop
  | .inl o, b => BytesAt m.dmem (r.off o) [b]
  | .inr x, b => byteOf (reg m x) 0 = b

/-- The bytes `bs`, from byte `i`, at the places `locs` of `m`. -/
def Holds (r : Run) (m : MachineData) (locs : List Loc) (bs : List UInt8) (i : Nat) : Prop :=
  ∀ k, i ≤ k → k < 18 → HoldsByte r m (locs.getD k (.inl 0)) (bs.getD k 0)

end

public section

/-! ## A byte's value -/

theorem byteOf_zero_of_mod {x y : BitVec 64} (h : x.toNat % 256 = y.toNat % 256) :
    byteOf x 0 = byteOf y 0 := by
  apply UInt8.toNat_inj.mp
  simp only [byteOf, UInt8.toNat_ofNat', Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  exact h

theorem byteOf_trunc8 (x : BitVec 64) : byteOf (UnOp.apply .trunc .W8 x) 0 = byteOf x 0 :=
  byteOf_zero_of_mod (by simp [UnOp.apply, ext, Sym.low, BitVec.toNat_setWidth, Width.bits])

theorem byteOf_trunc32 (x : BitVec 64) : byteOf (UnOp.apply .trunc .W32 x) 0 = byteOf x 0 :=
  byteOf_zero_of_mod (by
    simp only [UnOp.apply, ext, Sym.low, BitVec.toNat_setWidth, Width.bits]
    omega)

theorem byteOf_zext8 (x : BitVec 64) :
    byteOf (UnOp.apply (.zext .W8) .W32 x) 0 = byteOf x 0 :=
  byteOf_zero_of_mod (by
    simp only [UnOp.apply, ext, Sym.low, BitVec.toNat_setWidth, Width.bits,
      BitVec.zeroExtend_eq_setWidth]
    omega)

/-- `movzwl` then `movw` store a 2-byte value's bytes. -/
theorem byteOf_trunc_zext16 (x : BitVec 64) {u : Nat} (hu : u < 2) :
    byteOf (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32 x)) u = byteOf x u := by
  have hv : (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32 x)).toNat = x.toNat % 2 ^ 16 := by
    simp only [UnOp.apply, ext, Sym.low, BitVec.toNat_setWidth]
    show x.toNat % 2 ^ 16 % 2 ^ 32 % 2 ^ 64 % 2 ^ 16 % 2 ^ 64 = _
    omega
  rw [byteOf_mod, byteOf_mod, hv]
  congr 1
  interval_cases u <;> simp only [Nat.reduceMul, Nat.reducePow, Nat.div_one] <;> omega

/-- The bytes of a number of at most 8 bytes. -/
theorem byteOf_natOfBytes (bs : List UInt8) (hn : bs.length ≤ 8) (t : Nat) :
    byteOf (BitVec.ofNat 64 (Nat.ofBytes bs)) t = bs.getD t 0 := by
  rw [← Hasher.byteOf_ofBytes_of_le bs hn t, ofBytes_natCast, BitVec.ofInt_natCast]

theorem map_byteOf_natOfBytes (bs : List UInt8) (hn : bs.length ≤ 8) :
    (List.range bs.length).map (byteOf (BitVec.ofNat 64 (Nat.ofBytes bs))) = bs := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [byteOf_natOfBytes bs hn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
    Option.getD_some]

/-! ## Places -/

section
variable [Labels] {r : Run}

/-- **The value a block reads at a place**: its byte `0` is the place's byte. -/
theorem byteOf_srcSym {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {l : Loc}
    {b : UInt8} (h : HoldsByte r m l b) : byteOf ((srcSym l).eval (r.env m vars ret)) 0 = b := by
  cases l with
  | inl o =>
    show byteOf (UnOp.apply (.zext .W8) .W32 ((r.env m vars ret).load 0 o 1)) 0 = b
    rw [byteOf_zext8, byteOf_load (by decide) (by decide)]
    have := h 0 (by simp)
    simp only [Env.base_ofMachine_eq] at this ⊢
    rw [show r.off o + BitVec.ofNat 64 0 = r.base + BitVec.ofNat 64 (o + 0) by
      simp [Run.off]] at this
    simp only [Nat.add_zero] at this
    show (m.dmem.get? (r.base + BitVec.ofNat 64 (o + 0))).getD 0 = b
    rw [Nat.add_zero, this]
    rfl
  | inr x => exact h

/-- **A block moving a byte** from a place to another. -/
theorem moves_sound (hpre : r.Pre) {m m' : MachineData} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (r.env m vars ret) S m')
    (hwf : (r.env m vars ret).WF) {src dst : Loc} (hmv : moves S src dst = true) {b : UInt8}
    (h : HoldsByte r m src b) : HoldsByte r m' dst b := by
  cases dst with
  | inl o =>
    simp only [moves, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hmv
    obtain ⟨ho, hmv | hmv⟩ := hmv
    · obtain ⟨rfl, hn⟩ := hmv
      exact r.bytesAt_kept hpre hm hwf (by simp; omega) h hn
    · have := frame_write_val hm (by show o + 1 ≤ 5200; omega) hmv
      rw [show (List.range 1).map (byteOf ((Sym.un .trunc .W8 (srcSym src)).eval
        (r.env m vars ret))) = [byteOf (UnOp.apply .trunc .W8 ((srcSym src).eval
          (r.env m vars ret))) 0] from rfl, byteOf_trunc8, byteOf_srcSym h] at this
      exact this
  | inr x =>
    simp only [moves, Bool.or_eq_true, beq_iff_eq] at hmv
    show byteOf (m'.regs.get64 x) 0 = b
    rcases hmv with hmv | hmv
    · rw [hm.regs x _ hmv]
      exact byteOf_srcSym h
    · rw [hm.regs x _ hmv]
      show byteOf (UnOp.apply .trunc .W32 _) 0 = b
      rw [byteOf_trunc32]
      exact byteOf_srcSym h

/-- **A block moving the bytes** from places to others, from byte `i` on. -/
theorem movesFrom_sound (hpre : r.Pre) {m m' : MachineData} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (r.env m vars ret) S m')
    (hwf : (r.env m vars ret).WF) {srcs dsts : List Loc} {i : Nat}
    (hmv : movesFrom S srcs dsts i = true) {bs : List UInt8} (h : Holds r m srcs bs i) :
    Holds r m' dsts bs i := by
  intro k hk hk'
  have := List.all_eq_true.mp hmv k (List.mem_range.mpr hk')
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  exact moves_sound hpre hm hwf (this.resolve_left (by omega)) (h k hk hk')

omit [Labels] in
/-- A place's byte from a later byte on. -/
theorem Holds.mono {m : MachineData} {locs : List Loc} {bs : List UInt8} {i j : Nat}
    (h : Holds r m locs bs i) (hij : i ≤ j) : Holds r m locs bs j :=
  fun k hk hk' ↦ h k (by omega) hk'

omit [Labels] in
/-- **The 18 bytes from a frame byte** as places. -/
theorem holds_memLocs {m : MachineData} {o : Nat} {bs : List UInt8} (hl : bs.length = 18)
    (h : BytesAt m.dmem (r.off o) bs) : Holds r m (memLocs o) bs 0 := by
  intro k _ hk
  have hg : (memLocs o).getD k (.inl 0) = .inl (o + k) := by
    simp [memLocs, List.getD_eq_getElem?_getD, hk]
  rw [hg]
  intro i hi
  simp only [List.length_singleton] at hi
  obtain rfl : i = 0 := by omega
  have := h k (by omega)
  rw [Run.off_add, Nat.add_zero, ← Run.off_add, this]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < bs.length by omega)]

omit [Labels] in
/-- **The bytes at a frame range's places** are there. -/
theorem bytesAt_of_holds {m : MachineData} {o : Nat} {bs : List UInt8} (hl : bs.length = 18)
    (h : Holds r m (memLocs o) bs 0) : BytesAt m.dmem (r.off o) bs := by
  intro k hk
  have hg : (memLocs o).getD k (.inl 0) = .inl (o + k) := by
    simp [memLocs, List.getD_eq_getElem?_getD, show k < 18 by omega]
  have := h k (Nat.zero_le _) (by omega)
  rw [hg] at this
  have := this 0 (by simp)
  rw [Run.off_add, Nat.add_zero] at this
  rw [Run.off_add, this]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

end


/-! ## Words -/

/-- `bswapl` then `movl`: the 4 low bytes reversed. -/
theorem bswap_bytes (y : BitVec 64) :
    ((UnOp.apply .trunc .W32 (bswapW .W32 y)) >>> 0).setWidth 8 = (y >>> 24).setWidth 8 ∧
    ((UnOp.apply .trunc .W32 (bswapW .W32 y)) >>> 8).setWidth 8 = (y >>> 16).setWidth 8 ∧
    ((UnOp.apply .trunc .W32 (bswapW .W32 y)) >>> 16).setWidth 8 = (y >>> 8).setWidth 8 ∧
    ((UnOp.apply .trunc .W32 (bswapW .W32 y)) >>> 24).setWidth 8 = (y >>> 0).setWidth 8 := by
  simp only [UnOp.apply, bswapW, ext, Sym.low, bswap32, BitVec.take, BitVec.drop]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;>
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_ushiftRight] <;> simp [Width.bits]

theorem byte_bswap32 (x : BitVec 64) (t : Nat) (ht : t < 4) :
    (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 x)).toNat / 2 ^ (8 * t) % 256 =
      x.toNat / 2 ^ (8 * (3 - t)) % 256 := by
  obtain ⟨h0, h1, h2, h3⟩ := bswap_bytes x
  have key : ((UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 x)) >>> (8 * t)).setWidth 8 =
      (x >>> (8 * (3 - t))).setWidth 8 := by
    interval_cases t
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have := congrArg BitVec.toNat key
  simpa [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using this

/-- **A word byte-swapped** (`bswapl`, then `movl`): the big-endian bytes of its low 32 bits. -/
theorem be32_bswap (x : BitVec 64) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 x))) =
      Xmss.be32 (UInt32.ofNat x.toNat) := by
  simp only [Xmss.be32, u32Bytes, leBytes, List.range_succ, List.range_zero, List.map,
    List.nil_append, List.map_append, List.reverse_append, List.reverse_cons, List.reverse_nil]
  have hb : ∀ t, t < 4 → byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 x)) t =
      UInt8.ofNat ((UInt32.ofNat x.toNat).toNat / 256 ^ (3 - t)) := by
    intro t ht
    apply UInt8.toNat_inj.mp
    simp only [byteOf, UInt8.toNat_ofNat', UInt32.toNat_ofNat']
    rw [show (2 : Nat) ^ 8 = 256 from rfl, byte_bswap32 x t ht]
    interval_cases t <;> simp <;> omega
  rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]
  simp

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

/-! ## What `b53` writes -/

section
variable [Labels] {r : Run} {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
  {z : Nat}

theorem eval_r12 (hz : z < 32) (h : Run.RegIs m .r12 (BitVec.ofNat 64 z)) :
    (Sym.un .trunc .W32 (.reg .r12)).eval (r.env m vars ret) = BitVec.ofNat 64 z := by
  have h' : m.regs.get64 .r12 = BitVec.ofNat 64 z := h
  simp only [Sym.eval, UnOp.apply, Env.ofMachine_regs, h']
  apply BitVec.eq_of_toNat_eq
  simp [ext, Sym.low, Width.bits]
  omega

theorem eval_e (h : r.WordAt m 336 (UInt64.ofBitVec r.eReg)) :
    (Sym.load 0 336 8).eval (r.env m vars ret) = r.eReg :=
  load_word h

/-- **The bit test**: bit `z` of the leaf index is `0`. -/
theorem eval_bitC (hz : z < 32) (h : Run.RegIs m .r12 (BitVec.ofNat 64 z))
    (hC : r.WordAt m 336 (UInt64.ofBitVec r.eReg)) :
    bitC.eval (r.env m vars ret) = decide (r.e.toNat >>> z &&& 1 = 0) := by
  have he := eval_e (vars := vars) (ret := ret) hC
  have h12 := eval_r12 (r := r) (vars := vars) (ret := ret) hz h
  simp only [bitC, SBool.eval, Sym.eval] at he h12 ⊢
  rw [he, h12]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, shiftCount_small _ hz, Run.eReg]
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

/-- **The address's level word**: `be32 (z + 1)`. -/
theorem levelWord_bytes (hz : z < 32) (h : Run.RegIs m .r12 (BitVec.ofNat 64 z)) :
    (List.range 4).map (byteOf (levelWord.eval (r.env m vars ret))) =
      Xmss.be32 (z + 1).toUInt32 := by
  have h' : m.regs.get64 .r12 = BitVec.ofNat 64 z := h
  simp only [levelWord, Sym.eval, Env.ofMachine_regs, h']
  rw [be32_bswap]
  congr 1
  simp [UnOp.apply, BinOp.apply, ext, Sym.low, Width.bits]
  rw [show (z + 1) % 4294967296 % 18446744073709551616 = z + 1 by omega]
  apply UInt32.toNat_inj.mp
  simp

/-- **The address's index word**: `be32 (e >> (z + 1))`. -/
theorem indexWord_bytes (hz : z < 32) (h : Run.RegIs m .r12 (BitVec.ofNat 64 z))
    (hC : r.WordAt m 336 (UInt64.ofBitVec r.eReg)) :
    (List.range 4).map (byteOf (indexWord.eval (r.env m vars ret))) =
      Xmss.be32 (r.e.toNat >>> (z + 1)).toUInt32 := by
  have he := eval_e (vars := vars) (ret := ret) hC
  have h12 := eval_r12 (r := r) (vars := vars) (ret := ret) hz h
  simp only [Sym.eval] at he h12
  simp only [indexWord, Sym.eval, he, h12]
  rw [be32_bswap]
  congr 1
  have hx := r.e.toNat_lt
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_small _ hz,
    shiftCount_small _ (show 1 < 32 by decide), Run.eReg]
  simp [ext, Sym.low, Width.bits, BitVec.toNat_ushiftRight, Nat.shiftRight_add]
  have h1 : r.e.toNat >>> z < 4294967296 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]

omit [Labels] in
/-- The stores of the node's bytes at `352` `b53` reads back. -/
theorem findWrite_nodeW : ∀ k < 18,
    findWrite 0 (352 + k) nodeW = some (.un .trunc .W8 (srcSym (nodeLocs.getD k (.inl 0))), 0) := by
  decide +kernel

/-- A byte the writes give: of the newest write covering it. -/
theorem memByteD_of_findWrite {env : Env} {ws : List Write} {b : BitVec 64} (hb : env.base 0 = b)
    {j : Nat} {v : Sym} (h : findWrite 0 j ws = some (v, 0)) :
    memByteD env ws 0 b j = byteOf (v.eval env) 0 := by
  have h1 := eval_byteSym (ws := ws) hb j
  have h2 : byteSym ws 0 j = mkBytes v 0 1 := by simp [byteSym, h]
  rw [h2, eval_mkBytes] at h1
  have h3 := congrArg BitVec.toNat h1
  simp only [Sym.bytesOf, BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h3
  apply UInt8.toNat_inj.mp
  have := (memByteD env ws 0 b j).toNat_lt
  simp only [byteOf, UInt8.toNat_ofNat', Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  omega

/-- **The node's bytes assembled** from their stores: the current node's bytes. -/
theorem part_cur {cur : List UInt8} (hl : cur.length = 18) (hH : Holds r m nodeLocs cur 0)
    {o n : Nat} (hn : n ≤ 8) (hon : o + n ≤ 18) :
    (List.range n).map (byteOf ((partSym true o n).eval (r.env m vars ret))) =
      (cur.drop o).take n := by
  have hb : (r.env m vars ret).base 0 = r.base := rfl
  have hbs : (List.range n).map (fun i ↦ memByteD (r.env m vars ret) nodeW 0 r.base (352 + o + i)) =
      (cur.drop o).take n := by
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    simp only [List.length_map, List.length_range] at h1
    rw [show 352 + o + i = 352 + (o + i) by omega, memByteD_of_findWrite hb
      (findWrite_nodeW _ (show o + i < 18 by omega))]
    show byteOf (UnOp.apply .trunc .W8 _) 0 = _
    rw [byteOf_trunc8, byteOf_srcSym (hH (o + i) (Nat.zero_le _) (by omega)),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  show (List.range n).map (byteOf ((assemble nodeW 0 (352 + o) n).eval _)) = _
  rw [eval_assemble hb, hbs]
  have := map_byteOf_natOfBytes ((cur.drop o).take n) (by simp; omega)
  rwa [show ((cur.drop o).take n).length = n by simp; omega] at this

/-- **The path's node's bytes** loaded by its index. -/
theorem part_sib (hz : z < 32) (h : Run.RegIs m .r12 (BitVec.ofNat 64 z)) {sib : List UInt8}
    (hl : sib.length = 18) (hs : BytesAt m.dmem (r.off (3248 + 18 * z)) sib) {o n : Nat}
    (hn : n ≤ 8) (hon : o + n ≤ 18) :
    (List.range n).map (byteOf ((partSym false o n).eval (r.env m vars ret))) =
      (sib.drop o).take n := by
  have h' : m.regs.get64 .r12 = BitVec.ofNat 64 z := h
  have hidx : (idxSym.eval (r.env m vars ret)).toNat = 18 * z := by
    simp only [idxSym, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h']
    simp [BitVec.toNat_mul]
    omega
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  show byteOf ((r.env m vars ret).load 0 (3248 + o + (idxSym.eval _).toNat) n) i = _
  rw [hidx, byteOf_load h1 hn]
  have := hs (o + i) (by omega)
  rw [Run.off_add, show 3248 + 18 * z + (o + i) = 3248 + o + 18 * z + i by omega] at this
  simp only [Env.base_ofMachine_eq]
  show (m.dmem.get? (r.base + BitVec.ofNat 64 (3248 + o + 18 * z + i))).getD 0 = _
  rw [← Run.off.eq_def, this]
  rfl

theorem eval_childV (c first : Bool) (hc : bitC.eval (r.env m vars ret) = c) (o n : Nat) :
    (Sym.ite bitC (partSym first o n) (partSym (!first) o n)).eval (r.env m vars ret) =
      (partSym (c == first) o n).eval (r.env m vars ret) := by
  simp only [Sym.eval, hc]
  cases c <;> cases first <;> rfl

/-- **A child's bytes** as `b53` stores them: the current node's if the bit test says it comes
here, else the path's node's. -/
theorem child_bytes (hz : z < 32) (h : Run.RegIs m .r12 (BitVec.ofNat 64 z)) {c : Bool}
    (hc : bitC.eval (r.env m vars ret) = c) {cur sib : List UInt8} (hcl : cur.length = 18)
    (hH : Holds r m nodeLocs cur 0) (hsl : sib.length = 18)
    (hs : BytesAt m.dmem (r.off (3248 + 18 * z)) sib) {S : SState} {m' : MachineData}
    (hm : Match (r.env m vars ret) S m') (first : Bool) {o : Nat} (ho : o + 18 ≤ 5200)
    (h0 : covers S.mem 0 o 8 (childSym first 0 8) = true)
    (h1 : covers S.mem 0 (o + 8) 8 (childSym first 8 8) = true)
    (h2 : covers S.mem 0 (o + 16) 2 (childSym first 16 2) = true) :
    BytesAt m'.dmem (r.off o) (if c == first then cur else sib) := by
  have hpart : ∀ p : Bool, ∀ o' n, n ≤ 8 → o' + n ≤ 18 →
      (List.range n).map (byteOf ((partSym p o' n).eval (r.env m vars ret))) =
        ((if p then cur else sib).drop o').take n := by
    intro p o' n hn hon
    cases p
    · exact part_sib hz h hsl hs hn hon
    · exact part_cur hcl hH hn hon
  have w8 : ∀ o', o' + 8 ≤ 18 → covers S.mem 0 (o + o') 8 (childSym first o' 8) = true →
      BytesAt m'.dmem (r.off (o + o')) (((if c == first then cur else sib).drop o').take 8) := by
    intro o' ho' hw
    have := frame_write_val hm (by show o + o' + 8 ≤ 5200; omega) hw
    rwa [show childSym first o' 8 = Sym.ite bitC (partSym first o' 8) (partSym (!first) o' 8)
      from rfl, eval_childV c first hc, hpart _ _ _ (by decide) ho',
      show (if (c == first) = true then cur else sib) = if c == first then cur else sib
        from rfl] at this
  have b0 := w8 0 (by decide) h0
  have b1 := w8 8 (by decide) h1
  have b2 := frame_write_val hm (by show o + 16 + 2 ≤ 5200; omega) h2
  have e2 : (List.range 2).map (byteOf ((childSym first 16 2).eval (r.env m vars ret))) =
      (List.range 2).map (byteOf ((partSym (c == first) 16 2).eval (r.env m vars ret))) := by
    apply List.map_congr_left
    intro u hu
    show byteOf (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32 _)) u = _
    rw [byteOf_trunc_zext16 _ (List.mem_range.mp hu)]
    exact congrArg (byteOf · u) (eval_childV c first hc 16 2)
  rw [e2, hpart _ _ _ (by decide) (by decide)] at b2
  have hX : (if c == first then cur else sib).length = 18 := by split <;> assumption
  generalize (if c == first then cur else sib) = X at b0 b1 b2 hX
  rw [Nat.add_zero, List.drop_zero] at b0
  rw [List.take_of_length_le (l := X.drop 16) (by simp; omega)] at b2
  have e : X = X.take 8 ++ ((X.drop 8).take 8 ++ X.drop 16) := by
    conv_lhs => rw [← List.take_append_drop 8 X, ← List.take_append_drop 8 (X.drop 8),
      List.drop_drop]
  rw [e]
  exact BytesAt.cat b0 (BytesAt.cat b1 b2 (by simp; omega)) (by simp; omega)

end

end

end NativeRustcX64.XmssVerifyProof.Fold
