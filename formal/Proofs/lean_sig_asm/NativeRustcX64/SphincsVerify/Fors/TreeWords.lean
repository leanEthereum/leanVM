module

public import NativeRustcX64.SphincsVerify.Fors.TreeKeep
public import NativeRustcX64.SphincsVerify.Fors.TreeExec
public import Elf.X64.Sym.Sound.Shift

/-!
# The words a FORS tree computes (x86-64)

Known registers and fresh symbolic states in the frame (`known_ptr`, `known_lit`,
`match_frameS`, `match_litS`); the carry that orders a node's children (`bit_eval`: bit `z` (R9)
of the leaf index at `152`); the words of a leaf's and a node's address: the leaf's index word
(`bytes_leafIndex`), the height's (`bytes_height`) and the node's index word (`bytes_nodeIndex`);
a load's bytes (`bytes_load`); bytes of a copy of 20 bytes by loads and stores (`write18`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Fors.Tree

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

public section

/-! ## A fresh state -/

theorem eval_ptr0 (r : Run) (m : MachineData) (rest : List (BitVec 64 × Nat)) (n : Nat)
    (vars : Nat → BitVec 64) (ret : BitVec 64) (o : Nat) [Kraken.Labels] :
    (Sym.ptr 0 (o : Int)).eval (Env.ofMachine m ((r.base, n) :: rest) vars ret) = r.off o := by
  show r.base + BitVec.ofInt 64 (o : Int) = r.base + BitVec.ofNat 64 o
  rw [BitVec.ofInt_natCast]

section
variable [Kraken.Labels] {r : Run}

theorem known_ptr {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {y : Reg64} {o : Nat}
    (h : Run.RegIs m y (r.off o)) :
    m.regs.get64 y = (Sym.ptr 0 (o : Int)).eval (r.env m vars ret) :=
  h.trans (eval_ptr0 r m _ _ vars ret o).symm

theorem known_lit {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {y : Reg64} {c : Nat}
    (h : Run.RegIs m y (BitVec.ofNat 64 c)) :
    m.regs.get64 y = (Sym.lit c).eval (r.env m vars ret) := h

theorem known_label {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {y : Reg64}
    {l : Label} (h : Run.RegIs m y (Kraken.Labels.label! l).toBitVec) :
    m.regs.get64 y = (Sym.label l).eval (r.env m vars ret) := h

theorem known_reg {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {y : Reg64} :
    m.regs.get64 y = (Sym.reg y).eval (r.env m vars ret) := rfl

/-- **A fresh state of the frame**: the registers `k` known. -/
theorem match_frameS (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {vars : Nat → BitVec 64}
    {ret : BitVec 64} {k : List (Reg64 × Sym)} {b : List (Sym × Nat)}
    (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.env m vars ret)) k)
    (hb : AllOf (fun p ↦ (p.1.eval (r.env m vars ret)).toNat < p.2) b) :
    Match (r.env m vars ret) (frameS k b) m :=
  r.match_frame hpre hF (vars := vars) (ret := ret) (known := k) (labels := []) (bounds := b)
    (aliases := []) hk trivial hb trivial

/-- The frame's symbolic state with a literal word the memory holds. -/
theorem match_litS (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {vars : Nat → BitVec 64}
    {ret : BitVec 64} {k : List (Reg64 × Sym)}
    (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.env m vars ret)) k) {o v : Nat}
    (h : BytesAt m.dmem (r.off o) ((List.range 8).map (byteOf (BitVec.ofNat 64 v)))) :
    Match (r.env m vars ret) (litS k o v) m := by
  have hm := match_frameS hpre hF hk (b := []) trivial
  refine Match.withWrite hm rfl (b := r.base) (sz := frameRegion) (v := .lit v) (n := 8) rfl ?_
  intro i hi
  have := h i (by simpa using hi)
  rw [show r.base + BitVec.ofNat 64 (o + i) = r.off o + BitVec.ofNat 64 i by
    rw [Run.off_add]; rfl]
  show _ = some (byteOf (BitVec.ofNat 64 v) i)
  simpa using this

/-- A register known to be a literal after a call: the value is a number below `2 ^ 64`. -/
theorem toNat_of_lit {env : Env} {m' : MachineData} {S : SState} (hm : Match env S m') {y : Reg64}
    {c : Nat} (h : S.reg y = some (.lit c)) (hc : c < 2 ^ 64) : (reg m' y).toNat = c := by
  have := hm.regs y _ h
  show (m'.regs.get64 y).toNat = c
  rw [this]
  show (BitVec.ofNat 64 c).toNat = c
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

end

/-! ## Bits and words -/

/-- The carry ordering a node's children: bit `z` (R9) of the leaf index (`152(%rsp)`). -/
@[expose] def bitC : SBool := .cmp .bit .W64 (.load 0 152 8) (.reg .r9)

theorem testBit_eq (l z : Nat) : l.testBit z = !decide (l >>> z &&& 1 = 0) := by
  rw [Nat.testBit, Nat.and_comm]
  cases h : (1 &&& l >>> z) == 0 <;> simp_all

/-- **The bit ordering a node's children**: the carry from `btq`. -/
theorem bit_eval [Kraken.Labels] {env : Env} {l z : Nat} (hz : z < 10)
    (hl : env.load 0 152 8 = BitVec.ofNat 64 l)
    (hc : env.regs .r9 = BitVec.ofNat 64 z) :
    bitC.eval env = !decide (l >>> z &&& 1 = 0) := by
  simp only [bitC, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hc, hl, Width.bits]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show z < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show z < 64 by omega), BitVec.getLsbD_ofNat]
  simpa [show z < 64 by omega] using testBit_eq l z

theorem bytes4_trunc (x : BitVec 64) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 x)) = (List.range 4).map (byteOf x) := by
  apply List.map_congr_left
  intro t ht
  exact InlineTh.byteOf_ext_low .W32 x (by simpa using List.mem_range.mp ht)

/-- A 32-bit sum's number. -/
theorem toNat_or32 (x y : BitVec 64) :
    (BinOp.apply .or .W32 x y).toNat = (x.toNat % 2 ^ 32) ||| (y.toNat % 2 ^ 32) := by
  simp only [BinOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_or, Width.bits]
  have h1 : x.toNat % 2 ^ 32 ||| y.toNat % 2 ^ 32 < 2 ^ 32 :=
    Nat.or_lt_two_pow (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 (by norm_num))]

theorem shl10 : ∀ c < 17, (BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 c))
    (BitVec.ofNat 64 10)).toNat = c * 1024 := by
  decide +kernel

/-- **The leaf's index word**, as `b34` computes it. -/
theorem bytes_leafIndex {c l : Nat} (hc : c < 17) (hl : l < 1024) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32
      (BinOp.apply .or .W32 (BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 c))
        (BitVec.ofNat 64 10)) (BitVec.ofNat 64 l))))) =
      be32 ((c <<< (10 - 0)) + l).toUInt32 := by
  rw [bytes4_trunc, bytes_bswap32]
  congr 1
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_ofNat', Nat.toUInt32_eq, UInt32.toNat_ofNat', toNat_or32, shl10 c hc,
    BitVec.toNat_ofNat]
  have hor : c * 1024 ||| l = c * 1024 + l := by
    have := Nat.shiftLeft_add_eq_or_of_lt (a := c) (b := l) (i := 10) (by norm_num; omega)
    rw [Nat.shiftLeft_eq] at this
    simpa using this.symm
  have h1 : c * 1024 % 2 ^ 32 = c * 1024 := Nat.mod_eq_of_lt (by omega)
  have h2 : l % 2 ^ 64 % 2 ^ 32 = l := by
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, hor, show 10 - 0 = 10 from rfl, Nat.shiftLeft_eq]

/-- The height's word, as `b40` computes it. -/
theorem bytes_height (z : Nat) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32
      (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 z) (BitVec.ofNat 64 1)))))) =
      be32 (z + 1).toUInt32 := by
  rw [bytes4_trunc, bytes_bswap32]
  congr 1
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_ofNat', Nat.toUInt32_eq, UInt32.toNat_ofNat']
  simp only [BinOp.apply, UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat, Width.bits]
  omega

/-- The node's index's shift count, from `movb $9, %cl; subb %r9b, %cl`, RCX's upper bytes `p`. -/
@[expose] def clW (p : BitVec 64) (z : Nat) : BitVec 64 :=
  BinOp.apply .merge .W8 (BinOp.apply .merge .W8 p (BitVec.ofNat 64 9))
    (BinOp.apply .sub .W8 (BinOp.apply .merge .W8 p (BitVec.ofNat 64 9)) (BitVec.ofNat 64 z))

/-- A merge's low byte is the merged value's. -/
theorem low8_merge (x y : BitVec 64) : low .W8 (BinOp.apply .merge .W8 x y) = low .W8 y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BinOp.apply]
  simp [BitVec.replaceLow, low, Width.bits] at hi ⊢
  rw [BitVec.getLsbD_append]
  simp [hi]

/-- The shift count is the low byte's, whatever RCX's upper bytes. -/
theorem shl_clW (x p : BitVec 64) (z : Nat) :
    BinOp.apply .shl .W32 x (clW p z) = BinOp.apply .shl .W32 x (clW 0 z) := by
  have h : low .W8 (clW p z) = low .W8 (clW 0 z) := by
    rw [clW, clW, low8_merge, low8_merge]
    show low .W8 (ext .W8 (low .W8 (BinOp.apply .merge .W8 p (BitVec.ofNat 64 9)) -
        low .W8 (BitVec.ofNat 64 z))) =
      low .W8 (ext .W8 (low .W8 (BinOp.apply .merge .W8 0 (BitVec.ofNat 64 9)) -
        low .W8 (BitVec.ofNat 64 z)))
    rw [low8_merge, low8_merge]
  simp only [BinOp.apply, shiftCount, h]

/-- `c << (9 - z)`, as `b40` computes it. -/
theorem shl_cl : ∀ c < 17, ∀ z < 10,
    (BinOp.apply .shl .W32 (BitVec.ofNat 64 c) (clW 0 z)).toNat =
      c * 2 ^ (9 - z) := by
  decide +kernel

/-- **The node's index word**, as `b40` computes it. -/
theorem bytes_nodeIndex {c z l : Nat} (p : BitVec 64) (hc : c < 17) (hz : z < 10) (hl : l < 1024) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32
      (BinOp.apply .or .W32 (BinOp.apply .shl .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 c)) (clW p z))
        (BinOp.apply .shr .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 l)
          (UnOp.apply .trunc .W32 (BitVec.ofNat 64 z))) (BitVec.ofNat 64 1)))))) =
      be32 ((c <<< (10 - (z + 1))) + (l >>> (z + 1))).toUInt32 := by
  have htr : UnOp.apply .trunc .W32 (BitVec.ofNat 64 z) = BitVec.ofNat 64 z := by
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    omega
  have htc : UnOp.apply .trunc .W32 (BitVec.ofNat 64 c) = BitVec.ofNat 64 c := by
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    omega
  rw [htc]
  have hshr : (BinOp.apply .shr .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 l)
      (UnOp.apply .trunc .W32 (BitVec.ofNat 64 z))) (BitVec.ofNat 64 1)).toNat =
      l / 2 ^ (z + 1) := by
    rw [htr]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [shiftCount_lit .W64 z (by simp [Width.bits]; omega),
      shiftCount_lit .W64 1 (by simp [Width.bits])]
    show ((BitVec.ofNat 64 l >>> z) >>> 1).toNat = _
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega),
      Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  rw [bytes4_trunc, bytes_bswap32]
  congr 1
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_ofNat', Nat.toUInt32_eq, UInt32.toNat_ofNat', toNat_or32, shl_clW,
    shl_cl c hc z hz, hshr, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hlt : l / 2 ^ (z + 1) < 2 ^ (9 - z) := by
    interval_cases z <;> omega
  have hor : c * 2 ^ (9 - z) % 2 ^ 32 ||| l / 2 ^ (z + 1) % 2 ^ 32 =
      c * 2 ^ (9 - z) + l / 2 ^ (z + 1) := by
    have h1 : c * 2 ^ (9 - z) < 2 ^ 32 := by interval_cases z <;> omega
    have h2 : l / 2 ^ (z + 1) < 2 ^ 32 := by interval_cases z <;> omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    have := Nat.shiftLeft_add_eq_or_of_lt (a := c) (b := l / 2 ^ (z + 1)) (i := 9 - z) hlt
    rw [Nat.shiftLeft_eq] at this
    exact this.symm
  rw [hor]
  have : 10 - (z + 1) = 9 - z := by omega
  rw [this]

/-- **A load's bytes**: the `n ≤ 8` bytes loaded are those in memory. -/
theorem bytes_load {env : Env} {k o n : Nat} {bs : List UInt8}
    (h : BytesAt env.mem0 (env.base k + BitVec.ofNat 64 o) bs) (hl : bs.length = n) (hn : n ≤ 8) :
    (List.range n).map (byteOf (env.load k o n)) = bs := by
  apply List.ext_getElem (by simp [hl])
  intro t h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [byteOf_load (by simpa using h1) hn, ← addr_add_add, h t h2]
  rfl

/-! ## Bytes written -/

theorem trunc_zext (w : Width) (hw : w.bits ≤ 32) (x : BitVec 64) :
    UnOp.apply .trunc w (UnOp.apply (.zext w) .W32 x) = ext w (low w x) := by
  simp only [UnOp.apply]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have e : Width.W32.bits = 32 := rfl
  have h1 : x.toNat % 2 ^ w.bits < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) hw)
  rw [toNat_low, toNat_ext, BitVec.toNat_setWidth, toNat_low, e,
    Nat.mod_eq_of_lt h1, Nat.mod_mod]

/-- **A narrow store of a zero-extended value** keeps the value's low bytes. -/
theorem bytes_tz (w : Width) (hw : w.bits ≤ 32) (x : BitVec 64) {t : Nat} (ht : t < w.bytes) :
    byteOf (UnOp.apply .trunc w (UnOp.apply (.zext w) .W32 x)) t = byteOf x t := by
  rw [trunc_zext w hw]
  exact InlineTh.byteOf_ext_low w x ht


theorem bytes_take4 (x : BitVec 64) :
    (List.range 4).map (byteOf x) = ((List.range 8).map (byteOf x)).take 4 := by
  rw [← List.map_take, List.take_range]
  rfl

theorem bytes_zero4 : (List.range 4).map (byteOf (BitVec.ofNat 64 0)) = be32 0 := by decide

theorem bytes_zero1 : (List.range 1).map (byteOf (BitVec.ofNat 64 0)) = [0] := by decide

theorem bytes_three1 : (List.range 1).map (byteOf (BitVec.ofNat 64 3)) = [3] := by decide

/-- **An address in its pieces**: the layer byte, the tree, the type, the key pair, the two
words. -/
theorem BytesAt.adrs {r : Run} {d : DataMem} {o : Nat} {t : UInt64} {kp w2 w3 : UInt32}
    (a0 : BytesAt d (r.off o) [0]) (a1 : BytesAt d (r.off (o + 1)) (be64 t))
    (a2 : BytesAt d (r.off (o + 9)) [3]) (a3 : BytesAt d (r.off (o + 10)) (be32 kp))
    (a4 : BytesAt d (r.off (o + 14)) (be32 w2)) (a5 : BytesAt d (r.off (o + 18)) (be32 w3)) :
    BytesAt d (r.off o) (0 :: (be64 t ++ (3 :: (be32 kp ++ (be32 w2 ++ be32 w3))))) := by
  have h : [0] ++ (be64 t ++ ([3] ++ (be32 kp ++ (be32 w2 ++ be32 w3)))) =
      0 :: (be64 t ++ (3 :: (be32 kp ++ (be32 w2 ++ be32 w3)))) := rfl
  rw [← h]
  exact BytesAt.cat a0 (BytesAt.cat a1 (BytesAt.cat a2 (BytesAt.cat a3 (BytesAt.cat a4 a5 rfl)
    rfl) rfl) rfl) rfl

/-- Tree `c`'s leaf index in the leaves' copy. -/
theorem wordAt_leaf {r : Run} {m : MachineData}
    (h : BytesAt m.dmem (r.off 16096) (Native.Keccak.wordsBytes (r.leaves.map Nat.toUInt64))) {c : Nat}
    (hc : c < 17) : r.WordAt m (16096 + 8 * c) (leafOf r c).toUInt64 := by
  have := BytesAt.slice h (8 * c) (8 * 1)
  rw [slice_wordsBytes, Run.off_add] at this
  have e : ((r.leaves.map Nat.toUInt64).drop c).take 1 = [(leafOf r c).toUInt64] := by
    have hl : c < (r.leaves.map Nat.toUInt64).length := by simp [length_leaves, hc]
    rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem hl, Option.toList_some,
      List.getElem_map, leafOf, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [length_leaves]; exact hc), Option.getD_some]
  rw [e] at this
  show BytesAt m.dmem (r.off (16096 + 8 * c)) (wordBytes (leafOf r c).toUInt64)
  simpa [Native.Keccak.wordsBytes] using this

/-- **A frame word loaded** by an environment load. -/
theorem env_load_word {env : Env} {o : Nat} {w : UInt64} {n : Nat} {r : Run}
    (hr : env.regions[0]? = some (r.base, n))
    (h : BytesAt env.mem0 (r.base + BitVec.ofNat 64 o) (wordBytes w)) :
    env.load 0 o 8 = w.toBitVec := by
  have hb : env.base 0 = r.base := by simp [Env.base, hr]
  rw [Env.load_of_bytesAt (NativeRustc.length_wordBytes _) (by rw [hb]; exact h),
    ofInt_ofBytes_wordBytes]

/-- The address of tree `c`'s opening computed from `R13`: the frame's byte `o` plus `220 c`. -/
theorem eval_openAddr [Kraken.Labels] {r : Run} (hpre : r.Pre) {c : Nat} {o : Nat}
    (ho : o + 220 * c ≤ 16936) (x : BitVec 64) (hx : x = BitVec.ofNat 64 c) :
    BinOp.apply .add .W64 (r.base + BitVec.ofInt 64 (o : Int))
      (BinOp.apply .mul .W64 x (BitVec.ofNat 64 220)) = r.off (o + 220 * c) := by
  subst hx
  have hb := r.base_toNat hpre
  have ho' := r.off_toNat hpre (a := o + 220 * c) ho
  apply BitVec.eq_of_toNat_eq
  rw [ho']
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    BitVec.ofInt_natCast]
  omega

end

end NativeRustcX64.SphincsVerifyProof.Fors.Tree
