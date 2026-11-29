module

public import X86.Pilot.Finalize
public import X86.Code.F.Keccak256_hash_from_state
public meta import X86.Code.F.Keccak256_hash_from_state
public meta import X86.Sym

/-!
# Pilot: `keccak256::hash_from_state`, an absorb loop and the padding

`hash_from_state(data, state)` (`crates/keccak256/src/lib.rs`): the state copied to the frame, each whole block of
`data` XORed in and permuted (`absorb (block_of block)`), then the last `len % 136` bytes padded and absorbed
(`final_block`, as `Hasher::finalize`), the digest the first four lanes. The digest at RDI, `data` at RSI with its
length in RDX, the state at RCX. The block count is a multiplication by a magic constant (`blocks_eq`). The loop
holds `Mid` at its head and at its exit; the tail reuses `Finalize`'s walk family (`Finalize.laneS`).
-/

namespace X86.Pilot.HashFromState

open X86.Sym X86.Model.Keccak X86.Code.F.Keccak256_hash_from_state
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.Finalize (kfL zS zS_eval laneS byteS kept4 xb1 xb128)

@[expose] public section

/-- The state at RCX (region 0), the frame from the calls' return address up (region 1). -/
def SA : SState := init [200, 552] [(.rcx, .ptr 0 0), (.rsp, .ptr 1 544)]
/-- The loop's head: the block (region 0), the frame (region 1). -/
def SL : SState := init [136, 552] [(.r14, .ptr 0 0), (.r13, .ptr 1 152), (.rsp, .ptr 1 8)]
/-- Back from the loop's `keccak_f`. -/
def SL2 : SState := init [552] [(.rsp, .ptr 0 8)]
/-- The tail: the frame. -/
def ST : SState := init [552] [(.rsp, .ptr 0 8)]
/-- Back from `memcpy`, `n` tail bytes. -/
def SP (n : Nat) : SState := init [552] [(.rsp, .ptr 0 8), (.r15, .lit n)]
/-- Back from the last `keccak_f`: the digest (region 0), the frame (region 1). -/
def SE : SState := init [32, 552] [(.rbx, .ptr 0 0), (.rsp, .ptr 1 8)]

sym_walk wA := run code jumps [36, 61] 0 SA
sym_walk wL := run code jumps [36, 61] 36 SL
sym_walk wL2 := run code jumps [36, 61] 59 SL2
sym_walk wT := run code jumps [] 61 ST
def wP (n : Nat) : Option (List Leaf) := run code jumps [] 73 (SP n)
sym_walk wE := run code jumps [] 85 SE

/-- `136 * (len / 136)` as the binary computes it. -/
def hiS : Sym := .bin .mulhi .W64 (.lit 17361641481138401521) (.reg .rdx)
def blkS : Sym := .bin .add .W64 (.bin .and .W64 hiS (.lit 18446744073709551488)) (.bin .mul .W64 (.bin .shr .W64 hiS (.lit 7)) (.lit 8))

def kept1 : List Reg64 := [.rbp]

theorem wA_ok : (wA.S0.reg .r12 == some (.bin .add .W64 (.reg .rsi) blkS) &&
    wA.S0.reg .r15 == some (.bin .sub .W64 (.reg .rdx) blkS) && wA.S0.reg .rbx == some (.reg .rdi) &&
    wA.S0.reg .rsp == some (.ptr 1 8) && wA.S0.reg .rbp == some (.reg .rbp) &&
    (List.range 25).all (fun j => loadSym wA.S0.mem 1 (152 + 8 * j) 8 == .load 0 (8 * j) 8) &&
    loadSym wA.S0.mem 1 504 8 == .reg .rbx && loadSym wA.S0.mem 1 512 8 == .reg .r12 &&
    loadSym wA.S0.mem 1 520 8 == .reg .r13 && loadSym wA.S0.mem 1 528 8 == .reg .r14 &&
    loadSym wA.S0.mem 1 536 8 == .reg .r15 && loadSym wA.S0.mem 1 544 8 == .load 1 544 8 &&
    writesWithin wA.S0 [(1, 152, 352), (1, 504, 544)] && wA.S0.regions == [200, 552] &&
    wA.S1.reg .r12 == some (.bin .add .W64 (.reg .rsi) blkS) &&
    wA.S1.reg .r15 == some (.bin .sub .W64 (.reg .rdx) blkS) && wA.S1.reg .rbx == some (.reg .rdi) &&
    wA.S1.reg .rsp == some (.ptr 1 8) && wA.S1.reg .rbp == some (.reg .rbp) &&
    wA.S1.reg .r14 == some (.reg .rsi) && wA.S1.reg .r13 == some (.ptr 1 152) &&
    (List.range 25).all (fun j => loadSym wA.S1.mem 1 (152 + 8 * j) 8 == .load 0 (8 * j) 8) &&
    loadSym wA.S1.mem 1 504 8 == .reg .rbx && loadSym wA.S1.mem 1 512 8 == .reg .r12 &&
    loadSym wA.S1.mem 1 520 8 == .reg .r13 && loadSym wA.S1.mem 1 528 8 == .reg .r14 &&
    loadSym wA.S1.mem 1 536 8 == .reg .r15 && loadSym wA.S1.mem 1 544 8 == .load 1 544 8 &&
    writesWithin wA.S1 [(1, 152, 352), (1, 504, 544)] && wA.S1.regions == [200, 552]) = true := by decide +kernel

theorem wL_ok : (wL.S0.reg .rdi == some (.ptr 1 152) && wL.S0.reg .r14 == some (.ptr 0 136) &&
    wL.S0.reg .rsp == some (.ptr 1 0) && wL.S0.reg .r13 == some (.ptr 1 152) &&
    ([.rbx, .rbp, .r12, .r15] : List Reg64).all (fun q => wL.S0.reg q == some (.reg q)) &&
    (List.range 25).all (fun j => loadSym wL.S0.mem 1 (152 + 8 * j) 8 ==
      if j < 17 then .bin .xor .W64 (.load 1 (152 + 8 * j) 8) (.load 0 (8 * j) 8) else .load 1 (152 + 8 * j) 8) &&
    writesWithin wL.S0 [(1, 0, 8), (1, 152, 352), (1, 360, 496)] && wL.S0.regions == [136, 552]) = true := by
  decide +kernel

theorem wL2_ok : (wL2.S0.reg .rsp == some (.ptr 0 8) && csOk wL2.S0 && wL2.S0.mem == []) = true := by
  decide +kernel

theorem wT_ok : (wT.S0.reg .rdi == some (.ptr 0 8) && wT.S0.reg .rsi == some (.reg .r12) &&
    wT.S0.reg .rdx == some (.reg .r15) && wT.S0.reg .rsp == some (.ptr 0 0) && csOk wT.S0 &&
    (List.range 17).all (fun q => loadSym wT.S0.mem 0 (8 + 8 * q) 8 ==
      if q < 16 then zS (.reg .mm0) (q % 4) else .lit 0) &&
    writesWithin wT.S0 [(0, 0, 144)] && wT.S0.regions == [552]) = true := by decide +kernel

/-- Count `n`'s tail walk reaches `keccak_f` with the final block XORed in. -/
def pOk (n : Nat) : Bool :=
  match wP n with
  | some [lf] => lf.stop == .call kfL 85 && lf.S.reg .rdi == some (.ptr 0 152) && lf.S.reg .rsp == some (.ptr 0 0) &&
      lf.S.reg .r15 == some (.lit n) && csOk' lf.S &&
      (List.range 25).all (fun j => loadSym lf.S.mem 0 (152 + 8 * j) 8 ==
        if j < 17 then .bin .xor .W64 (.load 0 (152 + 8 * j) 8) (laneS n j) else .load 0 (152 + 8 * j) 8) &&
      writesWithin lf.S [(0, 0, 352)] && lf.S.regions == [552]
  | _ => false
where csOk' (S : SState) : Bool := ([.rbx, .rbp, .r12, .r13, .r14] : List Reg64).all fun q => S.reg q == some (.reg q)

theorem p_ok : ∀ n < 136, pOk n = true := by decide +kernel

theorem wE_ok : (wE.S0.reg .rsp == some (.ptr 1 552) && wE.S0.reg .rbx == some (.load 1 504 8) &&
    wE.S0.reg .r12 == some (.load 1 512 8) && wE.S0.reg .r13 == some (.load 1 520 8) &&
    wE.S0.reg .r14 == some (.load 1 528 8) && wE.S0.reg .r15 == some (.load 1 536 8) &&
    wE.S0.reg .rbp == some (.reg .rbp) &&
    (List.range 4).all (fun j => loadSym wE.S0.mem 0 (8 * j) 8 == .load 1 (152 + 8 * j) 8) &&
    writesWithin wE.S0 [(0, 0, 32)] && wE.S0.regions == [32, 552]) = true := by decide +kernel

/-- The magic division: `mulhi` by `⌈2^71 / 136⌉`, shifted by 7, is the block count. -/
theorem div136 (len : Nat) (h : len < 2 ^ 64) : len * 17361641481138401521 / 2 ^ 64 / 128 = len / 136 := by
  omega

theorem and_mask (x : BitVec 64) : (x &&& 18446744073709551488#64).toNat = x.toNat / 128 * 128 := by
  rw [BitVec.toNat_and]
  show x.toNat &&& 18446744073709551488 = _
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show x.toNat / 128 * 128 = (x.toNat >>> 7) <<< 7 by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow], Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  rcases Nat.lt_or_ge i 64 with h | h
  · have hc : ∀ i < 64, Nat.testBit 18446744073709551488 i = decide (7 ≤ i) := by decide
    rw [hc i h]
    by_cases h7 : 7 ≤ i
    · simp [h7, Nat.add_sub_cancel' h7]
    · simp [h7]
  · have hx : x.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h))
    have hx' : x.toNat.testBit (7 + (i - 7)) = false := by rw [Nat.add_sub_cancel' (by omega)]; exact hx
    simp [hx, hx']

theorem hiS_eval [Labels] (E : Env) :
    (hiS.eval E).toNat = (E.regs .rdx).toNat * 17361641481138401521 / 2 ^ 64 := by
  simp only [hiS, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.unsigned, Width.bits, Int.shiftRight_eq_div_pow]
  have hx := (E.regs .rdx).isLt
  rw [show (17361641481138401521#64).toNat = 17361641481138401521 from rfl, ← Int.natCast_mul,
    ← Int.natCast_ediv, BitVec.ofInt_natCast,
    BitVec.toNat_ofNat]
  have hlt : 17361641481138401521 * (E.regs .rdx).toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by omega)
  rw [Nat.mod_eq_of_lt hlt, Nat.mul_comm]

theorem blkS_eval [Labels] (E : Env) : blkS.eval E = BitVec.ofNat 64 (136 * ((E.regs .rdx).toNat / 136)) := by
  have hx := (E.regs .rdx).isLt
  have hh := hiS_eval E
  have hd := div136 _ hx
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .add .W64 (BinOp.apply .and .W64 (hiS.eval E) (BitVec.ofNat 64 18446744073709551488))
    (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (hiS.eval E) (BitVec.ofNat 64 7)) (BitVec.ofNat 64 8))).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 7) = 7 from rfl]
  rw [BitVec.toNat_add, and_mask, BitVec.toNat_mul, show ∀ y : BitVec 64, y.ushiftRight 7 = y >>> 7 from fun _ => rfl,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hh]
  omega


def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def dataOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def lenOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def stOf (m : MachineData) : BitVec 64 := m.regs.get64 .rcx
/-- The whole blocks and the tail's length. -/
def nbOf (m : MachineData) : Nat := lenOf m / 136
def tlOf (m : MachineData) : Nat := lenOf m % 136

/-- Lane `j` of block `q`, little-endian. -/
def blk (m : MachineData) (q j : Nat) : BitVec 64 := word m.dmem (dataOf m + BitVec.ofNat 64 (136 * q + 8 * j))

/-- A block's lanes XORed into the rate. -/
def xorBlock (S : KeccakState) (b : Nat → BitVec 64) : KeccakState := Vector.ofFn fun j => UInt64.ofBitVec
  (if j.val < 17 then (lane S j.val).toBitVec ^^^ b j.val else (lane S j.val).toBitVec)

/-- The state after `q` whole blocks (`absorb (block_of block)` each). -/
def absorbN (m : MachineData) : Nat → KeccakState
  | 0 => lanesAt m.dmem (stOf m)
  | q + 1 => keccakF1600 (xorBlock (absorbN m q) (blk m q))

/-- Tail byte `i`, and byte `i` of its `final_block`. -/
def msgOf (m : MachineData) (i : Nat) : UInt8 := (m.dmem.get? (dataOf m + BitVec.ofNat 64 (136 * nbOf m + i))).getD 0
def padByte (m : MachineData) (i : Nat) : UInt8 :=
  (if i < tlOf m then msgOf m i else 0) ^^^ (if i = tlOf m then 1 else 0) ^^^ (if i = 135 then 128 else 0)
def tailLane (m : MachineData) (j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.ofBytes ((List.range 8).map fun t => padByte m (8 * j + t)))

/-- The state the digest is read from. -/
def final (m : MachineData) : KeccakState := keccakF1600 (xorBlock (absorbN m (nbOf m)) (tailLane m))

/-- The stack the function and its callees use: 832 bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 832
/-- The frame from the calls' return address up. -/
def Fr (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 288

/-- Where the frame keeps the callee-saved registers. -/
def slots : List (Reg64 × Nat) := [(.rbx, 504), (.r12, 512), (.r13, 520), (.r14, 528), (.r15, 536)]

section
variable [Host]

/-- The precondition: `data`, the state, the digest and the stack data memory, the stack apart from the rest, none
wrapping; the stack aligned and DF clear, as at a call; the round constants apart from the stack. -/
structure Pre (m : MachineData) : Prop where
  dMap : Mapped m.dmem (dataOf m) (lenOf m)
  dNw : NoWrap (dataOf m) (lenOf m)
  /-- The end of `data` is an address, as a Rust slice's is. -/
  dLt : (dataOf m).toNat + lenOf m < 2 ^ 64
  sMap : Mapped m.dmem (stOf m) 200
  sNw : NoWrap (stOf m) 200
  oMap : Mapped m.dmem (outOf m) 32
  oNw : NoWrap (outOf m) 32
  sp : 832 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 840
  fNw : NoWrap (F m) 840
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  dF : Apart (dataOf m) (lenOf m) (F m) 840
  sF : Apart (stOf m) 200 (F m) 840
  oF : Apart (outOf m) 32 (F m) 840
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcF : Apart (tbl rcL) 192 (F m) 840

/-- The postcondition: the digest the first four lanes of the state after every whole block and the final block;
every other byte as it was but the digest and the stack; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ j < 4, word m'.dmem (outOf m + BitVec.ofNat 64 (8 * j)) = (lane (final m) j).toBitVec) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) 32 p ∨ InRange (F m) 832 p) ∧ Saved m m'

/-- What the loop keeps, `q` blocks absorbed: the frame's state, the saves, the block end and the tail length. -/
structure Mid (m : MachineData) (q : Nat) (st : MachineState) : Prop where
  rsp : rspOf st.data = Fr m + BitVec.ofNat 64 8
  r12 : st.data.regs.get64 .r12 = dataOf m + BitVec.ofNat 64 (136 * nbOf m)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (tlOf m)
  rbx : st.data.regs.get64 .rbx = outOf m
  rbp : st.data.regs.get64 .rbp = m.regs.get64 .rbp
  lanes : ∀ j < 25, word st.data.dmem (Fr m + BitVec.ofNat 64 (152 + 8 * j)) = (lane (absorbN m q) j).toBitVec
  saves : ∀ p ∈ slots, word st.data.dmem (Fr m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1
  ret : word st.data.dmem (Fr m + BitVec.ofNat 64 544) = word m.dmem (rspOf m)
  frame : SameOutside m.dmem st.data.dmem (InRange (F m) 832)
  kept : Kept m.dmem st.data.dmem
  df : st.data.df = m.df

/-- The loop's head, `q` of the blocks absorbed. -/
structure Head (k : Nat) (m : MachineData) (q : Nat) (st : MachineState) : Prop extends Mid m q st where
  pc : st.pc = Host.addrOf (k + 36)
  lt : q < nbOf m
  r14 : st.data.regs.get64 .r14 = dataOf m + BitVec.ofNat 64 (136 * q)
  r13 : st.data.regs.get64 .r13 = Fr m + BitVec.ofNat 64 152

/-- The tail, every whole block absorbed. -/
structure Tail (k : Nat) (m : MachineData) (st : MachineState) : Prop extends Mid m (nbOf m) st where
  pc : st.pc = Host.addrOf (k + 61)

/-- The arithmetic every step needs from the precondition. -/
structure Nat' (m : MachineData) : Prop where
  hF : (F m).toNat = (rspOf m).toNat - 832
  hFr : (Fr m).toNat = (F m).toNat + 288
  hR : Fr m + BitVec.ofNat 64 544 = rspOf m

theorem nat' {m : MachineData} (hpre : Pre m) : Nat' m := by
  have f0 := hpre.fNw
  have hsp := hpre.sp
  unfold NoWrap at f0
  have hF : (F m).toNat = (rspOf m).toNat - 832 := by
    unfold F
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  refine ⟨hF, by unfold Fr; rw [toNat_add_ofNat _ _ (by omega)], ?_⟩
  unfold Fr
  rw [← add_ofNat_add]
  exact BitVec.sub_add_cancel _ _

/-- **The entry**: the state copied, the saves made, to the loop's head with no block absorbed, or to the tail when
`data` is shorter than a block. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => Head k m 0 st ∨ Tail k m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hF, hFr, hR⟩ := nat' hpre
  have s0 := hpre.sNw
  have f0 := hpre.fNw
  have sF := hpre.sF
  have hsp := hpre.sp
  unfold NoWrap at s0 f0
  unfold Apart at sF
  have hmFr : Mapped m.dmem (Fr m) 552 := hpre.fMap.shift (by omega)
  have hnFr : NoWrap (Fr m) 552 := hpre.fNw.shift (by omega) (by omega)
  have hsFr : Apart (stOf m) 200 (Fr m) 552 := by unfold Apart; omega
  let EA := Env.ofMachine m [(stOf m, 200), (Fr m, 552)] (fun _ => 0) 0
  have hwf : EA.WF := Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hmFr, hnFr⟩, trivial⟩ (by simp [EA, hsFr])
  have hm : Match EA SA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      hR.symm.trans (eval_ptr rfl 544).symm, trivial⟩ trivial trivial trivial
  have hblk : blkS.eval EA = BitVec.ofNat 64 (136 * nbOf m) := blkS_eval EA
  have hlen : (m.regs.get64 .rdx).toNat < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hr12 : (Sym.bin .add .W64 (.reg .rsi) blkS).eval EA = dataOf m + BitVec.ofNat 64 (136 * nbOf m) := by
    show BinOp.apply .add .W64 (m.regs.get64 .rsi) (blkS.eval EA) = _
    rw [hblk]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have hr15 : (Sym.bin .sub .W64 (.reg .rdx) blkS).eval EA = BitVec.ofNat 64 (tlOf m) := by
    show BinOp.apply .sub .W64 (m.regs.get64 .rdx) (blkS.eval EA) = _
    rw [hblk]
    simp only [BinOp.apply, low_W64, ext_W64]
    have hnb : 136 * nbOf m + tlOf m = (m.regs.get64 .rdx).toNat := by unfold nbOf tlOf lenOf; omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h12a, h15a⟩, hbxa⟩, hspa⟩, hbpa⟩, hlna⟩, s1a⟩, s2a⟩, s3a⟩, s4a⟩, s5a⟩, hreta⟩, hwwa⟩, hra⟩, h12b⟩, h15b⟩, hbxb⟩, hspb⟩, hbpb⟩, h14b⟩, h13b⟩, hlnb⟩, s1b⟩, s2b⟩, s3b⟩, s4b⟩, s5b⟩, hretb⟩, hwwb⟩, hrb⟩ := hok
  have mid : ∀ (S : SState) (st : MachineState), Match EA S st.data →
      S.reg .r12 = some (.bin .add .W64 (.reg .rsi) blkS) → S.reg .r15 = some (.bin .sub .W64 (.reg .rdx) blkS) →
      S.reg .rbx = some (.reg .rdi) → S.reg .rsp = some (.ptr 1 8) → S.reg .rbp = some (.reg .rbp) →
      (List.range 25).all (fun j => loadSym S.mem 1 (152 + 8 * j) 8 == .load 0 (8 * j) 8) = true →
      loadSym S.mem 1 504 8 = .reg .rbx → loadSym S.mem 1 512 8 = .reg .r12 → loadSym S.mem 1 520 8 = .reg .r13 →
      loadSym S.mem 1 528 8 = .reg .r14 → loadSym S.mem 1 536 8 = .reg .r15 →
      loadSym S.mem 1 544 8 = .load 1 544 8 → writesWithin S [(1, 152, 352), (1, 504, 544)] = true →
      S.regions = [200, 552] → Mid m 0 st := by
    intro S st hm' h12 h15 hbx hsp' hbp hln s1 s2 s3 s4 s5 hret hww hr
    have hw : ∀ o, o + 8 ≤ 552 → word st.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym S.mem 1 o 8).eval EA :=
      fun o ho => hm'.word hwf (r := 1) (by rw [hr]; rfl) rfl ho
    have hf := hm'.sameOutside_range hwf hww (r := 1) (sz := 552) (lo := 0) (hi := 544) rfl (hnFr.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf
    refine ⟨(hm'.regs .rsp _ hsp').trans (eval_ptr rfl 8), (hm'.regs .r12 _ h12).trans hr12,
      (hm'.regs .r15 _ h15).trans hr15, hm'.regs .rbx _ hbx, hm'.regs .rbp _ hbp, fun j hj => ?_, fun p hp => ?_, ?_,
      hf.mono fun q h => (show InRange (F m + BitVec.ofNat 64 288) 544 q from h).widen (by omega)
        (hpre.fNw.mono (by omega)) (by omega), hm'.kept hwf, hm'.df⟩
    · rw [hw _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hln j (List.mem_range.mpr hj)),
        show (Sym.load 0 (8 * j) 8).eval EA = word m.dmem (stOf m + BitVec.ofNat 64 (8 * j)) from
          load_eq (r := 0) rfl hpre.sMap (by omega)]
      show _ = (lane (lanesAt m.dmem (stOf m)) j).toBitVec
      rw [lanesAt, lane_ofFn hj, UInt64.toBitVec_ofBitVec]
    · simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · rw [hw 504 (by decide), s1]; rfl
      · rw [hw 512 (by decide), s2]; rfl
      · rw [hw 520 (by decide), s3]; rfl
      · rw [hw 528 (by decide), s4]; rfl
      · rw [hw 536 (by decide), s5]; rfl
    · rw [hw 544 (by decide), hret, ← hR]
      exact load_eq (r := 1) rfl hmFr (by decide)
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st ⟨hm', hc, hpc⟩ => .done _ (.inr ?_),
    fun st ⟨hm', hc, hpc⟩ => .done _ (.inl ?_), trivial⟩
  · have hmid := mid _ st hm' h12a h15a hbxa hspa hbpa hlna s1a s2a s3a s4a s5a hreta hwwa hra
    have h : CmpOp.apply .ult .W64 (m.regs.get64 .rdx) (BitVec.ofNat 64 136) = true := hc.1
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, Width.bits] at h
    have h0 : nbOf m = 0 := by unfold nbOf lenOf; omega
    exact ⟨h0 ▸ hmid, hpc⟩
  · have hmid := mid _ st hm' h12b h15b hbxb hspb hbpb hlnb s1b s2b s3b s4b s5b hretb hwwb hrb
    have h : CmpOp.apply .ult .W64 (m.regs.get64 .rdx) (BitVec.ofNat 64 136) = false := hc.1
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, Width.bits] at h
    exact ⟨hmid, hpc, by unfold nbOf lenOf; omega, (hm'.regs .r14 _ h14b).trans (by rw [Nat.mul_zero]; exact (BitVec.add_zero _).symm),
      (hm'.regs .r13 _ h13b).trans (eval_ptr rfl 152)⟩


/-- **One turn**: block `q` XORed into the rate and permuted, to the head with `q + 1` blocks absorbed or, the last
block done, to the tail. -/
theorem turn {k : Nat} (hp : Placed code k) (hkf : Spec (Labels.label kfL) Permute.Pre Permute.Post)
    {m : MachineData} (hpre : Pre m) {q : Nat} (st : MachineState) (hH : Head k m q st) :
    Eventually (step1 Host.exe) (fun st' => Head k m (q + 1) st' ∨ Tail k m st') st := by
  obtain ⟨hF, hFr, hR⟩ := nat' hpre
  have d0 := hpre.dNw
  have f0 := hpre.fNw
  have r0 := hpre.rcNw
  have dF := hpre.dF
  have rF := hpre.rcF
  have hsp := hpre.sp
  unfold NoWrap at d0 f0 r0
  unfold Apart at dF rF
  have hq := hH.lt
  have hdl := hpre.dLt
  have hnb : 136 * nbOf m ≤ lenOf m := by unfold nbOf; omega
  have hmFr : Mapped m.dmem (Fr m) 552 := hpre.fMap.shift (by omega)
  have hnFr : NoWrap (Fr m) 552 := hpre.fNw.shift (by omega) (by omega)
  have hFr8 : Fr m + BitVec.ofNat 64 152 = F m + BitVec.ofNat 64 440 := by unfold Fr; rw [← add_ofNat_add]
  obtain ⟨cur, hcur⟩ : ∃ c, c = dataOf m + BitVec.ofNat 64 (136 * q) := ⟨_, rfl⟩
  have hc0 : cur.toNat = (dataOf m).toNat + 136 * q := by rw [hcur, toNat_add_ofNat _ _ (by omega)]
  have hcFr : Apart cur 136 (Fr m) 552 := by unfold Apart; omega
  have hcNw : NoWrap cur 136 := by unfold NoWrap; omega
  have hk0 := hH.kept
  let EL := Env.ofMachine st.data [(cur, 136), (Fr m, 552)] (fun _ => 0) (Host.addrOf (k + 59)).toBitVec
  have hwf : EL.WF := Env.wf_of ⟨⟨hcur ▸ (hpre.dMap.shift (by omega)).of_kept hk0, hcNw⟩,
    ⟨hmFr.of_kept hk0, hnFr⟩, trivial⟩ (by simp [EL, hcFr])
  have hm : Match EL SL st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.r14.trans (hcur.symm.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm),
      hH.r13.trans (eval_ptr rfl 152).symm, hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hok := wL_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hdi, h14⟩, hsp1⟩, h13⟩, hkp⟩, hln⟩, hww⟩, hrL⟩ := hok
  have hkeep : ∀ r ∈ ([.rbx, .rbp, .r12, .r15] : List Reg64), wL.S0.reg r = some (.reg r) :=
    fun r hr => beq_iff_eq.mp (List.all_eq_true.mp hkp r hr)
  refine walk_then hp wL hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans (hm1.kept hwf)
  have hw1 : ∀ o, o + 8 ≤ 552 → word st1.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym wL.S0.mem 1 o 8).eval EL :=
    fun o ho => hm1.word hwf (r := 1) (by rw [hrL]; rfl) rfl ho
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (Fr m + BitVec.ofNat 64 0) (496 - 0)) :=
    hm1.sameOutside_range hwf hww (r := 1) (sz := 552) (lo := 0) (hi := 496) rfl (hnFr.mono (by omega)) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf1
  have hsp1' : rspOf st1.data = Fr m := (hm1.regs .rsp _ hsp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have ha1 : KeccakF.a st1.data = Fr m + BitVec.ofNat 64 152 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 152)
  have hG1 : Permute.G st1.data = F m := by
    unfold Permute.G
    rw [hsp1']
    unfold Fr
    exact BitVec.add_sub_cancel _ _
  have hlanes1 : ∀ j < 25, word st1.data.dmem (Fr m + BitVec.ofNat 64 (152 + 8 * j)) =
      if j < 17 then (lane (absorbN m q) j).toBitVec ^^^ blk m q j else (lane (absorbN m q) j).toBitVec := by
    intro j hj
    rw [hw1 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hln j (List.mem_range.mpr hj))]
    have hL1 : (Sym.load 1 (152 + 8 * j) 8).eval EL = (lane (absorbN m q) j).toBitVec :=
      (load_eq (r := 1) rfl (hmFr.of_kept hk0) (by omega)).trans (hH.lanes j hj)
    by_cases hj17 : j < 17
    · simp only [hj17, ↓reduceIte]
      show BinOp.apply .xor .W64 ((Sym.load 1 (152 + 8 * j) 8).eval EL) ((Sym.load 0 (8 * j) 8).eval EL) = _
      rw [hL1, show (Sym.load 0 (8 * j) 8).eval EL = word st.data.dmem (cur + BitVec.ofNat 64 (8 * j)) from
        load_eq (r := 0) rfl (hcur ▸ (hpre.dMap.shift (by omega)).of_kept hk0) (by omega),
        hH.frame.word fun i hi => by rw [hcur]; range_omega]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [blk, hcur, add_ofNat_add]
    · simp only [hj17, ↓reduceIte]
      exact hL1
  have hlan1 : lanesAt st1.data.dmem (Fr m + BitVec.ofNat 64 152) = xorBlock (absorbN m q) (blk m q) := by
    unfold lanesAt xorBlock
    exact congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec (by
      rw [← add_ofNat_add]
      exact hlanes1 j.val j.isLt))
  have hf01 := hH.frame.trans hf1
  have hpreK : Permute.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, ?_, ?_⟩ <;> try simp only [ha1, hG1]
    · exact (hmFr.shift (by omega)).of_kept hk1
    · exact hnFr.shift (by omega) (by omega)
    · rw [hsp1']; omega
    · exact (hpre.fMap.mono (by omega)).of_kept hk1
    · exact hpre.fNw.mono (by omega)
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact hpre.rcAt.of_sameOutside hf01 fun i hi => by rw [rcBytes_length] at hi; range_omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; omega
  refine call_leaf hpc1 hkf hpreK fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hout, hf2, hsv2⟩ := hQ
  simp only [ha1, hG1] at hf2
  simp only [KeccakF.A, ha1, hlan1] at hout
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv2.2.1
  have hsp2' : rspOf st2.data = Fr m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1'])
  let E2 := Env.ofMachine st2.data [(Fr m, 552)] (fun _ => 0) 0
  have hwf2 : E2.WF := Env.wf_of ⟨⟨hmFr.of_kept hk2, hnFr⟩, trivial⟩ (by simp [E2])
  have hm2 : Match E2 SL2 st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hok2 := wL2_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok2
  obtain ⟨⟨hsp3, hcs3⟩, hmem3⟩ := hok2
  have hr14 : st2.data.regs.get64 .r14 = dataOf m + BitVec.ofNat 64 (136 * (q + 1)) :=
    (hsv2.1 .r14 rfl).trans ((hm1.regs .r14 _ h14).trans ((eval_ptr rfl 136).trans (by
      rw [hcur, ← add_ofNat_add, show 136 * q + 136 = 136 * (q + 1) by omega])))
  have hr12 : st2.data.regs.get64 .r12 = dataOf m + BitVec.ofNat 64 (136 * nbOf m) :=
    (hsv2.1 .r12 rfl).trans ((hm1.regs .r12 _ (hkeep .r12 (by simp))).trans hH.r12)
  have hcond : (dataOf m + BitVec.ofNat 64 (136 * (q + 1)) == dataOf m + BitVec.ofNat 64 (136 * nbOf m)) =
      decide (q + 1 = nbOf m) := by
    by_cases h : q + 1 = nbOf m
    · rw [h]; simp
    · have hne : dataOf m + BitVec.ofNat 64 (136 * (q + 1)) ≠ dataOf m + BitVec.ofNat 64 (136 * nbOf m) := by
        intro he
        have := congrArg BitVec.toNat he
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
        omega
      simp [hne, h]
  have mid : ∀ st3 : MachineState, Match E2 wL2.S0 st3.data → Mid m (q + 1) st3 ∧
      st3.data.regs.get64 .r14 = dataOf m + BitVec.ofNat 64 (136 * (q + 1)) ∧
      st3.data.regs.get64 .r13 = Fr m + BitVec.ofNat 64 152 := by
    intro st3 hm3
    have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwf2 hmem3
    have hreg : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = st2.data.regs.get64 r :=
      fun r hr => hm3.calleeSaved hcs3 r hr
    have hold : ∀ r ∈ ([.rbx, .rbp, .r12, .r15] : List Reg64), st3.data.regs.get64 r = st.data.regs.get64 r := by
      intro r hr
      have hcs : calleeSaved r = true := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> rfl
      exact (hreg r hcs).trans ((hsv2.1 r hcs).trans (hm1.regs r _ (hkeep r hr)))
    have hfr : ∀ o, 496 ≤ o → o + 8 ≤ 552 →
        word st3.data.dmem (Fr m + BitVec.ofNat 64 o) = word st.data.dmem (Fr m + BitVec.ofNat 64 o) := by
      intro o h1 h2
      rw [hd3, hf2.word fun i hi => by range_omega, hf1.word fun i hi => by range_omega]
    refine ⟨⟨(hm3.regs .rsp _ hsp3).trans (eval_ptr rfl 8), (hreg .r12 rfl).trans hr12,
      (hold .r15 (by simp)).trans hH.r15, (hold .rbx (by simp)).trans hH.rbx, (hold .rbp (by simp)).trans hH.rbp,
      fun j hj => ?_, fun p hp => ?_, ?_, ?_, hd3 ▸ hk2, hm3.df.trans (hsv2.2.2.trans (hm1.df.trans hH.df))⟩,
      (hreg .r14 rfl).trans hr14, (hreg .r13 rfl).trans ((hsv2.1 .r13 rfl).trans ((hm1.regs .r13 _ h13).trans
        (eval_ptr rfl 152)))⟩
    · rw [hd3, add_ofNat_add]
      exact hout j hj
    · have hp' := hp
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rw [hfr p.2 (by rcases hp' with rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hp' with rfl | rfl | rfl | rfl | rfl <;> decide)]
      exact hH.saves p hp
    · rw [hfr 544 (by omega) (by omega)]
      exact hH.ret
    · intro p hp
      have hn2 : ¬(InRange (Fr m + BitVec.ofNat 64 152) 200 p ∨ InRange (F m) 288 p) := by
        rintro (h | h)
        · rw [hFr8] at h
          exact hp (h.widen (by omega) (hpre.fNw.mono (by omega)) (by omega))
        · exact hp (h.mono (by omega))
      have hn1 : ¬InRange (Fr m) 496 p := fun h => hp ((show InRange (F m + BitVec.ofNat 64 288) 496 p from h).widen
        (by omega) (hpre.fNw.mono (by omega)) (by omega))
      rw [hd3, hf2 p hn2, hf1 p hn1, hH.frame p hp]
  refine walk_then hp wL2 hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, hc, hpc3⟩ => .done _ (.inl ?_),
    fun st3 ⟨hm3, hc, hpc3⟩ => .done _ (.inr ?_), trivial⟩
  · obtain ⟨hmid, h14', h13'⟩ := mid st3 hm3
    have h : (!(CmpOp.apply .eq .W64 (st2.data.regs.get64 .r14) (st2.data.regs.get64 .r12))) = true := hc.1
    simp only [CmpOp.apply, low_W64, hr14, hr12, hcond, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact ⟨hmid, hpc3, by omega, h14', h13'⟩
  · obtain ⟨hmid, -, -⟩ := mid st3 hm3
    have h : (!(CmpOp.apply .eq .W64 (st2.data.regs.get64 .r14) (st2.data.regs.get64 .r12))) = false := hc.1
    simp only [CmpOp.apply, low_W64, hr14, hr12, hcond, Bool.not_eq_false', decide_eq_true_eq] at h
    exact ⟨h ▸ hmid, hpc3⟩


/-- **The tail**: the last bytes padded and absorbed, the digest written, the saves restored, the return. -/
theorem tail {k : Nat} (hp : Placed code k) (hkf : Spec (Labels.label kfL) Permute.Pre Permute.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hT : Tail k m st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data) st := by
  obtain ⟨hF, hFr, hR⟩ := nat' hpre
  have d0 := hpre.dNw
  have o0 := hpre.oNw
  have f0 := hpre.fNw
  have r0 := hpre.rcNw
  have dF := hpre.dF
  have oF := hpre.oF
  have rF := hpre.rcF
  have hsp := hpre.sp
  have hal := hpre.al
  have hdl := hpre.dLt
  unfold NoWrap at d0 o0 f0 r0
  unfold Apart at dF oF rF
  have hnt : 136 * nbOf m + tlOf m = lenOf m := by unfold nbOf tlOf; omega
  have htl : tlOf m < 136 := by unfold tlOf; omega
  have hmFr : Mapped m.dmem (Fr m) 552 := hpre.fMap.shift (by omega)
  have hnFr : NoWrap (Fr m) 552 := hpre.fNw.shift (by omega) (by omega)
  have hn832 : NoWrap (F m) 832 := hpre.fNw.mono (by omega)
  have hoFr : Apart (outOf m) 32 (Fr m) 552 := by unfold Apart; omega
  have hFr8 : Fr m + BitVec.ofNat 64 8 = F m + BitVec.ofNat 64 296 := by unfold Fr; rw [← add_ofNat_add]
  have hFr152 : Fr m + BitVec.ofNat 64 152 = F m + BitVec.ofNat 64 440 := by unfold Fr; rw [← add_ofNat_add]
  have hk0 := hT.kept
  let ET := Env.ofMachine st.data [(Fr m, 552)] (fun _ => 0) (Host.addrOf (k + 73)).toBitVec
  have hwf : ET.WF := Env.wf_of ⟨⟨hmFr.of_kept hk0, hnFr⟩, trivial⟩ (by simp [ET])
  have hm : Match ET ST st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hT.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hokT := wT_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hokT
  obtain ⟨⟨⟨⟨⟨⟨⟨hdiT, hsiT⟩, hdxT⟩, hspT⟩, hcsT⟩, hzT⟩, hwwT⟩, hrT⟩ := hokT
  refine walk_then hp wT hwf (by walk_ret) hT.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans (hm1.kept hwf)
  have hw1 : ∀ o, o + 8 ≤ 552 → word st1.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym wT.S0.mem 0 o 8).eval ET :=
    fun o ho => hm1.word hwf (r := 0) (by rw [hrT]; rfl) rfl ho
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (Fr m + BitVec.ofNat 64 0) (144 - 0)) :=
    hm1.sameOutside_range hwf hwwT (r := 0) (sz := 552) (lo := 0) (hi := 144) rfl (hnFr.mono (by omega)) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at hf1
  have hsp1 : rspOf st1.data = Fr m := (hm1.regs .rsp _ hspT).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hd1 : Memcpy.dst st1.data = Fr m + BitVec.ofNat 64 8 := (hm1.regs .rdi _ hdiT).trans (eval_ptr rfl 8)
  have hs1 : Memcpy.src st1.data = dataOf m + BitVec.ofNat 64 (136 * nbOf m) := (hm1.regs .rsi _ hsiT).trans hT.r12
  have hn1 : Memcpy.len st1.data = tlOf m := by
    unfold Memcpy.len reg
    rw [hm1.regs .rdx _ hdxT]
    show (st.data.regs.get64 .r15).toNat = _
    rw [hT.r15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show tlOf m < 2 ^ 64 by omega)]
  have hz1 : Memcpy.zone st1.data = F m + BitVec.ofNat 64 248 := by
    unfold Memcpy.zone
    rw [hsp1]
    unfold Fr
    rw [show BitVec.ofNat 64 288 = BitVec.ofNat 64 248 + BitVec.ofNat 64 40 from rfl, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hpreM : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hd1, hs1, hn1, hz1]
    · exact (hmFr.shift (by omega)).of_kept hk1
    · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact (hpre.dMap.shift (by omega)).of_kept hk1
    · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · exact (hpre.fMap.shift (by omega)).of_kept hk1
    · exact hpre.fNw.shift (by omega) (by omega)
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hsp1]; omega
    · exact hm1.df.trans (hT.df.trans hpre.df)
  refine call_leaf hpc1 hmc hpreM fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hbytes, _, hf2, hsv2⟩ := hQ
  simp only [hd1, hs1, hn1, hz1] at hbytes hf2
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv2.2.1
  have hbuf : ∀ i < 136, (st2.data.dmem.get? (Fr m + BitVec.ofNat 64 (8 + i))).getD 0 =
      if i < tlOf m then msgOf m i else 0 := by
    intro i hi
    rcases Nat.lt_or_ge i (tlOf m) with h | h
    · simp only [h, ↓reduceIte]
      have hb := congrArg (fun l => l[i]?) hbytes
      simp only [bytesOf, List.getElem?_map, List.getElem?_range h, Option.map_some, Option.some.injEq] at hb
      rw [add_ofNat_add, hb, add_ofNat_add (dataOf m) (136 * nbOf m) i |>.symm]
      unfold msgOf
      rw [hf1 _ fun hq => by revert hq; range_omega, hT.frame _ fun hq => by revert hq; range_omega]
    · simp only [show ¬i < tlOf m by omega, ↓reduceIte]
      rw [hf2 _ fun hq => by revert hq; range_omega]
      have hq := beq_iff_eq.mp (List.all_eq_true.mp hzT (i / 8) (List.mem_range.mpr (by omega)))
      have hw := hw1 (8 + 8 * (i / 8)) (by omega)
      rw [hq] at hw
      have h0 : (if i / 8 < 16 then zS (.reg .mm0) (i / 8 % 4) else Sym.lit 0).eval ET = 0 := by
        split
        · exact zS_eval _ _ _
        · rfl
      rw [h0] at hw
      have hmap : Mapped st1.data.dmem (Fr m + BitVec.ofNat 64 (8 + 8 * (i / 8))) 8 :=
        (hmFr.shift (by omega)).of_kept hk1
      rw [show Fr m + BitVec.ofNat 64 (8 + i) = Fr m + BitVec.ofNat 64 (8 + 8 * (i / 8)) + BitVec.ofNat 64 (i % 8) by
        rw [← add_ofNat_add]; congr 2; omega, get?_of_word hmap (Nat.mod_lt _ (by decide)), hw]
      simp [byteOf]
  have hreg1 : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr => hm1.calleeSaved hcsT r hr
  have hr15 : st2.data.regs.get64 .r15 = BitVec.ofNat 64 (tlOf m) :=
    (hsv2.1 .r15 rfl).trans ((hreg1 .r15 rfl).trans hT.r15)
  have hsp2' : rspOf st2.data = Fr m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1])
  have hok := p_ok (tlOf m) htl
  unfold pOk at hok
  split at hok
  next lf hlf =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨hstop, hdiP⟩, hspP⟩, h15P⟩, hcsP⟩, hlnP⟩, hwwP⟩, hrP⟩ := hok
    have hkeepP : ∀ r ∈ ([.rbx, .rbp, .r12, .r13, .r14] : List Reg64), lf.S.reg r = some (.reg r) :=
      fun r hr => beq_iff_eq.mp (List.all_eq_true.mp hcsP r hr)
    let EP := Env.ofMachine st2.data [(Fr m, 552)] (fun _ => 0) (Host.addrOf (k + 85)).toBitVec
    have hwf2 : EP.WF := Env.wf_of ⟨⟨hmFr.of_kept hk2, hnFr⟩, trivial⟩ (by simp [EP])
    have hm2 : Match EP (SP (tlOf m)) st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, hr15, trivial⟩ trivial trivial trivial
    refine walk_then hp hlf hwf2 ⟨show Stop.RetOk EP k lf.stop by rw [hstop]; rfl, trivial⟩ hpc2 hm2
      ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
    rw [hstop] at hpc3
    have hk3 : Kept m.dmem st3.data.dmem := hk2.trans (hm3.kept hwf2)
    have hw3 : ∀ o, o + 8 ≤ 552 → word st3.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym lf.S.mem 0 o 8).eval EP :=
      fun o ho => hm3.word hwf2 (r := 0) (by rw [hrP]; rfl) rfl ho
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (Fr m + BitVec.ofNat 64 0) (352 - 0)) :=
      hm3.sameOutside_range hwf2 hwwP (r := 0) (sz := 552) (lo := 0) (hi := 352) rfl (hnFr.mono (by omega))
        (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf3
    have hLB : ∀ o, o + 8 ≤ 552 → (Sym.load 0 o 8).eval EP = word st2.data.dmem (Fr m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl (hmFr.of_kept hk2) ho
    have hst2 : ∀ j < 25, word st2.data.dmem (Fr m + BitVec.ofNat 64 (152 + 8 * j)) =
        (lane (absorbN m (nbOf m)) j).toBitVec := fun j hj => by
      rw [hf2.word fun i hi => by range_omega, hf1.word fun i hi => by range_omega]
      exact hT.lanes j hj
    have hld : ∀ i < 136, (Sym.load 0 (8 + i) 1).eval EP =
        BitVec.ofNat 64 ((if i < tlOf m then msgOf m i else 0 : UInt8)).toNat := fun i hi => by
      rw [eval_load1 (r := 0) rfl (8 + i), hbuf i hi]
    have hbyte : ∀ i < 136, (byteS (tlOf m) i).eval EP = BitVec.ofNat 64 (padByte m i).toNat := by
      intro i hi
      have hx : ∀ (s : Sym) (u : UInt8), s.eval EP = BitVec.ofNat 64 u.toNat →
          (xorByteS s 1).eval EP = BitVec.ofNat 64 (u ^^^ 1).toNat ∧
          (xorByteS s 18446744073709551488).eval EP = BitVec.ofNat 64 (u ^^^ 128).toNat := fun s u h => by
        rw [eval_xorByteS, eval_xorByteS, h, xb1 _ u.toNat_lt, xb128 _ u.toNat_lt, UInt8.toNat_xor, UInt8.toNat_xor]
        exact ⟨rfl, rfl⟩
      unfold byteS padByte
      have h0 := hld i hi
      by_cases h1 : i = tlOf m <;> by_cases h2 : i = 135
      · simp only [eq_true h1, eq_true h2, ↓reduceIte]
        exact (hx _ _ (hx _ _ h0).1).2
      · simp only [eq_true h1, eq_false h2, ↓reduceIte, UInt8.xor_zero]
        exact (hx _ _ h0).1
      · simp only [eq_false h1, eq_true h2, ↓reduceIte, UInt8.xor_zero]
        exact (hx _ _ h0).2
      · simp only [eq_false h1, eq_false h2, ↓reduceIte, UInt8.xor_zero]
        exact h0
    have hbyteLt : ∀ i < 136, ((byteS (tlOf m) i).eval EP).toNat < 256 := fun i hi => by
      rw [hbyte i hi, BitVec.toNat_ofNat]
      have := (padByte m i).toNat_lt
      omega
    have hlane : ∀ j < 17, (laneS (tlOf m) j).eval EP = tailLane m j := by
      intro j hj
      unfold laneS tailLane
      split
      · rw [eval_chainS _ _ (fun b hb => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
          exact hbyteLt _ (by have := List.mem_range.mp ht; omega)), List.map_map]
        congr 2
        refine List.map_congr_left fun t ht => ?_
        have ht' := List.mem_range.mp ht
        simp only [Function.comp, hbyte _ (by omega : 8 * j + t < 136), BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by have := (padByte m (8 * j + t)).toNat_lt; omega), UInt8.ofNat_toNat]
      · rename_i hjn
        rw [hLB _ (by omega), word_eq ((hmFr.shift (by omega)).of_kept hk2)]
        congr 2
        refine List.map_congr_left fun t ht => ?_
        have ht' := List.mem_range.mp ht
        rw [← add_ofNat_add, show 8 + 8 * j + t = 8 + (8 * j + t) by omega, hbuf _ (by omega)]
        unfold padByte
        simp only [show ¬8 * j + t = tlOf m by omega, show ¬8 * j + t = 135 by omega, ↓reduceIte, UInt8.xor_zero]
    have hlan3 : lanesAt st3.data.dmem (Fr m + BitVec.ofNat 64 152) = xorBlock (absorbN m (nbOf m)) (tailLane m) := by
      unfold lanesAt xorBlock
      refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
      have hj := j.isLt
      rw [← add_ofNat_add, hw3 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hlnP j.val (List.mem_range.mpr hj))]
      by_cases hj17 : j.val < 17
      · simp only [hj17, ↓reduceIte]
        show BinOp.apply .xor .W64 ((Sym.load 0 (152 + 8 * j.val) 8).eval EP) ((laneS (tlOf m) j.val).eval EP) = _
        rw [hLB _ (by omega), hst2 _ hj, hlane _ hj17]
        rfl
      · simp only [hj17, ↓reduceIte]
        rw [hLB _ (by omega), hst2 _ hj]
    have hsp3 : rspOf st3.data = Fr m := (hm3.regs .rsp _ hspP).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have ha3 : KeccakF.a st3.data = Fr m + BitVec.ofNat 64 152 := (hm3.regs .rdi _ hdiP).trans (eval_ptr rfl 152)
    have hG3 : Permute.G st3.data = F m := by
      unfold Permute.G
      rw [hsp3]
      unfold Fr
      exact BitVec.add_sub_cancel _ _
    have hf03 := hT.frame.trans (hf1.trans (hf2.trans hf3))
    have hpreK : Permute.Pre st3.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, ?_, ?_⟩ <;> try simp only [ha3, hG3]
      · exact (hmFr.shift (by omega)).of_kept hk3
      · exact hnFr.shift (by omega) (by omega)
      · rw [hsp3]; omega
      · exact (hpre.fMap.mono (by omega)).of_kept hk3
      · exact hpre.fNw.mono (by omega)
      · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
      · exact hpre.rcAt.of_sameOutside hf03 fun i hi => by rw [rcBytes_length] at hi; range_omega
      · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
      · unfold Apart; omega
    refine call_leaf hpc3 hkf hpreK fun st4 hpc4 hsp4 hQ => ?_
    obtain ⟨hout, hf4, hsv4⟩ := hQ
    simp only [ha3, hG3] at hf4
    simp only [KeccakF.A, ha3, hlan3] at hout
    have hk4 : Kept m.dmem st4.data.dmem := hk3.trans hsv4.2.1
    have hsp4' : rspOf st4.data = Fr m + BitVec.ofNat 64 8 := hsp4.trans (by rw [hsp3])
    have hbx4 : st4.data.regs.get64 .rbx = outOf m :=
      (hsv4.1 .rbx rfl).trans ((hm3.regs .rbx _ (hkeepP .rbx (by simp))).trans ((hsv2.1 .rbx rfl).trans
        ((hreg1 .rbx rfl).trans hT.rbx)))
    let EE := Env.ofMachine st4.data [(outOf m, 32), (Fr m, 552)] (fun _ => 0) 0
    have hwf4 : EE.WF := Env.wf_of ⟨⟨hpre.oMap.of_kept hk4, hpre.oNw⟩, ⟨hmFr.of_kept hk4, hnFr⟩, trivial⟩
      (by simp [EE, hoFr])
    have hm4 : Match EE SE st4.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hbx4.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        hsp4'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    have hokE := wE_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hokE
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hspE, hbxE⟩, h12E⟩, h13E⟩, h14E⟩, h15E⟩, hbpE⟩, houtE⟩, hwwE⟩, hrE⟩ := hokE
    refine walk_then hp wE hwf4 (by walk_ret) hpc4 hm4 ⟨fun st5 ⟨hm5, _, hpc5⟩ => .done _ ?_, trivial⟩
    have hL4' : ∀ o, o + 8 ≤ 552 → (Sym.load 1 o 8).eval EE = word st4.data.dmem (Fr m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 1) rfl (hmFr.of_kept hk4) ho
    have hf5 : SameOutside st4.data.dmem st5.data.dmem (InRange (outOf m + BitVec.ofNat 64 0) (32 - 0)) :=
      hm5.sameOutside_range hwf4 hwwE (r := 0) (sz := 32) (lo := 0) (hi := 32) rfl hpre.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf5
    have hslot : ∀ o, 496 ≤ o → o + 8 ≤ 552 →
        word st4.data.dmem (Fr m + BitVec.ofNat 64 o) = word st.data.dmem (Fr m + BitVec.ofNat 64 o) := by
      intro o h1 h2
      rw [hf4.word fun i hi => by range_omega, hf3.word fun i hi => by range_omega,
        hf2.word fun i hi => by range_omega, hf1.word fun i hi => by range_omega]
    have hsave : ∀ (r : Reg64) (o : Nat), (r, o) ∈ slots →
        (Sym.load 1 o 8).eval EE = m.regs.get64 r := by
      intro r o hro
      have ho : 496 ≤ o ∧ o + 8 ≤ 552 := by
        simp only [slots, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hro
        rcases hro with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
      rw [hL4' o ho.2, hslot o ho.1 ho.2]
      exact hT.saves (r, o) hro
    have hpc5' : st5.pc = Int64.ofBitVec ((Sym.load 1 544 8).eval EE) := hpc5
    refine ⟨by rw [hpc5', hL4' 544 (by decide), hslot 544 (by omega) (by omega), hT.ret]; rfl,
      (hm5.regs .rsp _ hspE).trans ((eval_ptr rfl 552).trans (by rw [← hR, ← add_ofNat_add])), fun j hj => ?_, ?_, ?_⟩
    · rw [hm5.word hwf4 (r := 0) (by rw [hrE]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp houtE j (List.mem_range.mpr hj)), hL4' _ (by omega), add_ofNat_add]
      exact hout j (by omega)
    · refine (hT.frame.trans (hf1.trans (hf2.trans (hf3.trans (hf4.trans hf5))))).mono fun p h => ?_
      rcases h with h | h | (h | h) | h | (h | h) | h
      · exact .inr h
      · exact .inr ((show InRange (F m + BitVec.ofNat 64 288) 144 p from h).widen (by omega) hn832 (by omega))
      · rcases Nat.eq_zero_or_pos (tlOf m) with h0 | h0
        · rw [h0] at h
          exact absurd h (Nat.not_lt_zero _)
        · rw [hFr8] at h
          exact .inr (h.widen (by omega) hn832 h0)
      · exact .inr (h.widen (by omega) hn832 (by omega))
      · exact .inr ((show InRange (F m + BitVec.ofNat 64 288) 352 p from h).widen (by omega) hn832 (by omega))
      · rw [hFr152] at h
        exact .inr (h.widen (by omega) hn832 (by omega))
      · exact .inr (h.mono (by omega))
      · exact .inl h
    · refine ⟨fun r hr => ?_, hk4.trans (hm5.kept hwf4), hm5.df.trans (hsv4.2.2.trans (hm3.df.trans
        (hsv2.2.2.trans (hm1.df.trans hT.df))))⟩
      have hcases : r = .rbx ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 ∨ r = .rbp := by
        cases r <;> simp_all [calleeSaved]
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hm5.regs .rbx _ hbxE).trans (hsave .rbx 504 (by simp [slots]))
      · exact (hm5.regs .r12 _ h12E).trans (hsave .r12 512 (by simp [slots]))
      · exact (hm5.regs .r13 _ h13E).trans (hsave .r13 520 (by simp [slots]))
      · exact (hm5.regs .r14 _ h14E).trans (hsave .r14 528 (by simp [slots]))
      · exact (hm5.regs .r15 _ h15E).trans (hsave .r15 536 (by simp [slots]))
      · exact (hm5.regs .rbp _ hbpE).trans ((hsv4.1 .rbp rfl).trans ((hm3.regs .rbp _ (hkeepP .rbp (by simp))).trans
          ((hsv2.1 .rbp rfl).trans ((hreg1 .rbp rfl).trans hT.rbp))))
  next => exact absurd hok Bool.false_ne_true


/-- **The contract**: placed anywhere, `hash_from_state` returns the Keccak-256 digest of `data` from `state`. -/
theorem spec {k : Nat} (hp : Placed code k) (hkf : Spec (Labels.label kfL) Permute.Pre Permute.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st h => ?_
  have hT : Eventually (step1 Host.exe) (Tail k m) st := by
    rcases h with hH | hT
    · exact Sym.loop (Q := Tail k m) (fun j st => ∃ q, j = nbOf m - q ∧ Head k m q st)
        (fun _ st ⟨q, hj, hH⟩ => Eventually.mono (turn hp hkf hpre st hH) fun st' h =>
          h.elim (fun hH' => .inr ⟨nbOf m - (q + 1), by have := hH.lt; omega, q + 1, rfl, hH'⟩) fun hT => .inl hT)
        ⟨0, rfl, hH⟩
    · exact .done _ hT
  exact Eventually.bind hT fun st hT => tail hp hkf hmc hpre st hT

end

end

end X86.Pilot.HashFromState
