module

public import X86.Pilot.HashFromState
public import X86.Code.F.Update
public meta import X86.Code.F.Update
public meta import X86.Sym

/-!
# Pilot: `keccak256::Hasher::update`, the buffered absorb loop

`update(&mut self, data)` (`crates/keccak256/src/lib.rs`): while data remains, `take = min(136 - buf_len, len)` bytes
copied into the buffer (`memcpy`); a full buffer's 17 little-endian lanes XORed into the state and `keccak_f`, the
buffer emptied. `self` at RDI (the state at 0, the buffer at 200, its length at 336), `data` at RSI, its length in RDX;
RAX returns `self`. The binary enters the loop without testing the length (an empty turn copies nothing).

The contract states the stream `buf[..n] ++ data` (`msg`): the state absorbs its whole blocks (`absorbT`), the buffer
holds its tail. The loop's head holds `Head`; after `memcpy`, `AtM`.
-/

namespace X86.Pilot.HasherUpdate

open X86.Sym X86.Model.Keccak X86.Code.F.Update
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.Finalize (kfL)
open X86.Pilot.HashFromState (xorBlock)

@[expose] public section

/-- At the entry: `self` (region 0), the frame from the calls' return address up (region 1). -/
def SA : SState := init [344, 200] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 192)]
/-- In the loop: the same regions, `self` in R14, its buffer in R13. -/
def SL : SState := init [344, 200] [(.r14, .ptr 0 0), (.r13, .ptr 0 200), (.rsp, .ptr 1 8)]

-- To the loop's head.
sym_walk wA := run code jumps [25] 0 SA
-- The head to `memcpy`.
sym_walk wL := run code jumps [25] 25 SL
-- Back from `memcpy`: the head, the return, or a full buffer to `keccak_f`.
sym_walk wM := run code jumps [25] 39 SL
-- Back from `keccak_f`: the head or the return.
sym_walk wK := run code jumps [25] 18 SL

/-- `take`: `min(136 - buf_len, len)`. -/
def takeS : Sym := .ite (SBool.not (SBool.cmp .ult .W64 (.bin .sub .W64 (.lit 136) (.reg .rdi)) (.reg .rbx)))
  (.reg .rbx) (.bin .sub .W64 (.lit 136) (.reg .rdi))

/-- Lane `j` of the state as the walk to `keccak_f` leaves it. -/
def laneX (j : Nat) : Sym :=
  if j < 17 then .bin .xor .W64 (.load 0 (8 * j) 8) (.load 0 (200 + 8 * j) 8) else .load 0 (8 * j) 8

/-- The remaining count after the turn. -/
def remS : Sym := .bin .sub .W64 (.reg .rbx) (.reg .r12)

theorem wA_ok : (wA.S0.reg .rbx == some (.reg .rdx) && wA.S0.reg .rdi == some (.load 0 336 8) &&
    wA.S0.reg .r13 == some (.ptr 0 200) && wA.S0.reg .r14 == some (.ptr 0 0) && wA.S0.reg .r15 == some (.reg .rsi) &&
    wA.S0.reg .rbp == some (.reg .rbp) && wA.S0.reg .rsp == some (.ptr 1 8) &&
    loadSym wA.S0.mem 1 152 8 == .reg .rbx && loadSym wA.S0.mem 1 160 8 == .reg .r12 &&
    loadSym wA.S0.mem 1 168 8 == .reg .r13 && loadSym wA.S0.mem 1 176 8 == .reg .r14 &&
    loadSym wA.S0.mem 1 184 8 == .reg .r15 && writesWithin wA.S0 [(0, 0, 0), (1, 152, 192)] &&
    wA.S0.regions == [344, 200]) = true := by decide +kernel

theorem wL_ok : (wL.S2.reg .rdi == some (.bin .add .W64 (.ptr 0 200) (.reg .rdi)) &&
    wL.S2.reg .rsi == some (.reg .r15) && wL.S2.reg .rdx == some takeS && wL.S2.reg .r12 == some takeS &&
    wL.S2.reg .rbx == some (.reg .rbx) && wL.S2.reg .r13 == some (.ptr 0 200) && wL.S2.reg .r14 == some (.ptr 0 0) &&
    wL.S2.reg .r15 == some (.reg .r15) && wL.S2.reg .rbp == some (.reg .rbp) && wL.S2.reg .rsp == some (.ptr 1 0) &&
    writesWithin wL.S2 [(0, 0, 0), (1, 0, 8)] && wL.S2.regions == [344, 200]) = true := by decide +kernel

/-- A return leaf: RAX `self`, the saves popped, RSP past the return address. -/
def retOk (S : SState) : Bool :=
  S.reg .rax == some (.ptr 0 0) && S.reg .rbx == some (.load 1 152 8) && S.reg .r12 == some (.load 1 160 8) &&
    S.reg .r13 == some (.load 1 168 8) && S.reg .r14 == some (.load 1 176 8) && S.reg .r15 == some (.load 1 184 8) &&
    S.reg .rbp == some (.reg .rbp) && S.reg .rsp == some (.ptr 1 200) && S.regions == [344, 200]

/-- A head leaf: the loop's registers. -/
def headOk (S : SState) (rdi : Sym) : Bool :=
  S.reg .rbx == some remS && S.reg .rdi == some rdi && S.reg .r13 == some (.ptr 0 200) &&
    S.reg .r14 == some (.ptr 0 0) && S.reg .r15 == some (.bin .add .W64 (.reg .r12) (.reg .r15)) &&
    S.reg .rbp == some (.reg .rbp) && S.reg .rsp == some (.ptr 1 8) && S.regions == [344, 200]

def blenS : Sym := .bin .add .W64 (.reg .r12) (.load 0 336 8)

theorem wM_ok : (retOk wM.S0 && loadSym wM.S0.mem 0 336 8 == blenS && writesWithin wM.S0 [(0, 336, 344), (1, 0, 0)] &&
    headOk wM.S1 blenS && loadSym wM.S1.mem 0 336 8 == blenS && writesWithin wM.S1 [(0, 336, 344), (1, 0, 0)] &&
    wM.S2.reg .rdi == some (.ptr 0 0) && wM.S2.reg .rbx == some (.reg .rbx) && wM.S2.reg .r12 == some (.reg .r12) &&
    wM.S2.reg .r13 == some (.ptr 0 200) && wM.S2.reg .r14 == some (.ptr 0 0) && wM.S2.reg .r15 == some (.reg .r15) &&
    wM.S2.reg .rbp == some (.reg .rbp) && wM.S2.reg .rsp == some (.ptr 1 0) &&
    (List.range 25).all (fun j => loadSym wM.S2.mem 0 (8 * j) 8 == laneX j) &&
    loadSym wM.S2.mem 1 152 8 == .load 1 152 8 && loadSym wM.S2.mem 1 160 8 == .load 1 160 8 &&
    loadSym wM.S2.mem 1 168 8 == .load 1 168 8 && loadSym wM.S2.mem 1 176 8 == .load 1 176 8 &&
    loadSym wM.S2.mem 1 184 8 == .load 1 184 8 && loadSym wM.S2.mem 1 192 8 == .load 1 192 8 &&
    loadSym wM.S2.mem 0 336 8 == blenS &&
    writesWithin wM.S2 [(0, 0, 344), (1, 0, 144)] && wM.S2.regions == [344, 200]) = true := by decide +kernel

theorem wK_ok : (retOk wK.S0 && loadSym wK.S0.mem 0 336 8 == .lit 0 && writesWithin wK.S0 [(0, 336, 344), (1, 0, 0)] &&
    headOk wK.S1 (.lit 0) && loadSym wK.S1.mem 0 336 8 == .lit 0 &&
    writesWithin wK.S1 [(0, 336, 344), (1, 0, 0)]) = true := by decide +kernel

def selfOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def dataOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def lenOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- The buffered length. -/
def nOf (m : MachineData) : Nat := (word m.dmem (selfOf m + BitVec.ofNat 64 336)).toNat
/-- The stack the function and its callees use: 480 bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 480
/-- The frame from the calls' return address up. -/
def Fr (m : MachineData) : BitVec 64 := F m + BitVec.ofNat 64 288

/-- Byte `i` of the stream `buf[..n] ++ data`. -/
def msg (m : MachineData) (i : Nat) : UInt8 :=
  if i < nOf m then (m.dmem.get? (selfOf m + BitVec.ofNat 64 (200 + i))).getD 0
  else (m.dmem.get? (dataOf m + BitVec.ofNat 64 (i - nOf m))).getD 0
/-- Lane `j` of the stream's block `t`, little-endian (`block_of`). -/
def blockLane (m : MachineData) (t j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (Nat.ofBytes ((List.range 8).map fun u => msg m (136 * t + 8 * j + u)))
/-- The state after the stream's first `t` blocks (`absorb` each). -/
def absorbT (m : MachineData) : Nat → KeccakState
  | 0 => lanesAt m.dmem (selfOf m)
  | t + 1 => keccakF1600 (xorBlock (absorbT m t) (blockLane m t))
/-- The stream's length. -/
def totOf (m : MachineData) : Nat := nOf m + lenOf m
/-- A turn's `take`. -/
def tk (m : MachineData) (c b : Nat) : Nat := min (136 - b) (lenOf m - c)


/-- The bound checks before `memcpy` never trap: the first. -/
def trapAS : SBool := SBool.and (SBool.not (SBool.cmp .ult .W64 (.reg .rdi) (.bin .add .W64 takeS (.reg .rdi))))
  (SBool.not (SBool.cmp .eq .W64 (.reg .rdi) (.bin .add .W64 takeS (.reg .rdi))))
/-- The second. -/
def trapBS : SBool := SBool.not (SBool.cmp .ult .W64 (.bin .add .W64 takeS (.reg .rdi)) (.lit 137))
/-- Nothing left after the turn. -/
def remZS : SBool := SBool.cmp .eq .W64 (.bin .and .W64 remS remS) (.lit 0)
/-- The buffer not full after the turn. -/
def fullS : SBool := SBool.not (SBool.cmp .eq .W64 blenS (.lit 136))

theorem takeS_eval [Labels] {E : Env} {b rem : Nat} (hdi : E.regs .rdi = BitVec.ofNat 64 b)
    (hbx : E.regs .rbx = BitVec.ofNat 64 rem) (hb : b < 136) (hr : rem < 2 ^ 64) :
    takeS.eval E = BitVec.ofNat 64 (min (136 - b) rem) := by
  have hsub : (Sym.bin .sub .W64 (.lit 136) (.reg .rdi)).eval E = BitVec.ofNat 64 (136 - b) := by
    show BinOp.apply .sub .W64 (BitVec.ofNat 64 136) (E.regs .rdi) = _
    rw [hdi]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
    omega
  have hc : (SBool.not (SBool.cmp .ult .W64 (.bin .sub .W64 (.lit 136) (.reg .rdi)) (.reg .rbx))).eval E =
      !decide (136 - b < rem) := by
    show (!CmpOp.apply .ult .W64 ((Sym.bin .sub .W64 (.lit 136) (.reg .rdi)).eval E) (E.regs .rbx)) = _
    rw [hsub, hbx]
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 136 - b < 2 ^ 64 by omega), Nat.mod_eq_of_lt hr]
  show (if (SBool.not (SBool.cmp .ult .W64 (.bin .sub .W64 (.lit 136) (.reg .rdi)) (.reg .rbx))).eval E then
    E.regs .rbx else (Sym.bin .sub .W64 (.lit 136) (.reg .rdi)).eval E) = _
  rw [hc, hsub, hbx]
  by_cases h : 136 - b < rem
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte, Nat.min_eq_right (show rem ≤ 136 - b by omega)]

theorem trap_false [Labels] {E : Env} {b v : Nat} (hdi : E.regs .rdi = BitVec.ofNat 64 b)
    (ht : takeS.eval E = BitVec.ofNat 64 v) (h : b + v ≤ 136) : trapAS.eval E = false ∧ trapBS.eval E = false := by
  have e1 : (Sym.bin .add .W64 takeS (.reg .rdi)).eval E = BitVec.ofNat 64 (b + v) := by
    show BinOp.apply .add .W64 (takeS.eval E) (E.regs .rdi) = _
    rw [ht, hdi]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add, Nat.add_comm]
  constructor
  · show (!CmpOp.apply .ult .W64 (E.regs .rdi) ((Sym.bin .add .W64 takeS (.reg .rdi)).eval E) &&
      !CmpOp.apply .eq .W64 (E.regs .rdi) ((Sym.bin .add .W64 takeS (.reg .rdi)).eval E)) = false
    rw [e1, hdi]
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
    by_cases h0 : v = 0
    · subst h0
      simp
    · have : b % 2 ^ 64 < (b + v) % 2 ^ 64 := by omega
      simp [this]
  · show (!CmpOp.apply .ult .W64 ((Sym.bin .add .W64 takeS (.reg .rdi)).eval E) (BitVec.ofNat 64 137)) = false
    rw [e1]
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
    have : (b + v) % 2 ^ 64 < 137 % 2 ^ 64 := by omega
    simp [this]

theorem remS_eval [Labels] {E : Env} {rem v : Nat} (hbx : E.regs .rbx = BitVec.ofNat 64 rem)
    (h12 : E.regs .r12 = BitVec.ofNat 64 v) (h1 : v ≤ rem) (h2 : rem < 2 ^ 64) :
    remS.eval E = BitVec.ofNat 64 (rem - v) := by
  show BinOp.apply .sub .W64 (E.regs .rbx) (E.regs .r12) = _
  rw [hbx, h12]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
  omega

theorem remZ_eval [Labels] {E : Env} {rem v : Nat} (hbx : E.regs .rbx = BitVec.ofNat 64 rem)
    (h12 : E.regs .r12 = BitVec.ofNat 64 v) (h1 : v ≤ rem) (h2 : rem < 2 ^ 64) :
    remZS.eval E = decide (rem = v) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (remS.eval E) (remS.eval E)) (BitVec.ofNat 64 0) = _
  rw [remS_eval hbx h12 h1 h2]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  by_cases h : rem = v
  · subst h
    simp
  · have hne : BitVec.ofNat 64 (rem - v) ≠ BitVec.ofNat 64 0 := fun h' => h (by
      have := congrArg BitVec.toNat h'
      simp only [BitVec.toNat_ofNat] at this
      omega)
    simp [hne, h]

theorem blenS_eval [Labels] {E : Env} {b v : Nat} (h12 : E.regs .r12 = BitVec.ofNat 64 v)
    (hl : (Sym.load 0 336 8).eval E = BitVec.ofNat 64 b) : blenS.eval E = BitVec.ofNat 64 (b + v) := by
  show BinOp.apply .add .W64 (E.regs .r12) ((Sym.load 0 336 8).eval E) = _
  rw [h12, hl]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add, Nat.add_comm]

theorem full_eval [Labels] {E : Env} {b v : Nat} (h12 : E.regs .r12 = BitVec.ofNat 64 v)
    (hl : (Sym.load 0 336 8).eval E = BitVec.ofNat 64 b) (h : b + v ≤ 136) :
    fullS.eval E = !decide (b + v = 136) := by
  show (!CmpOp.apply .eq .W64 (blenS.eval E) (BitVec.ofNat 64 136)) = _
  rw [blenS_eval h12 hl]
  simp only [CmpOp.apply, low_W64]
  by_cases h' : b + v = 136
  · rw [h']
    simp
  · have hne : BitVec.ofNat 64 (b + v) ≠ BitVec.ofNat 64 136 := fun h'' => h' (by
      have := congrArg BitVec.toNat h''
      simp only [BitVec.toNat_ofNat] at this
      omega)
    simp [hne, h']

theorem lanesAt_eq {d : DataMem} {p : BitVec 64} {S : KeccakState}
    (h : ∀ j < 25, word d (p + BitVec.ofNat 64 (8 * j)) = (lane S j).toBitVec) : lanesAt d p = S := by
  apply Vector.ext
  intro j hj
  rw [← lane_eq hj, ← lane_eq hj]
  unfold lanesAt
  rw [lane_ofFn hj, h j hj, UInt64.ofBitVec_toBitVec]

section
variable [Host]

/-- The precondition: fewer than 136 bytes buffered; `self`, `data` and the stack data memory, apart, not wrapping; the
stack aligned and DF clear, as at a call; the round constants, apart from `self` and the stack. -/
structure Pre (m : MachineData) : Prop where
  n136 : nOf m < 136
  sMap : Mapped m.dmem (selfOf m) 344
  sNw : NoWrap (selfOf m) 344
  dMap : Mapped m.dmem (dataOf m) (lenOf m)
  dNw : NoWrap (dataOf m) (lenOf m)
  dLt : (dataOf m).toNat + lenOf m < 2 ^ 64
  sp : 480 ≤ (rspOf m).toNat
  fMap : Mapped m.dmem (F m) 488
  fNw : NoWrap (F m) 488
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  sd : Apart (selfOf m) 344 (dataOf m) (lenOf m)
  sF : Apart (selfOf m) 344 (F m) 488
  dF : Apart (dataOf m) (lenOf m) (F m) 488
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcS : Apart (tbl rcL) 192 (selfOf m) 344
  rcF : Apart (tbl rcL) 192 (F m) 488

/-- The postcondition: the state the stream's whole blocks absorbed, the buffer its tail and its length the tail's;
RAX `self`; every other byte as it was but `self` and the stack; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ j < 25, word m'.dmem (selfOf m + BitVec.ofNat 64 (8 * j)) = (lane (absorbT m (totOf m / 136)) j).toBitVec) ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 (totOf m % 136) ∧
    (∀ i < totOf m % 136, (m'.dmem.get? (selfOf m + BitVec.ofNat 64 (200 + i))).getD 0 =
      msg m (136 * (totOf m / 136) + i)) ∧
    m'.regs.get64 .rax = selfOf m ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (selfOf m) 344 p ∨ InRange (F m) 480 p) ∧ Saved m m'

/-- The return. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- What every point keeps: the lanes `S`, the length word `bl`, the buffer's first `nb` bytes those of the stream's
block `t`; the frame, the saves, RBP, DF. -/
structure Mem (m : MachineData) (S : KeccakState) (t bl nb : Nat) (d : MachineData) : Prop where
  lanes : ∀ j < 25, word d.dmem (selfOf m + BitVec.ofNat 64 (8 * j)) = (lane S j).toBitVec
  blen : word d.dmem (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 bl
  buf : ∀ i < nb, (d.dmem.get? (selfOf m + BitVec.ofNat 64 (200 + i))).getD 0 = msg m (136 * t + i)
  frame : SameOutside m.dmem d.dmem (fun p => InRange (selfOf m) 344 p ∨ InRange (F m) 480 p)
  kept : Kept m.dmem d.dmem
  s152 : word d.dmem (Fr m + BitVec.ofNat 64 152) = m.regs.get64 .rbx
  s160 : word d.dmem (Fr m + BitVec.ofNat 64 160) = m.regs.get64 .r12
  s168 : word d.dmem (Fr m + BitVec.ofNat 64 168) = m.regs.get64 .r13
  s176 : word d.dmem (Fr m + BitVec.ofNat 64 176) = m.regs.get64 .r14
  s184 : word d.dmem (Fr m + BitVec.ofNat 64 184) = m.regs.get64 .r15
  rbp : d.regs.get64 .rbp = m.regs.get64 .rbp
  df : d.df = m.df

/-- The loop's head: `t` blocks absorbed, `c` bytes of `data` consumed, `b` buffered. -/
structure Head (k : Nat) (m : MachineData) (t c b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 25)
  cle : c ≤ lenOf m
  b136 : b < 136
  tot : nOf m + c = 136 * t + b
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 b
  r15 : st.data.regs.get64 .r15 = dataOf m + BitVec.ofNat 64 c
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (lenOf m - c)
  r14 : st.data.regs.get64 .r14 = selfOf m
  r13 : st.data.regs.get64 .r13 = selfOf m + BitVec.ofNat 64 200
  rsp : rspOf st.data = Fr m + BitVec.ofNat 64 8
  mem : Mem m (absorbT m t) t b b st.data

/-- Back from `memcpy`: the turn's bytes in the buffer. -/
structure AtM (k : Nat) (m : MachineData) (t c b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 39)
  cle : c ≤ lenOf m
  b136 : b < 136
  tot : nOf m + c = 136 * t + b
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (tk m c b)
  r15 : st.data.regs.get64 .r15 = dataOf m + BitVec.ofNat 64 c
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (lenOf m - c)
  r14 : st.data.regs.get64 .r14 = selfOf m
  r13 : st.data.regs.get64 .r13 = selfOf m + BitVec.ofNat 64 200
  rsp : rspOf st.data = Fr m + BitVec.ofNat 64 8
  mem : Mem m (absorbT m t) t b (b + tk m c b) st.data

/-- The bounds the proofs use, on `toNat`. -/
structure Geo (m : MachineData) : Prop where
  s0 : (selfOf m).toNat + 344 ≤ 2 ^ 64
  f0 : (F m).toNat + 488 ≤ 2 ^ 64
  fr : (F m).toNat + 480 = (rspOf m).toNat
  d0 : (dataOf m).toNat + lenOf m < 2 ^ 64
  sF : (selfOf m).toNat + 344 ≤ (F m).toNat ∨ (F m).toNat + 488 ≤ (selfOf m).toNat
  sd : (selfOf m).toNat + 344 ≤ (dataOf m).toNat ∨ (dataOf m).toNat + lenOf m ≤ (selfOf m).toNat
  dF : (dataOf m).toNat + lenOf m ≤ (F m).toNat ∨ (F m).toNat + 488 ≤ (dataOf m).toNat
  frN : (Fr m).toNat = (F m).toNat + 288
  len : lenOf m < 2 ^ 64

theorem geo {m : MachineData} (hpre : Pre m) : Geo m := by
  have hs := hpre.sp
  have f0 := hpre.fNw
  unfold NoWrap at f0
  have hF : (F m).toNat + 480 = (rspOf m).toNat := by
    unfold F
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  exact ⟨hpre.sNw, f0, hF, hpre.dLt, hpre.sF, hpre.sd, hpre.dF, by unfold Fr; rw [toNat_add_ofNat _ _ (by omega)],
    (m.regs.get64 .rdx).isLt⟩

omit [Host] in
theorem fr_add (m : MachineData) : Fr m + BitVec.ofNat 64 192 = rspOf m := by
  unfold Fr F
  rw [← add_ofNat_add]
  exact BitVec.sub_add_cancel _ _

/-- The loop's environment. -/
abbrev EL (m d : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(selfOf m, 344), (Fr m, 200)] (fun _ => 0) ret

theorem wf_EL {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (ret : BitVec 64) : (EL m d ret).WF := by
  obtain ⟨s0, f0, _, _, sF, _, _, frN, _⟩ := geo hpre
  have hap : Apart (selfOf m) 344 (Fr m) 200 := by unfold Apart; omega
  exact Env.wf_of ⟨⟨hpre.sMap.of_kept hk, hpre.sNw⟩, ⟨(hpre.fMap.shift (by omega)).of_kept hk,
    hpre.fNw.shift (by omega) (by omega)⟩, trivial⟩ (by simp [hap])

theorem match_SL {m d : MachineData} {ret : BitVec 64} (h14 : d.regs.get64 .r14 = selfOf m)
    (h13 : d.regs.get64 .r13 = selfOf m + BitVec.ofNat 64 200) (hsp : rspOf d = Fr m + BitVec.ofNat 64 8) :
    Match (EL m d ret) SL d :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h14.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
    h13.trans (eval_ptr rfl 200).symm, hsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial

/-- A leaf's writes in `self`'s `lo0..hi0` and the frame's `lo1..hi1`. -/
theorem frame2 {m d : MachineData} (hpre : Pre m) {ret : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (EL m d ret) S st.data) (hwf : (EL m d ret).WF) {lo0 hi0 lo1 hi1 : Nat}
    (hww : writesWithin S [(0, lo0, hi0), (1, lo1, hi1)] = true) (h0 : hi0 ≤ 344) (h1 : hi1 ≤ 200) :
    SameOutside d.dmem st.data.dmem (fun p => InRange (selfOf m + BitVec.ofNat 64 lo0) (hi0 - lo0) p ∨
      InRange (Fr m + BitVec.ofNat 64 lo1) (hi1 - lo1) p) := by
  obtain ⟨s0, f0, _, _, _, _, _, frN, _⟩ := geo hpre
  refine (hm.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hbq, hq1, hq2⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [EL, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
    obtain ⟨rfl, rfl⟩ := hbq
    dsimp only at hq1 hq2
    exact .inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
      ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
  · simp only [EL, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hbq
    obtain ⟨rfl, rfl⟩ := hbq
    dsimp only at hq1 hq2
    exact .inr ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
      ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)

omit [Host] in
/-- A byte of part of a range, the part possibly empty. -/
theorem widen0 {a p : BitVec 64} {o n N : Nat} (h : InRange (a + BitVec.ofNat 64 o) n p) (hle : o + n ≤ N)
    (ha : NoWrap a N) : InRange a N p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd h (Nat.not_lt_zero _)
  · exact h.widen hle ha hn

/-- Writes in `self` past the lanes and the buffer's first `nb` bytes, and in the frame below the saves, keep `Mem`. -/
theorem mem_keep {m : MachineData} (hpre : Pre m) {S : KeccakState} {t bl nb : Nat} {d d' : MachineData}
    (hM : Mem m S t bl nb d)
    {lo0 n0 lo1 n1 : Nat} (h0 : 200 + nb ≤ lo0) (h0' : lo0 + n0 ≤ 336) (h1 : lo1 + n1 ≤ 152)
    (hf : SameOutside d.dmem d'.dmem (fun p => InRange (selfOf m + BitVec.ofNat 64 lo0) n0 p ∨
      InRange (Fr m + BitVec.ofNat 64 lo1) n1 p ∨ InRange (F m) 288 p))
    (hk : Kept d.dmem d'.dmem) (hbp : d'.regs.get64 .rbp = d.regs.get64 .rbp) (hdf : d'.df = d.df) :
    Mem m S t bl nb d' := by
  obtain ⟨s0, f0, fr, _, sF, _, _, frN, _⟩ := geo hpre
  refine ⟨fun j hj => (hf.word fun i hi => ?_).trans (hM.lanes j hj), (hf.word fun i hi => ?_).trans hM.blen,
    fun i hi => ?_, (hM.frame.trans hf).mono fun p h => ?_, hM.kept.trans hk, (hf.word fun i hi => ?_).trans hM.s152,
    (hf.word fun i hi => ?_).trans hM.s160, (hf.word fun i hi => ?_).trans hM.s168,
    (hf.word fun i hi => ?_).trans hM.s176, (hf.word fun i hi => ?_).trans hM.s184, hbp.trans hM.rbp,
    hdf.trans hM.df⟩
  · rintro (h | h | h) <;> revert h <;> range_omega
  · rintro (h | h | h) <;> revert h <;> range_omega
  · rw [hf _ fun h => by rcases h with h | h | h <;> revert h <;> range_omega]
    exact hM.buf i hi
  · rcases h with h | h | h | h
    · exact h
    · exact .inl (widen0 h (by omega) hpre.sNw)
    · rw [show Fr m + BitVec.ofNat 64 lo1 = F m + BitVec.ofNat 64 (288 + lo1) by unfold Fr; rw [add_ofNat_add]] at h
      exact .inr (widen0 h (by omega) (hpre.fNw.mono (by omega)))
    · exact .inr (h.mono (by omega))
  all_goals rintro (h | h | h) <;> revert h <;> range_omega


/-- Writes in `self`'s length word keep `Mem` but that word, whose new value `bl'` is given. -/
theorem mem_set {m : MachineData} (hpre : Pre m) {S : KeccakState} {t bl nb bl' : Nat} {d d' : MachineData}
    (hM : Mem m S t bl nb d) (hnb : nb ≤ 136)
    (hf : SameOutside d.dmem d'.dmem (InRange (selfOf m + BitVec.ofNat 64 336) 8))
    (hk : Kept d.dmem d'.dmem) (hbp : d'.regs.get64 .rbp = d.regs.get64 .rbp) (hdf : d'.df = d.df)
    (hbl : word d'.dmem (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 bl') : Mem m S t bl' nb d' := by
  obtain ⟨s0, f0, fr, _, sF, _, _, frN, _⟩ := geo hpre
  refine ⟨fun j hj => (hf.word fun i hi => ?_).trans (hM.lanes j hj), hbl, fun i hi => ?_,
    (hM.frame.trans hf).mono fun p h => ?_, hM.kept.trans hk, (hf.word fun i hi => ?_).trans hM.s152,
    (hf.word fun i hi => ?_).trans hM.s160, (hf.word fun i hi => ?_).trans hM.s168,
    (hf.word fun i hi => ?_).trans hM.s176, (hf.word fun i hi => ?_).trans hM.s184, hbp.trans hM.rbp,
    hdf.trans hM.df⟩
  · range_omega
  · rw [hf _ (by range_omega)]
    exact hM.buf i hi
  · rcases h with h | h
    · exact h
    · exact .inl (h.widen (by omega) hpre.sNw (by omega))
  all_goals range_omega

/-- At `memcpy`'s entry. -/
structure AtC (k : Nat) (m : MachineData) (t c b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Labels.label "memcpy"
  ret : retOf st.data = Host.addrOf (k + 39)
  cle : c ≤ lenOf m
  b136 : b < 136
  tot : nOf m + c = 136 * t + b
  rdi : st.data.regs.get64 .rdi = selfOf m + BitVec.ofNat 64 (200 + b)
  rsi : st.data.regs.get64 .rsi = dataOf m + BitVec.ofNat 64 c
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (tk m c b)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (tk m c b)
  r15 : st.data.regs.get64 .r15 = dataOf m + BitVec.ofNat 64 c
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (lenOf m - c)
  r14 : st.data.regs.get64 .r14 = selfOf m
  r13 : st.data.regs.get64 .r13 = selfOf m + BitVec.ofNat 64 200
  rsp : rspOf st.data = Fr m
  mem : Mem m (absorbT m t) t b b st.data

/-- **The head to `memcpy`**: the bound checks never trap. -/
theorem toC {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t c b : Nat} (st : MachineState)
    (hH : Head k m t c b st) : Eventually (step1 Host.exe) (AtC k m t c b) st := by
  have hb := hH.b136
  have hc := hH.cle
  have hl : lenOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  let E := EL m st.data (Host.addrOf (k + 39)).toBitVec
  have hwf : E.WF := wf_EL hpre hH.mem.kept _
  have hm : Match E SL st.data := match_SL hH.r14 hH.r13 hH.rsp
  have htake : takeS.eval E = BitVec.ofNat 64 (tk m c b) := takeS_eval hH.rdi hH.rbx hb (by omega)
  have htr := trap_false (E := E) hH.rdi htake (by unfold tk; omega)
  have hok := wL_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, h12⟩, hbx⟩, h13⟩, h14⟩, h15⟩, hbp⟩, hsp⟩, hww⟩, hr⟩ := hok
  refine walk_then hp wL hwf (by walk_ret) hH.pc hm ⟨fun _ ⟨_, hc0, _⟩ => ?_, fun _ ⟨_, hc1, _⟩ => ?_,
    fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  · have h : trapAS.eval E = true := hc0.1
    exact absurd (h.symm.trans htr.1) (by decide)
  · have h : trapBS.eval E = true := hc1.1
    exact absurd (h.symm.trans htr.2) (by decide)
  have hf := frame2 hpre hm1 hwf hww (by decide) (by decide)
  have hM := mem_keep hpre hH.mem (lo0 := 200 + b) (n0 := 0) (lo1 := 0) (n1 := 8) (by omega) (by omega) (by decide)
    (hf.mono fun p h => h.elim (fun h => absurd h (Nat.not_lt_zero _)) fun h => .inr (.inl h)) (hm1.kept hwf)
    (hm1.regs .rbp _ hbp) hm1.df
  refine ⟨hpc1.1, hpc1.2, hc, hb, hH.tot, (hm1.regs .rdi _ hdi).trans ?_, (hm1.regs .rsi _ hsi).trans hH.r15,
    (hm1.regs .rdx _ hdx).trans htake, (hm1.regs .r12 _ h12).trans htake, (hm1.regs .r15 _ h15).trans hH.r15,
    (hm1.regs .rbx _ hbx).trans hH.rbx, (hm1.regs .r14 _ h14).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
    (hm1.regs .r13 _ h13).trans (eval_ptr rfl 200),
    (hm1.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), hM⟩
  show BinOp.apply .add .W64 ((Sym.ptr 0 200).eval E) (st.data.regs.get64 .rdi) = _
  rw [show (Sym.ptr 0 200).eval E = selfOf m + BitVec.ofNat 64 200 from eval_ptr rfl 200, hH.rdi]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [add_ofNat_add]

/-- **`memcpy`**: the turn's bytes of `data` into the buffer. -/
theorem copyStep {k : Nat} (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData}
    (hpre : Pre m) {t c b : Nat} (st : MachineState) (hC : AtC k m t c b st) :
    Eventually (step1 Host.exe) (AtM k m t c b) st := by
  obtain ⟨s0, f0, fr, d0, sF, sd, dF, frN, hl⟩ := geo hpre
  have hb := hC.b136
  have hc := hC.cle
  have hal := hpre.al
  have htk : tk m c b ≤ 136 - b ∧ tk m c b ≤ lenOf m - c := ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩
  have hk1 := hC.mem.kept
  have hd1 : Memcpy.dst st.data = selfOf m + BitVec.ofNat 64 (200 + b) := hC.rdi
  have hs1 : Memcpy.src st.data = dataOf m + BitVec.ofNat 64 c := hC.rsi
  have hn1 : Memcpy.len st.data = tk m c b := by
    unfold Memcpy.len reg
    rw [hC.rdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hz1 : Memcpy.zone st.data = F m + BitVec.ofNat 64 248 := by
    unfold Memcpy.zone
    rw [hC.rsp]
    unfold Fr
    rw [show BitVec.ofNat 64 288 = BitVec.ofNat 64 248 + BitVec.ofNat 64 40 from rfl, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hpreM : Memcpy.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hd1, hs1, hn1, hz1]
    · exact (hpre.sMap.shift (by omega)).of_kept hk1
    · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact (hpre.dMap.shift (by omega)).of_kept hk1
    · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · exact (hpre.fMap.shift (by omega)).of_kept hk1
    · exact hpre.fNw.shift (by omega) (by omega)
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hC.rsp, frN]; omega
    · exact hC.mem.df.trans hpre.df
  refine call_leaf (env := EL m st.data 0) ⟨hC.pc, hC.ret⟩ hmc hpreM fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hbytes, _, hf2, hsv2⟩ := hQ
  simp only [hd1, hs1, hn1, hz1] at hbytes hf2
  have hM2 := mem_keep hpre hC.mem (lo0 := 200 + b) (n0 := tk m c b) (lo1 := 0) (n1 := 0) (by omega) (by omega)
    (by decide) (hf2.mono fun p h => h.elim (fun h => .inl h)
      fun h => .inr (.inr (h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide)))) hsv2.2.1
    (hsv2.1 .rbp rfl) hsv2.2.2
  refine ⟨hpc2, hc, hb, hC.tot, (hsv2.1 .r12 rfl).trans hC.r12, (hsv2.1 .r15 rfl).trans hC.r15,
    (hsv2.1 .rbx rfl).trans hC.rbx, (hsv2.1 .r14 rfl).trans hC.r14, (hsv2.1 .r13 rfl).trans hC.r13,
    hsp2.trans (by rw [hC.rsp]), { hM2 with buf := fun i hi => ?_ }⟩
  rcases Nat.lt_or_ge i b with h | h
  · exact hM2.buf i h
  have hb' := congrArg (fun l => l[i - b]?) hbytes
  simp only [bytesOf, List.getElem?_map, List.getElem?_range (show i - b < tk m c b by omega), Option.map_some,
    Option.some.injEq] at hb'
  rw [show selfOf m + BitVec.ofNat 64 (200 + i) = selfOf m + BitVec.ofNat 64 (200 + b) + BitVec.ofNat 64 (i - b) by
    rw [← add_ofNat_add, show 200 + b + (i - b) = 200 + i by omega], hb', ← add_ofNat_add,
    hC.mem.frame _ (by rintro (h' | h') <;> revert h' <;> range_omega)]
  have ht := hC.tot
  unfold msg
  simp only [show ¬136 * t + i < nOf m by omega, ↓reduceIte]
  rw [show 136 * t + i - nOf m = c + (i - b) by omega]

/-- At `keccak_f`'s entry: the full buffer XORed into the state. -/
structure AtF (k : Nat) (m : MachineData) (t c b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Labels.label kfL
  ret : retOf st.data = Host.addrOf (k + 18)
  cle : c ≤ lenOf m
  b136 : b < 136
  tot : nOf m + c = 136 * t + b
  full : b + tk m c b = 136
  rdi : st.data.regs.get64 .rdi = selfOf m
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (tk m c b)
  r15 : st.data.regs.get64 .r15 = dataOf m + BitVec.ofNat 64 c
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (lenOf m - c)
  r14 : st.data.regs.get64 .r14 = selfOf m
  r13 : st.data.regs.get64 .r13 = selfOf m + BitVec.ofNat 64 200
  rsp : rspOf st.data = Fr m
  mem : Mem m (xorBlock (absorbT m t) (blockLane m t)) t 136 0 st.data

/-- **A return leaf**: the saves popped, the stream's blocks absorbed, its tail buffered. -/
theorem retLeaf {m d : MachineData} (hpre : Pre m) {ret : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (EL m d ret) S st.data) (hok : retOk S = true)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 1 192 8).eval (EL m d ret)))
    {S0 : KeccakState} {t0 bl0 nb0 : Nat} (hMd : Mem m S0 t0 bl0 nb0 d)
    {t b : Nat} (hMs : Mem m (absorbT m t) t b b st.data) (htot : totOf m = 136 * t + b) (hb : b < 136) :
    Ret m st := by
  obtain ⟨s0, f0, fr, _, sF, _, _, frN, _⟩ := geo hpre
  simp only [retOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hax, hbx⟩, h12⟩, h13⟩, h14⟩, h15⟩, hbp⟩, hsp⟩, _⟩ := hok
  have hL : ∀ o, o + 8 ≤ 200 → (Sym.load 1 o 8).eval (EL m d ret) = word d.dmem (Fr m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl ((hpre.fMap.shift (by omega)).of_kept hMd.kept) ho
  have hq : totOf m / 136 = t := by omega
  have hr' : totOf m % 136 = b := by omega
  refine ⟨?_, ?_, fun j hj => ?_, ?_, fun i hi => ?_, ?_, hMs.frame, fun r hr => ?_, hMs.kept, hMs.df⟩
  · rw [hpc, hL 192 (by decide), hMd.frame.word (fun i hi => by rintro (h | h) <;> revert h <;> range_omega), fr_add]
    rfl
  · refine (hm.regs .rsp _ hsp).trans ((eval_ptr rfl 200).trans ?_)
    rw [← fr_add m, ← add_ofNat_add]
  · rw [hq]
    exact hMs.lanes j hj
  · rw [hr']
    exact hMs.blen
  · rw [hq]
    exact hMs.buf i (by omega)
  · exact (hm.regs .rax _ hax).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  · have hcases : r = .rbx ∨ r = .r12 ∨ r = .r13 ∨ r = .r14 ∨ r = .r15 ∨ r = .rbp := by
      cases r <;> simp_all [calleeSaved]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hm.regs .rbx _ hbx).trans ((hL 152 (by decide)).trans hMd.s152)
    · exact (hm.regs .r12 _ h12).trans ((hL 160 (by decide)).trans hMd.s160)
    · exact (hm.regs .r13 _ h13).trans ((hL 168 (by decide)).trans hMd.s168)
    · exact (hm.regs .r14 _ h14).trans ((hL 176 (by decide)).trans hMd.s176)
    · exact (hm.regs .r15 _ h15).trans ((hL 184 (by decide)).trans hMd.s184)
    · exact (hm.regs .rbp _ hbp).trans hMd.rbp

/-- **Back from `memcpy`**: the return (data used up, the buffer not full), or `keccak_f` (the buffer full). -/
theorem mStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t c b : Nat} (st : MachineState)
    (hA : AtM k m t c b st) : Eventually (step1 Host.exe) (fun st' => Ret m st' ∨ AtF k m t c b st') st := by
  obtain ⟨s0, f0, fr, _, sF, _, _, frN, hl⟩ := geo hpre
  have hb := hA.b136
  have hc := hA.cle
  have htk : tk m c b ≤ 136 - b ∧ tk m c b ≤ lenOf m - c := ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩
  let E := EL m st.data (Host.addrOf (k + 18)).toBitVec
  have hwf : E.WF := wf_EL hpre hA.mem.kept _
  have hm : Match E SL st.data := match_SL hA.r14 hA.r13 hA.rsp
  have hl336 : (Sym.load 0 336 8).eval E = BitVec.ofNat 64 b :=
    (load_eq (r := 0) rfl (hpre.sMap.of_kept hA.mem.kept) (by decide)).trans hA.mem.blen
  have hfull := full_eval (E := E) hA.r12 hl336 (by omega)
  have hrem := remZ_eval (E := E) hA.rbx hA.r12 htk.2 (by omega)
  have hbl := blenS_eval (E := E) hA.r12 hl336
  have hok := wM_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hret0, hbl0⟩, hww0⟩, _⟩, _⟩, _⟩, hdi2⟩, hbx2⟩, h122⟩, h132⟩, h142⟩, h152⟩,
    hbp2⟩, hsp2⟩, hln2⟩, s152⟩, s160⟩, s168⟩, s176⟩, s184⟩, _⟩, hbl2⟩, hww2⟩, _⟩ := hok
  refine walk_then hp wM hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc0, hpc'⟩ => .done _ (.inl ?_),
    fun _ ⟨_, hc1, _⟩ => ?_, fun ⟨d1, pc1⟩ ⟨hm1, hc2, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · -- Data used up, the buffer not full: the return.
    have h1 : remZS.eval E = true := hc0.1
    have h2 : fullS.eval E = true := hc0.2.1
    rw [hrem] at h1
    rw [hfull] at h2
    simp only [decide_eq_true_eq] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h2
    have hf := frame2 hpre hm' hwf hww0 (by decide) (by decide)
    have hM := mem_set hpre hA.mem (bl' := b + tk m c b) (by omega)
      (hf.mono fun p h => h.elim id fun h => absurd h (Nat.not_lt_zero _)) (hm'.kept hwf) (hm'.regs .rbp (.reg .rbp) (by
        simp only [retOk, Bool.and_eq_true, beq_iff_eq] at hret0; exact hret0.1.1.2)) hm'.df
      (by rw [hm'.word hwf (r := 0) (sz := 344) rfl rfl (by decide), hbl0, hbl])
    exact retLeaf hpre hm' hret0 hpc' hA.mem hM (by unfold totOf; have := hA.tot; omega) (by omega)
  · -- Not full with data left: `take` would have filled the buffer.
    exfalso
    have h1 : remZS.eval E = false := hc1.1
    have h2 : fullS.eval E = true := hc1.2.1
    rw [hrem] at h1
    rw [hfull] at h2
    simp only [decide_eq_false_iff_not] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h2
    unfold tk at h1 h2
    omega
  · -- Full: the block XORed into the state, then `keccak_f`.
    have h2 : fullS.eval E = false := hc2.1
    rw [hfull] at h2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h2
    have hk1 : Kept m.dmem d1.dmem := hA.mem.kept.trans (hm1.kept hwf)
    have hf := frame2 hpre hm1 hwf hww2 (by decide) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hf
    have hw : ∀ o, o + 8 ≤ 344 → word d1.dmem (selfOf m + BitVec.ofNat 64 o) = (loadSym wM.S2.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 344) rfl rfl ho
    have hw1 : ∀ o, o + 8 ≤ 200 → word d1.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym wM.S2.mem 1 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 1) (sz := 200) rfl rfl ho
    have hL1 : ∀ o, o + 8 ≤ 200 → (Sym.load 1 o 8).eval E = word st.data.dmem (Fr m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 1) rfl ((hpre.fMap.shift (by omega)).of_kept hA.mem.kept) ho
    have hL0 : ∀ o, o + 8 ≤ 344 → (Sym.load 0 o 8).eval E = word st.data.dmem (selfOf m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl (hpre.sMap.of_kept hA.mem.kept) ho
    have hblk : ∀ j < 17, word st.data.dmem (selfOf m + BitVec.ofNat 64 (200 + 8 * j)) = blockLane m t j := by
      intro j hj
      rw [word_eq ((hpre.sMap.shift (by omega)).of_kept hA.mem.kept)]
      unfold blockLane
      congr 2
      refine List.map_congr_left fun u hu => ?_
      have hu' := List.mem_range.mp hu
      rw [← add_ofNat_add, show 200 + 8 * j + u = 200 + (8 * j + u) by omega, hA.mem.buf _ (by omega)]
      rw [Nat.add_assoc]
    refine ⟨hpc1.1, hpc1.2, hc, hb, hA.tot, h2, (hm1.regs .rdi _ hdi2).trans ((eval_ptr rfl 0).trans
      (BitVec.add_zero _)), (hm1.regs .r12 _ h122).trans hA.r12, (hm1.regs .r15 _ h152).trans hA.r15,
      (hm1.regs .rbx _ hbx2).trans hA.rbx, (hm1.regs .r14 _ h142).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      (hm1.regs .r13 _ h132).trans (eval_ptr rfl 200),
      (hm1.regs .rsp _ hsp2).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)), ⟨fun j hj => ?_, ?_,
      fun i hi => absurd hi (Nat.not_lt_zero _), (hA.mem.frame.trans hf).mono fun p h => ?_, hk1, ?_, ?_, ?_, ?_, ?_,
      (hm1.regs .rbp _ hbp2).trans hA.mem.rbp, hm1.df.trans hA.mem.df⟩⟩
    · rw [hw _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hln2 j (List.mem_range.mpr hj)), show lane (xorBlock (absorbT m t) (blockLane m t)) j = _ from lane_ofFn hj, UInt64.toBitVec_ofBitVec]
      unfold laneX
      by_cases h17 : j < 17
      · simp only [h17, ↓reduceIte]
        show BinOp.apply .xor .W64 ((Sym.load 0 (8 * j) 8).eval E) ((Sym.load 0 (200 + 8 * j) 8).eval E) = _
        rw [hL0 _ (by omega), hL0 _ (by omega), hA.mem.lanes j hj, hblk j h17]
        rfl
      · simp only [h17, ↓reduceIte]
        rw [hL0 _ (by omega), hA.mem.lanes j hj]
    · rw [hw 336 (by decide), hbl2, hbl, h2]
    · rcases h with h | h | h
      · exact h
      · exact .inl (h.mono (by omega))
      · unfold Fr at h
        exact .inr (h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide))
    · rw [hw1 152 (by decide), s152, hL1 152 (by decide)]; exact hA.mem.s152
    · rw [hw1 160 (by decide), s160, hL1 160 (by decide)]; exact hA.mem.s160
    · rw [hw1 168 (by decide), s168, hL1 168 (by decide)]; exact hA.mem.s168
    · rw [hw1 176 (by decide), s176, hL1 176 (by decide)]; exact hA.mem.s176
    · rw [hw1 184 (by decide), s184, hL1 184 (by decide)]; exact hA.mem.s184

/-- **`keccak_f`, then the walk back**: the head with the next block, or the return. -/
theorem fStep {k : Nat} (hp : Placed code k) (hkf : Spec (Labels.label kfL) Permute.Pre Permute.Post)
    {m : MachineData} (hpre : Pre m) {t c b : Nat} (st : MachineState) (hF : AtF k m t c b st) :
    Eventually (step1 Host.exe) (fun st' => Ret m st' ∨ ∃ c' b', c < c' ∧ Head k m (t + 1) c' b' st') st := by
  obtain ⟨s0, f0, fr, _, sF, _, _, frN, hl⟩ := geo hpre
  have r0 := hpre.rcNw
  have rS := hpre.rcS
  have rF := hpre.rcF
  unfold NoWrap at r0
  unfold Apart at rS rF
  have hb := hF.b136
  have hc := hF.cle
  have hfl := hF.full
  have htk : tk m c b ≤ 136 - b ∧ tk m c b ≤ lenOf m - c := ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩
  have hk1 := hF.mem.kept
  have ha1 : KeccakF.a st.data = selfOf m := hF.rdi
  have hG1 : Permute.G st.data = F m := by
    unfold Permute.G
    rw [hF.rsp]
    unfold Fr
    exact BitVec.add_sub_cancel _ _
  have hlan : lanesAt st.data.dmem (selfOf m) = xorBlock (absorbT m t) (blockLane m t) := lanesAt_eq hF.mem.lanes
  have hpreK : Permute.Pre st.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, ?_, ?_⟩ <;> try simp only [ha1, hG1]
    · exact (hpre.sMap.mono (by omega)).of_kept hk1
    · exact hpre.sNw.mono (by omega)
    · rw [hF.rsp, frN]; omega
    · exact (hpre.fMap.mono (by omega)).of_kept hk1
    · exact hpre.fNw.mono (by omega)
    · unfold Apart; omega
    · exact hpre.rcAt.of_sameOutside hF.mem.frame fun i hi => by
        rw [rcBytes_length] at hi; rintro (h | h) <;> revert h <;> range_omega
    · unfold Apart; omega
    · unfold Apart; omega
  refine call_leaf (env := EL m st.data 0) ⟨hF.pc, hF.ret⟩ hkf hpreK fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hout, hf2, hsv2⟩ := hQ
  simp only [ha1, hG1] at hf2
  simp only [KeccakF.A, ha1, hlan] at hout
  have hsp2' : rspOf st2.data = Fr m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hF.rsp])
  have hM2 : Mem m (absorbT m (t + 1)) (t + 1) 136 0 st2.data :=
    ⟨fun j hj => hout j hj, (hf2.word fun i hi => by rintro (h | h) <;> revert h <;> range_omega).trans hF.mem.blen,
      fun i hi => absurd hi (Nat.not_lt_zero _), (hF.mem.frame.trans hf2).mono fun p h => by
        rcases h with h | h | h
        · exact h
        · exact .inl (h.mono (by omega))
        · exact .inr (h.mono (by omega)),
      hk1.trans hsv2.2.1, (hf2.word fun i hi => by rintro (h | h) <;> revert h <;> range_omega).trans hF.mem.s152,
      (hf2.word fun i hi => by rintro (h | h) <;> revert h <;> range_omega).trans hF.mem.s160,
      (hf2.word fun i hi => by rintro (h | h) <;> revert h <;> range_omega).trans hF.mem.s168,
      (hf2.word fun i hi => by rintro (h | h) <;> revert h <;> range_omega).trans hF.mem.s176,
      (hf2.word fun i hi => by rintro (h | h) <;> revert h <;> range_omega).trans hF.mem.s184,
      (hsv2.1 .rbp rfl).trans hF.mem.rbp, hsv2.2.2.trans hF.mem.df⟩
  let E := EL m st2.data 0
  have hwf2 : E.WF := wf_EL hpre hM2.kept _
  have hm2 : Match E SL st2.data := match_SL ((hsv2.1 .r14 rfl).trans hF.r14) ((hsv2.1 .r13 rfl).trans hF.r13) hsp2'
  have hbx : E.regs .rbx = BitVec.ofNat 64 (lenOf m - c) := (hsv2.1 .rbx rfl).trans hF.rbx
  have h12 : E.regs .r12 = BitVec.ofNat 64 (tk m c b) := (hsv2.1 .r12 rfl).trans hF.r12
  have hrem := remZ_eval hbx h12 htk.2 (by omega)
  have hok := wK_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hret0, hbl0⟩, hww0⟩, hhd1⟩, hbl1⟩, hww1⟩ := hok
  refine walk_then hp wK hwf2 (by walk_ret) hpc2 hm2 ⟨fun st' ⟨hm', hc0, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc1, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have h1 : remZS.eval E = true := hc0.1
    rw [hrem] at h1
    simp only [decide_eq_true_eq] at h1
    have hf := frame2 hpre hm' hwf2 hww0 (by decide) (by decide)
    have hM := mem_set hpre hM2 (bl' := 0) (by decide)
      (hf.mono fun p h => h.elim id fun h => absurd h (Nat.not_lt_zero _)) (hm'.kept hwf2) (hm'.regs .rbp (.reg .rbp) (by
        simp only [retOk, Bool.and_eq_true, beq_iff_eq] at hret0; exact hret0.1.1.2)) hm'.df
      (by rw [hm'.word hwf2 (r := 0) (sz := 344) rfl rfl (by decide), hbl0]; rfl)
    exact retLeaf hpre hm' hret0 hpc' hM2 hM (by unfold totOf; have := hF.tot; omega) (by decide)
  · have h1 : remZS.eval E = false := hc1.1
    rw [hrem] at h1
    simp only [decide_eq_false_iff_not] at h1
    simp only [headOk, Bool.and_eq_true, beq_iff_eq] at hhd1
    obtain ⟨⟨⟨⟨⟨⟨⟨hbxH, hdiH⟩, h13H⟩, h14H⟩, h15H⟩, hbpH⟩, hspH⟩, _⟩ := hhd1
    have hf := frame2 hpre hm' hwf2 hww1 (by decide) (by decide)
    have hM := mem_set hpre hM2 (bl' := 0) (by decide)
      (hf.mono fun p h => h.elim id fun h => absurd h (Nat.not_lt_zero _)) (hm'.kept hwf2) (hm'.regs .rbp (.reg .rbp) hbpH)
      hm'.df (by rw [hm'.word hwf2 (r := 0) (sz := 344) rfl rfl (by decide), hbl1]; rfl)
    refine ⟨c + tk m c b, 0, by omega, hpc', by omega, by decide, by have := hF.tot; omega,
      (hm'.regs .rdi _ hdiH).trans rfl, (hm'.regs .r15 _ h15H).trans ?_,
      (hm'.regs .rbx _ hbxH).trans ((remS_eval hbx h12 htk.2 (by omega)).trans (by rw [Nat.sub_sub])),
      (hm'.regs .r14 _ h14H).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      (hm'.regs .r13 _ h13H).trans (eval_ptr rfl 200), (hm'.regs .rsp _ hspH).trans (eval_ptr rfl 8), hM⟩
    show BinOp.apply .add .W64 (E.regs .r12) (E.regs .r15) = _
    rw [h12, show E.regs .r15 = _ from (hsv2.1 .r15 rfl).trans hF.r15]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, add_ofNat_add]

/-- **The entry**: the saves pushed, the head with nothing consumed. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (Head k m 0 0 (nOf m)) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨s0, f0, fr, _, sF, _, _, frN, hl⟩ := geo hpre
  have hn := hpre.n136
  let E := EL m m 0
  have hwf : E.WF := wf_EL hpre (Kept.refl _) _
  have hm : Match E SA m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      ((eval_ptr rfl 192).trans (fr_add m)).symm, trivial⟩ trivial trivial trivial
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbx, hdi⟩, h13⟩, h14⟩, h15⟩, hbp⟩, hsp⟩, s152⟩, s160⟩, s168⟩, s176⟩, s184⟩, hww⟩, _⟩ := hok
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hf := frame2 hpre hm' hwf hww (by decide) (by decide)
  have hws : ∀ o, o + 8 ≤ 344 → word st'.data.dmem (selfOf m + BitVec.ofNat 64 o) =
      word m.dmem (selfOf m + BitVec.ofNat 64 o) := fun o ho =>
    hf.word fun i hi => by rintro (h | h) <;> revert h <;> range_omega
  have hw1 : ∀ o, o + 8 ≤ 200 → word st'.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 1 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 1) (sz := 200) rfl rfl ho
  have hnw : word m.dmem (selfOf m + BitVec.ofNat 64 336) = BitVec.ofNat 64 (nOf m) :=
    BitVec.eq_of_toNat_eq (by unfold nOf; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
  refine ⟨hpc', Nat.zero_le _, hn, by omega, (hm'.regs .rdi _ hdi).trans ((load_eq (r := 0) rfl hpre.sMap
    (by decide)).trans hnw), (hm'.regs .r15 _ h15).trans (BitVec.add_zero _).symm, (hm'.regs .rbx _ hbx).trans
    (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.sub_zero, Nat.mod_eq_of_lt hl]; rfl)),
    (hm'.regs .r14 _ h14).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
    (hm'.regs .r13 _ h13).trans (eval_ptr rfl 200), (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 8),
    ⟨fun j hj => ?_, (hws 336 (by decide)).trans hnw, fun i hi => ?_, hf.mono fun p h => ?_, hm'.kept hwf,
      (hw1 152 (by decide)).trans (by rw [s152]; rfl), (hw1 160 (by decide)).trans (by rw [s160]; rfl),
      (hw1 168 (by decide)).trans (by rw [s168]; rfl), (hw1 176 (by decide)).trans (by rw [s176]; rfl),
      (hw1 184 (by decide)).trans (by rw [s184]; rfl), hm'.regs .rbp _ hbp, hm'.df⟩⟩
  · rw [hws _ (by omega)]
    show _ = (lane (lanesAt m.dmem (selfOf m)) j).toBitVec
    unfold lanesAt
    rw [lane_ofFn hj, UInt64.toBitVec_ofBitVec]
  · rw [hf _ (by rintro (h | h) <;> revert h <;> range_omega)]
    unfold msg
    simp only [Nat.mul_zero, Nat.zero_add, hi, ↓reduceIte]
  · rcases h with h | h
    · exact absurd h (Nat.not_lt_zero _)
    · unfold Fr at h
      rw [← add_ofNat_add] at h
      exact .inr (h.widen (by omega) (hpre.fNw.mono (by omega)) (by decide))

/-- **The contract**: `update` absorbs the stream's whole blocks and buffers its tail. -/
theorem spec {k : Nat} (hp : Placed code k) (hkf : Spec (Labels.label kfL) Permute.Pre Permute.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hpre) fun st0 hH0 => ?_
  exact Sym.loop (Q := Ret m) (fun n st => ∃ t c b, n = lenOf m - c ∧ Head k m t c b st)
    (fun _ st ⟨t, c, b, hn, hH⟩ => Eventually.bind (toC hp hpre st hH) fun st1 h1 =>
      Eventually.bind (copyStep hmc hpre st1 h1) fun st2 h2 =>
        Eventually.bind (mStep hp hpre st2 h2) fun st3 h3 => h3.elim (fun h => .done _ (.inl h)) fun h =>
          Eventually.mono (fStep hp hkf hpre st3 h) fun st4 h4 => h4.elim .inl fun ⟨c', b', hlt, hH'⟩ =>
            .inr ⟨lenOf m - c', by have := hH'.cle; omega, t + 1, c', b', rfl, hH'⟩)
    ⟨0, 0, nOf m, rfl, hH0⟩

end

end

end X86.Pilot.HasherUpdate
