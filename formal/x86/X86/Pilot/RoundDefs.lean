module

public import X86.Pilot.RoundPolyDefs
public import X86.Pilot.F128Inv
public import X86.Pilot.FieldMul
public import X86.Pilot.PolyEvalFrame
public import X86.Pilot.Sample
public import X86.Code.F.Round_2cec2052
public import X86.Cfg.Tac2

/-!
# `Sumcheck::round`: the model and the contract

`Sumcheck::round(&mut self, ps, zero, one, infinity, r)` (`crates/stable_prover/keccak_gkr/src/layer.rs`): the round's
coefficients `[c0, c1, c2] = [zero, c1, infinity]`, `c1 = zero + one + infinity` for `Some(one)`, else
`mul(value + c0, r.inv()) + c2`; `ps.add_round_poly(&coeffs, true)` sends `c1` and `c2`; the challenge `ps.sample()`;
`value = poly_eval(&coeffs, challenge)`; the challenge pushed on `point`. `self` (the `Sumcheck`: `point`'s header at
0, `value` at 24) in RDI, `ps` in RSI, `zero` in RDX:RCX, `&one` in R8 (the tag a `u32` at 0, the value at 8),
`infinity` in R9 and the first stack argument, `r` in the next two.
-/

namespace X86.Pilot.Round

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr X86.Model
  X86.Model.Keccak
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def psOf (m : MachineData) : BitVec 64 := reg m .rsi
def oneP (m : MachineData) : BitVec 64 := reg m .r8
/-- `one` is `Some`: the tag's low 32 bits are one, as the binary compares them. -/
def someOf (m : MachineData) : Bool := CmpOp.apply .eq .W32 (wordN m.dmem (oneP m) 4) (BitVec.ofNat 64 1)
def z0 (m : MachineData) : BitVec 64 := reg m .rdx
def z1 (m : MachineData) : BitVec 64 := reg m .rcx
def o0 (m : MachineData) : BitVec 64 := word m.dmem (oneP m + BitVec.ofNat 64 8)
def o1 (m : MachineData) : BitVec 64 := word m.dmem (oneP m + BitVec.ofNat 64 16)
def i0 (m : MachineData) : BitVec 64 := reg m .r9
def i1 (m : MachineData) : BitVec 64 := word m.dmem (rspOf m + BitVec.ofNat 64 8)
def r0 (m : MachineData) : BitVec 64 := word m.dmem (rspOf m + BitVec.ofNat 64 16)
def r1 (m : MachineData) : BitVec 64 := word m.dmem (rspOf m + BitVec.ofNat 64 24)
def v0 (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 24)
def v1 (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 32)

section
variable [XHost]

/-- `field::mul`'s and `poly_eval`'s tables (both `G_SPILL` in the image). -/
def gF (m : MachineData) : V := word128 m.dmem FieldMul.tableAddr
def gP (m : MachineData) : V := word128 m.dmem PolyEval.tableAddr

/-- `r.inv()`. -/
def invR (m : MachineData) : BitVec 64 × BitVec 64 := F128Inv.invF128 (r0 m) (r1 m)
/-- `mul(value + c0, r.inv())`. -/
def prodN (m : MachineData) : V :=
  mulF128 (gF m) (pair (v1 m ^^^ z1 m) (v0 m ^^^ z0 m)) (pair (invR m).2 (invR m).1)
/-- `c1`'s halves. -/
def c1lo (m : MachineData) : BitVec 64 :=
  if someOf m then o0 m ^^^ z0 m ^^^ i0 m else (prodN m).extractLsb' 0 64 ^^^ i0 m
def c1hi (m : MachineData) : BitVec 64 :=
  if someOf m then o1 m ^^^ z1 m ^^^ i1 m else (prodN m).extractLsb' 64 64 ^^^ i1 m

/-- The coefficients sent: `c1`, `c2`. -/
def sent (m : MachineData) : List (List (BitVec 64)) := [[c1lo m, c1hi m], [i0 m, i1 m]]
/-- The transcript at the entry, after the coefficients, after the sample. -/
def t0 (m : MachineData) : T := tOf m.dmem (psOf m)
def t1 (m : MachineData) : T := observeAll (t0 m) (sent m)
def L1 (m : MachineData) : KeccakState := keccakF1600 (stT (t1 m))
def t2 (m : MachineData) : T := ⟨fun j => if j < 16 then 0 else (lane (L1 m) j).toBitVec, 0⟩
/-- The challenge's halves. -/
def ch0 (m : MachineData) : BitVec 64 := (lane (L1 m) 0).toBitVec
def ch1 (m : MachineData) : BitVec 64 := (lane (L1 m) 1).toBitVec
/-- The new `value`: the round's polynomial at the challenge. -/
def nv (m : MachineData) : V :=
  PolyEval.polyEval (gP m) [pair (z1 m) (z0 m), pair (c1hi m) (c1lo m), pair (i1 m) (i0 m)] (pair (ch1 m) (ch0 m))

end

section
variable [AllocModel]

/-- The stream's header, and the stream and `point` at the entry. -/
def vS (m : MachineData) : BitVec 64 := psOf m + BitVec.ofNat 64 232
def lenS (m : MachineData) : Nat := lenAt m.dmem (vS m)
def capS (m : MachineData) : Nat := capAt m.dmem (vS m)
def ptrS (m : MachineData) : BitVec 64 := ptrAt m.dmem (vS m)
def blkS (m : MachineData) : Nat := blkAt m.dmem (vS m) 16
def ysS (m : MachineData) : List (List (BitVec 64)) := elems m.dmem (ptrS m) 2 (lenS m)
def lenP (m : MachineData) : Nat := lenAt m.dmem (selfOf m)
def capP (m : MachineData) : Nat := capAt m.dmem (selfOf m)
def ptrP (m : MachineData) : BitVec 64 := ptrAt m.dmem (selfOf m)
def blkP (m : MachineData) : Nat := blkAt m.dmem (selfOf m) 16
def ysP (m : MachineData) : List (List (BitVec 64)) := elems m.dmem (ptrP m) 2 (lenP m)

/-- The frame: from the calls' return slot; the stack arguments end 32 bytes past the entry's RSP. -/
def B (m : MachineData) : BitVec 64 := R 112 m
/-- The pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(64, reg m .rbx), (72, reg m .r12), (80, reg m .r13), (88, reg m .r14), (96, reg m .r15), (104, reg m .rbp),
    (112, word m.dmem (rspOf m))]

/-- The entry's two blocks. -/
def Blk0 (m : MachineData) (q : BitVec 64) : Prop := InRange (ptrS m) (blkS m) q ∨ InRange (ptrP m) (blkP m) q

/-- What the function may change: the prover state and the stream's header, the `Sumcheck`, the entry's blocks, the
registry, the stack below the return address, bytes that were not data memory. -/
def Fr (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (psOf m) 256 q ∨ InRange (selfOf m) 40 q ∨ Blk0 m q ∨ InRange base size q ∨
    InRange (W 760 m) (stack + 760) q ∨ m.dmem.get? q = none

/-- A vector's block at `d`: each byte one of the entry's blocks' or not data memory at the entry. -/
def OldV (m : MachineData) (d : DataMem) (v : BitVec 64) : Prop :=
  ∀ i < capAt d v * 16, Blk0 m (ptrAt d v + BitVec.ofNat 64 i) ∨ m.dmem.get? (ptrAt d v + BitVec.ofNat 64 i) = none

/-- The registry's entries of data bytes outside the entry's blocks kept. -/
def LiveK (m : MachineData) (d : DataMem) : Prop :=
  ∀ q, (m.dmem.get? q).isSome → ¬Blk0 m q → live d q = live m.dmem q

variable [XHost]

/-- **The precondition**: the stack `add_round_poly` needs below the frame (`W 760`, to the stack arguments' end),
aligned as at a call; no challenge held and at most four scalars pending; the prover state's 256 bytes, the
`Sumcheck`'s 40 and `one`'s 24 data memory, not wrapping, apart from each other, the registry and the stack; the
stream and `point` vectors of 16-byte elements whose blocks are apart from those and from each other; the round
constants, `field::mul`'s and `poly_eval`'s tables, `F128::inv`'s tables, apart from what is written before they are
read; the stream's length below `2 ^ 58` after the push; a full `point`'s new capacity valid. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 760 ≤ (rspOf m).toNat
  fM : Mapped m.dmem (W 760 m) (stack + 792)
  fN : NoWrap (W 760 m) (stack + 792)
  fG : Apart (W 760 m) (stack + 792) base size
  df : m.df = false
  al : (rspOf m).toNat % 16 = 8
  ground : word m.dmem (psOf m) = 0
  n4 : (t0 m).n ≤ 4
  pM : Mapped m.dmem (psOf m) 256
  pN : NoWrap (psOf m) 256
  pG : Apart (psOf m) 256 base size
  pW : Apart (psOf m) 256 (W 760 m) (stack + 792)
  vecS : VecAt m.dmem (vS m) 16
  sW : capS m ≠ 0 → Apart (ptrS m) (capS m * 16) (W 760 m) (stack + 792)
  sP : capS m ≠ 0 → Apart (ptrS m) (capS m * 16) (psOf m) 256
  fitS : lenS m + 3 < 2 ^ 58
  qM : Mapped m.dmem (selfOf m) 40
  qN : NoWrap (selfOf m) 40
  qG : Apart (selfOf m) 40 base size
  qW : Apart (selfOf m) 40 (W 760 m) (stack + 792)
  qP : Apart (selfOf m) 40 (psOf m) 256
  qS : capS m ≠ 0 → Apart (selfOf m) 40 (ptrS m) (capS m * 16)
  vecP : VecAt m.dmem (selfOf m) 16
  cW : capP m ≠ 0 → Apart (ptrP m) (capP m * 16) (W 760 m) (stack + 792)
  cP : capP m ≠ 0 → Apart (ptrP m) (capP m * 16) (psOf m) 256
  cQ : capP m ≠ 0 → Apart (ptrP m) (capP m * 16) (selfOf m) 40
  cS : capP m ≠ 0 → capS m ≠ 0 → Apart (ptrP m) (capP m * 16) (ptrS m) (capS m * 16)
  fitP : lenP m = capP m → ncap 16 (capP m) * 16 ≤ 2 ^ 63 - 8
  oM : Mapped m.dmem (oneP m) 24
  oN : NoWrap (oneP m) 24
  oW : Apart (oneP m) 24 (W 760 m) (stack + 792)
  oQ : Apart (oneP m) 24 (selfOf m) 40
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcP : Apart (tbl rcL) 192 (psOf m) 256
  rcW : Apart (tbl rcL) 192 (W 760 m) (stack + 792)
  rcG : Apart (tbl rcL) 192 base size
  rcS : capS m ≠ 0 → Apart (tbl rcL) 192 (ptrS m) (capS m * 16)
  fmM : Mapped m.dmem FieldMul.tableAddr 16
  fmN : NoWrap FieldMul.tableAddr 16
  fmA : FieldMul.tableAddr.toNat % 2 ^ 4 = 0
  fmW : Apart FieldMul.tableAddr 16 (W 760 m) (stack + 792)
  peM : Mapped m.dmem PolyEval.tableAddr 16
  peN : NoWrap PolyEval.tableAddr 16
  peA : PolyEval.tableAddr.toNat % 2 ^ 4 = 0
  peW : Apart PolyEval.tableAddr 16 (W 760 m) (stack + 792)
  peP : Apart PolyEval.tableAddr 16 (psOf m) 256
  peG : Apart PolyEval.tableAddr 16 base size
  peS : capS m ≠ 0 → Apart PolyEval.tableAddr 16 (ptrS m) (capS m * 16)
  ivG : BytesAt m.dmem F128Inv.G F128Inv.gBytes
  ivGN : NoWrap F128Inv.G 16
  ivGA : F128Inv.G.toNat % 16 = 0
  ivGW : Apart F128Inv.G 16 (W 760 m) (stack + 792)
  ivT : BytesAt m.dmem X86.Pilot.F64Inv.T X86.Pilot.F64Inv.stepBytes
  ivTN : NoWrap X86.Pilot.F64Inv.T 128
  ivTW : Apart X86.Pilot.F64Inv.T 128 (W 760 m) (stack + 792)

/-- **The postcondition**: the challenge in RAX:RDX; the prover state the sample leaves, `c1` and `c2` observed; the
stream the entry's with them pushed; `value` the round's polynomial at the challenge; `point` the entry's with the
challenge pushed; both blocks `OldV`, the other entries kept; every byte outside `Fr` as it was; the callee-saved
registers kept, every data byte outside the entry's blocks still data memory. -/
def Post (m m' : MachineData) : Prop :=
  reg m' .rax = ch0 m ∧ reg m' .rdx = ch1 m ∧ word m'.dmem (psOf m) = 0 ∧ TAt m'.dmem (psOf m) (t2 m) ∧
    VecAt m'.dmem (vS m) 16 ∧ lenAt m'.dmem (vS m) = lenS m + 2 ∧
    elems m'.dmem (ptrAt m'.dmem (vS m)) 2 (lenS m + 2) = ysS m ++ sent m ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 24) = (nv m).extractLsb' 0 64 ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 32) = (nv m).extractLsb' 64 64 ∧
    VecAt m'.dmem (selfOf m) 16 ∧ lenAt m'.dmem (selfOf m) = lenP m + 1 ∧
    elems m'.dmem (ptrAt m'.dmem (selfOf m)) 2 (lenP m + 1) = ysP m ++ [[ch0 m, ch1 m]] ∧
    OldV m m'.dmem (vS m) ∧ OldV m m'.dmem (selfOf m) ∧ LiveK m m'.dmem ∧ SameOutside m.dmem m'.dmem (Fr m) ∧
    SavedOut m m' (Blk0 m)

/-- What the precondition gives as numbers. -/
structure Geo (m : MachineData) : Prop where
  hB : (B m).toNat = (rspOf m).toNat - 112
  hW : (W 760 m).toNat = (rspOf m).toNat - (stack + 760)
  h0 : stack + 760 ≤ (rspOf m).toNat
  w0 : (rspOf m).toNat + 32 ≤ 2 ^ 64
  wG : (rspOf m).toNat + 32 ≤ base.toNat ∨ base.toNat + size ≤ (W 760 m).toNat
  b0 : base.toNat + size ≤ 2 ^ 64
  p0 : (psOf m).toNat + 256 ≤ 2 ^ 64
  pW : (psOf m).toNat + 256 ≤ (W 760 m).toNat ∨ (rspOf m).toNat + 32 ≤ (psOf m).toNat
  pG : (psOf m).toNat + 256 ≤ base.toNat ∨ base.toNat + size ≤ (psOf m).toNat
  q0 : (selfOf m).toNat + 40 ≤ 2 ^ 64
  qW : (selfOf m).toNat + 40 ≤ (W 760 m).toNat ∨ (rspOf m).toNat + 32 ≤ (selfOf m).toNat
  qG : (selfOf m).toNat + 40 ≤ base.toNat ∨ base.toNat + size ≤ (selfOf m).toNat
  qP : (selfOf m).toNat + 40 ≤ (psOf m).toNat ∨ (psOf m).toNat + 256 ≤ (selfOf m).toNat
  hv : (vS m).toNat = (psOf m).toNat + 232

theorem geo {m : MachineData} (hpre : Pre m) : Geo m := by
  have h0 := hpre.sp
  have hW : (W 760 m).toNat = (rspOf m).toNat - (stack + 760) := toNat_below h0
  have w0 := hpre.fN
  have wG := hpre.fG
  have p0 := hpre.pN
  have pW := hpre.pW
  have pG := hpre.pG
  have q0 := hpre.qN
  have qW := hpre.qW
  have qG := hpre.qG
  have qP := hpre.qP
  unfold NoWrap at w0 p0 q0
  unfold Apart at wG pW pG qW qG qP
  refine ⟨toNat_below (by omega_only [h0]), hW, h0, by omega_only [hW, h0, w0], by omega_only [hW, h0, wG], base_nw,
    p0, by omega_only [hW, h0, pW], pG, q0, by omega_only [hW, h0, qW], qG, qP, ?_⟩
  unfold vS
  rw [toNat_add_ofNat _ _ (by omega_only [p0])]

/-- The stack as `add_round_poly`'s callers state it. -/
theorem stk {m : MachineData} (hpre : Pre m) : Stk 760 m :=
  ⟨hpre.sp, hpre.fM.mono (by omega_only []), hpre.fN.mono (by omega_only []),
    hpre.fG.mono (by omega_only []) (Nat.le_refl _), hpre.df⟩

/-- The frame and the stack arguments: 144 bytes from `B`. -/
theorem frame_ok {m : MachineData} (hpre : Pre m) : Mapped m.dmem (B m) 144 ∧ NoWrap (B m) 144 := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  exact part_ok hpre.fM hpre.fN (Kept.refl _) (by omega_only [hB, hW, h0]) (by omega_only [hB, hW, h0])

end

end

end X86.Pilot.Round
