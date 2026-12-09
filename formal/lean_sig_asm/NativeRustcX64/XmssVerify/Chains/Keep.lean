module

public import NativeRustcX64.XmssVerify.Chains.Exec

/-!
# What the chains keep (x86-64)

Through the chains the inputs, the digit sum at `160`, the leaf index's word at `336` and its
big-endian bytes at `92`, the digits at `1880` and the ends so far at `1952` stay (`KeepRest`);
within chain `i`, its spills: `i` at `168`, `9 i` at `344` (`ChainSp`), and within its steps
`be32 i` at `164` too. `Keep`: those and the frame's invariant; `KeepC`: those at a call (RSP 8
below the base). A block whose writes miss the kept bytes keeps them (`keepOK`, decided on the
literal state; `Keep.of_block`, `KeepC.of_block`); a call changing only scratch bytes (`Scratch`,
between `200` and `336` or between `352` and `1848`) and its stack keeps them (`Keep.of_call`). The registers the chains keep
(`Fixed`) and a step's (`Regs`). The bytes of a load (`bytes_load`), of a word's low two bytes
(`byteOf_trunc16`), of a zero (`bytes_zero`) and of a byte's `bswap` (`bytes_bswap32`).
-/

namespace NativeRustcX64.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The kept bytes outside a chain's spills: the inputs, the digit sum, the leaf index's word and
its big-endian bytes, the digits `x`, the ends so far `E`. -/
def KeepRest (r : Run) (x E : List UInt8) (m : MachineData) : Prop :=
  r.Inputs m ∧ BytesAt m.dmem (r.off 160) (u32Bytes 147) ∧
    r.WordAt m 336 (UInt64.ofBitVec r.eReg) ∧ BytesAt m.dmem (r.off 92) (be32 r.e) ∧
    BytesAt m.dmem (r.off 1880) x ∧ BytesAt m.dmem (r.off 1952) E

/-- Chain `i`'s spills: `i` and `9 i`. -/
def ChainSp (r : Run) (i : Nat) (m : MachineData) : Prop :=
  r.WordAt m 168 i.toUInt64 ∧ r.WordAt m 344 (9 * i).toUInt64

/-- **What chain `i`'s steps keep**: the frame, the kept bytes, the chain's spills, `be32 i`. -/
def Keep (r : Run) (x E : List UInt8) (i : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ KeepRest r x E m ∧ ChainSp r i m ∧ BytesAt m.dmem (r.off 164) (be32 i.toUInt32)

/-- What chain `i`'s steps keep, at a call. -/
def KeepC (r : Run) (x E : List UInt8) (i : Nat) (m : MachineData) : Prop :=
  r.AtCall m ∧ KeepRest r x E m ∧ ChainSp r i m ∧ BytesAt m.dmem (r.off 164) (be32 i.toUInt32)

/-- The registers the chains keep: R12 `memset`, R13 the step's hasher's buffer, RBP `P`'s
address. -/
def Fixed [Labels] (r : Run) (m : MachineData) : Prop :=
  Run.RegIs m .r12 (Labels.label "memset").toBitVec ∧ Run.RegIs m .r13 (r.off 552) ∧
    Run.RegIs m .rbp (r.off 74)

/-- A step's registers: RBX the position `j`, the kept ones. -/
def Regs [Labels] (r : Run) (m : MachineData) (j : Nat) : Prop :=
  Run.RegIs m .rbx (BitVec.ofNat 64 j) ∧ Fixed r m

/-- The frame's scratch bytes `a .. a + n` the steps' calls change. -/
def Scratch (a n : Nat) : Prop := (200 ≤ a ∧ a + n ≤ 336) ∨ (352 ≤ a ∧ a + n ≤ 1848)

/-- A block's literal state keeps the kept bytes outside a chain's spills: its writes in the frame
below the saved registers (or the slots below it) and off them. -/
def restOK (S : SState) : Bool :=
  Run.frameWrites S && Run.noWriteIn S 56 40 && Run.noWriteIn S 160 4 && Run.noWriteIn S 336 8 &&
    Run.noWriteIn S 1880 1368 && Run.noWriteIn S 3248 1894

/-- A block's literal state keeps the chain's spills and `be32 i`. -/
def chainOK (S : SState) : Bool := Run.noWriteIn S 164 12 && Run.noWriteIn S 344 8

/-- A block's literal state keeps what the steps keep. -/
def keepOK (S : SState) : Bool := restOK S && chainOK S

end

public section

/-! ## Bytes -/

theorem length_be32 (x : UInt32) : (be32 x).length = 4 := by
  simp [be32, length_u32Bytes]

/-- The bytes of a zero. -/
theorem bytes_zero (n : Nat) :
    (List.range n).map (byteOf (BitVec.ofNat 64 0)) = List.replicate n 0 := by
  apply List.ext_getElem (by simp)
  intro t _ _
  simp [byteOf]

/-- **The bytes of a load** the memory holds. -/
theorem bytes_load [Labels] {env : Env} {r o n : Nat} {bs : List UInt8} (hl : bs.length = n)
    (hn : n ≤ 8) (h : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 o) bs) :
    (List.range n).map (byteOf (env.load r o n)) = bs := by
  apply List.ext_getElem (by simp [hl])
  intro t h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [byteOf_load (by simpa using h1) hn, ← addr_add, h t h2]
  rfl

/-- A word's low two bytes (`movw` of a register). -/
theorem byteOf_trunc16 (x : BitVec 64) {u : Nat} (hu : u < 2) :
    byteOf (UnOp.apply .trunc .W16 x) u = byteOf x u := by
  have hv : (UnOp.apply .trunc .W16 x).toNat = x.toNat % 2 ^ 16 := by
    simp only [UnOp.apply, ext, Sym.low, BitVec.toNat_setWidth]
    show x.toNat % 2 ^ 16 % 2 ^ 64 = _
    omega
  rw [byteOf_mod, byteOf_mod, hv]
  congr 1
  interval_cases u <;> simp only [Nat.reduceMul, Nat.reducePow, Nat.div_one] <;> omega

theorem shl_or_eq_add (a b n : Nat) (h : b < 2 ^ n) : a <<< n ||| b = a * 2 ^ n + b := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt h]

/-- `bswap` of a byte's 32 bits: the byte, at the top. -/
theorem toNat_bswap32 {x : BitVec 64} (hx : x.toNat < 256) :
    (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 x)).toNat = x.toNat * 16777216 := by
  simp only [UnOp.apply, bswapW, bswap32, ext, Sym.low, BitVec.take, BitVec.drop,
    BitVec.toNat_setWidth, BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  simp only [show Width.W32.bits = 32 from rfl, show 32 - 24 = 8 from rfl]
  rw [shl_or_eq_add, shl_or_eq_add, shl_or_eq_add] <;> simp only [Nat.reducePow, Nat.div_one] <;>
    generalize x.toNat = n at * <;>
    simp only [Nat.mod_eq_of_lt (show n < 4294967296 by omega),
      Nat.div_eq_of_lt (show n < 256 by omega), Nat.div_eq_of_lt (show n < 65536 by omega),
      Nat.div_eq_of_lt (show n < 16777216 by omega), Nat.zero_mod, Nat.mod_eq_of_lt hx] <;> omega

/-- **The bytes of a byte's `bswap`**: its big-endian `u32`. -/
theorem bytes_bswap32 {x : BitVec 64} (hx : x.toNat < 256) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 x))) =
      be32 x.toNat.toUInt32 := by
  have h := toNat_bswap32 hx
  have hn : x.toNat.toUInt32.toNat = x.toNat := by simp; omega
  simp only [be32, u32Bytes, leBytes, hn, List.range_succ, List.range_zero, List.map,
    List.nil_append, List.cons_append, List.reverse_cons, List.reverse_nil, byteOf, h]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← UInt8.toNat_inj] <;> simp only [UInt8.toNat_ofNat'] <;>
    simp only [Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one] <;> omega

theorem length_sigMemR (r : Run) : (sigMem r.sig).length = 1894 :=
  SigMemBytes.length_sigMem r.sigB r.hsig

/-- Chain value `i` of the signature. -/
theorem length_value (r : Run) {i : Nat} (hi : i < 72) :
    (r.sig.chainValues.getD i []).length = 18 := by
  show ((Signature.fromBytes r.sigB).chainValues.getD i []).length = 18
  rw [← SigMemBytes.sigMem_chain r.sigB r.hsig hi]
  simp [SigMemBytes.length_sigMem r.sigB r.hsig]
  omega

/-- Chain value `i` in the frame, at `3824 + 18 i`. -/
theorem value_at {r : Run} {m : MachineData} (h : r.Inputs m) {i : Nat} (hi : i < 72) :
    BytesAt m.dmem (r.off (3824 + 18 * i)) (r.sig.chainValues.getD i []) := by
  have := BytesAt.slice h.2 (576 + 18 * i) 18
  rwa [Run.off_add, show 3248 + (576 + 18 * i) = 3824 + 18 * i by omega,
    show r.sig = Signature.fromBytes r.sigB from rfl,
    SigMemBytes.sigMem_chain r.sigB r.hsig hi] at this

/-! ## Kept -/

variable [Labels] {r : Run}

/-- **A fresh symbolic state for the frame**: the registers `k`. -/
theorem match_frameS (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {ret : BitVec 64}
    {k : List (Reg64 × Sym)}
    (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.env m (fun _ ↦ 0) ret)) k) :
    Match (r.env m (fun _ ↦ 0) ret) (Run.frameState k) m :=
  r.match_frame hpre hF (labels := []) (bounds := []) (aliases := []) hk trivial trivial trivial

/-- **A block whose writes miss the kept bytes keeps them.** -/
theorem KeepRest.of_block (hpre : r.Pre) {x E : List UInt8} (hx : x.length = 72)
    (hE : E.length ≤ 1296) {m m' : MachineData} (hK : KeepRest r x E m)
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} (hm : Match (r.env m vars ret) S m')
    (hwf : (r.env m vars ret).WF) (hok : restOK S = true) : KeepRest r x E m' := by
  obtain ⟨⟨i1, i2⟩, h160, h336, h92, hxa, hEa⟩ := hK
  simp only [restOK, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨-, n0⟩, n1⟩, n2⟩, n3⟩, n4⟩ := hok
  have hk : ∀ {o : Nat} {bs : List UInt8}, ((56 ≤ o ∧ o + bs.length ≤ 96) ∨
      (160 ≤ o ∧ o + bs.length ≤ 164)) ∨ ((336 ≤ o ∧ o + bs.length ≤ 344) ∨
      (1880 ≤ o ∧ o + bs.length ≤ 3248) ∨ (3248 ≤ o ∧ o + bs.length ≤ 5142)) →
      BytesAt m.dmem (r.off o) bs → BytesAt m'.dmem (r.off o) bs := fun ho h ↦ by
    refine r.bytesAt_kept hpre hm hwf (by omega) h ?_
    rcases ho with (ho | ho) | (ho | ho | ho)
    · exact noWriteIn_mono n0 (by omega) (by omega)
    · exact noWriteIn_mono n1 (by omega) (by omega)
    · exact noWriteIn_mono n2 (by omega) (by omega)
    · exact noWriteIn_mono n3 (by omega) (by omega)
    · exact noWriteIn_mono n4 (by omega) (by omega)
  refine ⟨⟨hk ?_ i1, hk ?_ i2⟩, hk ?_ h160, hk ?_ h336, hk ?_ h92, hk ?_ hxa, hk ?_ hEa⟩ <;>
    (try simp only [r.hpk, length_sigMemR, NativeRustc.length_wordBytes, length_u32Bytes,
      length_be32, hx]) <;> omega

/-- The chain's spills and `be32 i` through a block whose writes miss them. -/
theorem ChainSp.of_block (hpre : r.Pre) {i : Nat} {m m' : MachineData}
    (hC : ChainSp r i m ∧ BytesAt m.dmem (r.off 164) (be32 i.toUInt32))
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} (hm : Match (r.env m vars ret) S m')
    (hwf : (r.env m vars ret).WF) (hok : chainOK S = true) :
    ChainSp r i m' ∧ BytesAt m'.dmem (r.off 164) (be32 i.toUInt32) := by
  simp only [chainOK, Bool.and_eq_true] at hok
  obtain ⟨⟨c1, c2⟩, c3⟩ := hC
  refine ⟨⟨r.bytesAt_kept hpre hm hwf (by simp [NativeRustc.length_wordBytes]) c1
      (noWriteIn_mono hok.1 (by omega) (by simp [NativeRustc.length_wordBytes])),
    r.bytesAt_kept hpre hm hwf (by simp [NativeRustc.length_wordBytes]) c2
      (by rw [NativeRustc.length_wordBytes]; exact hok.2)⟩,
    r.bytesAt_kept hpre hm hwf (by simp [length_be32]) c3
      (noWriteIn_mono hok.1 (by omega) (by simp [length_be32]))⟩

omit [Labels] in
theorem restOK_of_keepOK {S : SState} (h : keepOK S = true) : restOK S = true := by
  simp only [keepOK, Bool.and_eq_true] at h
  exact h.1

omit [Labels] in
theorem chainOK_of_keepOK {S : SState} (h : keepOK S = true) : chainOK S = true := by
  simp only [keepOK, Bool.and_eq_true] at h
  exact h.2

omit [Labels] in
theorem frameWrites_of_restOK {S : SState} (h : restOK S = true) : Run.frameWrites S = true := by
  simp only [restOK, Bool.and_eq_true] at h
  exact h.1.1.1.1.1

/-- **A block keeping RSP the base** keeps what chain `i`'s steps keep. -/
theorem Keep.of_block (hpre : r.Pre) {x E : List UInt8} (hx : x.length = 72)
    (hE : E.length ≤ 1296) {i : Nat} {m m' : MachineData} (hK : Keep r x E i m)
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} (hm : Match (r.env m vars ret) S m')
    (hwf : (r.env m vars ret).WF) (hok : keepOK S = true) (hsp : S.reg .rsp = some (.ptr 0 0)) :
    Keep r x E i m' :=
  have hc := ChainSp.of_block hpre ⟨hK.2.2.1, hK.2.2.2⟩ hm hwf (chainOK_of_keepOK hok)
  ⟨Run.Frame.of_match r hpre hK.1 hm hwf hsp (frameWrites_of_restOK (restOK_of_keepOK hok)),
    hK.2.1.of_block hpre hx hE hm hwf (restOK_of_keepOK hok), hc.1, hc.2⟩

/-- **A block ending in a call** (RSP 8 below the base) keeps what chain `i`'s steps keep. -/
theorem KeepC.of_block (hpre : r.Pre) {x E : List UInt8} (hx : x.length = 72)
    (hE : E.length ≤ 1296) {i : Nat} {m m' : MachineData} (hK : Keep r x E i m)
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} (hm : Match (r.env m vars ret) S m')
    (hwf : (r.env m vars ret).WF) (hok : keepOK S = true) (hsp : S.reg .rsp = some (.ptr 0 (-8))) :
    KeepC r x E i m' :=
  have hc := ChainSp.of_block hpre ⟨hK.2.2.1, hK.2.2.2⟩ hm hwf (chainOK_of_keepOK hok)
  ⟨Run.AtCall.of_match r hpre hK.1 hm hwf hsp (frameWrites_of_restOK (restOK_of_keepOK hok)),
    hK.2.1.of_block hpre hx hE hm hwf (restOK_of_keepOK hok), hc.1, hc.2⟩

/-- **A call changing scratch bytes** keeps what chain `i`'s steps keep. -/
theorem Keep.of_call (hpre : r.Pre) {x E : List UInt8} (hx : x.length = 72)
    (hE : E.length ≤ 1296) {i : Nat} {m m' : MachineData} (hK : KeepC r x E i m)
    (hS : Saved m m') (hsp : rspOf m' = rspOf m + 8#64) {a n N : Nat} (ha : Scratch a n)
    (hN : N ≤ finalizeStack) (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) :
    Keep r x E i m' := by
  obtain ⟨hc, ⟨⟨i1, i2⟩, h160, h336, h92, hxa, hEa⟩, ⟨c1, c2⟩, c3⟩ := hK
  unfold Scratch at ha
  have hk : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 200 ∨
      (336 ≤ o ∧ o + bs.length ≤ 352) ∨ (1848 ≤ o ∧ o + bs.length ≤ 5142) →
      BytesAt m.dmem (r.off o) bs → BytesAt m'.dmem (r.off o) bs := fun ho h ↦
    r.bytesAt_of_call hpre hc (by omega) hN hout (by omega) (by omega) h
  refine ⟨r.frame_of_call hpre hc hS hsp (by omega) hN hout,
    ⟨⟨hk ?_ i1, hk ?_ i2⟩, hk ?_ h160, hk ?_ h336, hk ?_ h92, hk ?_ hxa, hk ?_ hEa⟩,
    ⟨hk ?_ c1, hk ?_ c2⟩, hk ?_ c3⟩ <;>
    (try simp only [r.hpk, length_sigMemR, NativeRustc.length_wordBytes, length_u32Bytes,
      length_be32, hx]) <;> omega

/-- The frame's bytes a call to scratch bytes kept, read off its `CallOut`. -/
theorem kept_of_call (hpre : r.Pre) {m m' : MachineData} (hc : r.AtCall m) {a n N : Nat}
    (ha : Scratch a n) (hN : N ≤ finalizeStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) {o : Nat} {bs : List UInt8}
    (ho : o + bs.length ≤ 5192) (hd : o + bs.length ≤ a ∨ a + n ≤ o)
    (h : BytesAt m.dmem (r.off o) bs) : BytesAt m'.dmem (r.off o) bs :=
  r.bytesAt_of_call hpre hc (by unfold Scratch at ha; omega) hN hout ho hd h

end

end NativeRustcX64.XmssVerifyProof.Chains
