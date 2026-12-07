module

public import NativeRustcX64.XmssVerify.Chains.Exec

/-!
# What the chains keep (x86-64)

Through the chains the inputs, the digits at `1680`, the ends so far at `1776` and the leaf
index's copy at `128` stay (`KeepRest`), and, within chain `i`'s steps, its spills: `16 i` at
`120`, `i` at `136` (`ChainSp`). `Keep`: those and the frame's invariant; `KeepC`: those at a call
(RSP 8 below the base). A block whose writes miss the kept bytes keeps them (`keepOK`, decided on
the literal state; `Keep.of_block`, `KeepC.of_block`); a call changing only scratch bytes
(`Scratch`, between `144` and `1680`) and its stack keeps them (`Keep.of_call`). The registers
the chains keep (`Fixed`) and a step's (`Regs`); a fresh state for the frame (`match_frameS`).
-/

namespace NativeRustcX64.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The kept bytes outside a chain's spills: the inputs, the digits `x`, the ends so far `E`, the
leaf index's copy. -/
def KeepRest (r : Run) (x E : List UInt8) (m : MachineData) : Prop :=
  r.Inputs m ∧ BytesAt m.dmem (r.off 1680) x ∧ BytesAt m.dmem (r.off 1776) E ∧
    r.WordAt m 128 (UInt64.ofBitVec r.eReg)

/-- Chain `i`'s spills: `16 i` and `i`. -/
def ChainSp (r : Run) (i : Nat) (m : MachineData) : Prop :=
  r.WordAt m 120 (16 * i).toUInt64 ∧ r.WordAt m 136 i.toUInt64

/-- **What chain `i`'s steps keep**: the frame, the kept bytes, the chain's spills. -/
def Keep (r : Run) (x E : List UInt8) (i : Nat) (m : MachineData) : Prop :=
  r.Frame m ∧ KeepRest r x E m ∧ ChainSp r i m

/-- What chain `i`'s steps keep, at a call. -/
def KeepC (r : Run) (x E : List UInt8) (i : Nat) (m : MachineData) : Prop :=
  r.AtCall m ∧ KeepRest r x E m ∧ ChainSp r i m

/-- The registers the chains keep: R15 hasher B, RBX `memset`, R12 `memcpy`, R13 the leaf index,
RBP `P`'s address. -/
def Fixed [Labels] (r : Run) (m : MachineData) : Prop :=
  Run.RegIs m .r15 (r.off 280) ∧ Run.RegIs m .rbx (Labels.label "memset").toBitVec ∧
    Run.RegIs m .r12 (Labels.label "memcpy").toBitVec ∧ Run.RegIs m .r13 r.eReg ∧
    Run.RegIs m .rbp (r.off 96)

/-- A step's registers: the kept ones, RDX the chain `i`, R14 the position `pos`. -/
def Regs [Labels] (r : Run) (m : MachineData) (i pos : Nat) : Prop :=
  Fixed r m ∧ Run.RegIs m .rdx (BitVec.ofNat 64 i) ∧ Run.RegIs m .r14 (BitVec.ofNat 64 pos)

/-- The frame's scratch bytes `a .. a + n` the chains' calls change. -/
def Scratch (a n : Nat) : Prop := 144 ≤ a ∧ a + n ≤ 1680

/-- A block's literal state keeps the kept bytes outside a chain's spills: its writes in the frame
below the saved registers (or the slots below it) and off them. -/
def restOK (S : SState) : Bool :=
  Run.frameWrites S && Run.noWriteIn S 80 32 && Run.noWriteIn S 128 8 &&
    Run.noWriteIn S 1680 64 && Run.noWriteIn S 1776 1024 && Run.noWriteIn S 2812 1556

/-- A block's literal state keeps the chain's spills. -/
def chainOK (S : SState) : Bool := Run.noWriteIn S 120 8 && Run.noWriteIn S 136 8

/-- A block's literal state keeps what the chains keep. -/
def keepOK (S : SState) : Bool := restOK S && chainOK S

end

public section

theorem length_sigMemR (r : Run) : (sigMem r.sig).length = 1556 :=
  SigMemBytes.length_sigMem r.sigB r.hsig

variable [Labels] {r : Run}

/-- **A fresh symbolic state for the frame**: the registers `k`. -/
theorem match_frameS (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {ret : BitVec 64}
    {k : List (Reg64 × Sym)}
    (hk : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (r.env m (fun _ ↦ 0) ret)) k) :
    Match (r.env m (fun _ ↦ 0) ret) (Run.frameState k) m :=
  r.match_frame hpre hF (labels := []) (bounds := []) (aliases := []) hk trivial trivial trivial

/-! ## Kept -/

/-- **A block whose writes miss the kept bytes keeps them.** -/
theorem KeepRest.of_block (hpre : r.Pre) {x E : List UInt8} (hx : x.length = 64)
    (hE : E.length ≤ 1024) {m m' : MachineData} (hK : KeepRest r x E m)
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} (hm : Match (r.env m vars ret) S m')
    (hwf : (r.env m vars ret).WF) (hok : restOK S = true) : KeepRest r x E m' := by
  obtain ⟨⟨i1, i2⟩, hxa, hEa, h128⟩ := hK
  simp only [restOK, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨-, n0⟩, n1⟩, n2⟩, n3⟩, n4⟩ := hok
  have hk : ∀ {o : Nat} {bs : List UInt8}, ((80 ≤ o ∧ o + bs.length ≤ 112) ∨
      (128 ≤ o ∧ o + bs.length ≤ 136)) ∨ ((1680 ≤ o ∧ o + bs.length ≤ 1744) ∨
      (1776 ≤ o ∧ o + bs.length ≤ 2800) ∨ (2812 ≤ o ∧ o + bs.length ≤ 4368)) →
      BytesAt m.dmem (r.off o) bs → BytesAt m'.dmem (r.off o) bs := fun ho h ↦ by
    refine r.bytesAt_kept hpre hm hwf (by omega) h ?_
    rcases ho with (ho | ho) | (ho | ho | ho)
    · exact noWriteIn_mono n0 (by omega) (by omega)
    · exact noWriteIn_mono n1 (by omega) (by omega)
    · exact noWriteIn_mono n2 (by omega) (by omega)
    · exact noWriteIn_mono n3 (by omega) (by omega)
    · exact noWriteIn_mono n4 (by omega) (by omega)
  refine ⟨⟨hk ?_ i1, hk ?_ i2⟩, hk ?_ hxa, hk ?_ hEa, hk ?_ h128⟩ <;>
    (try simp only [r.hpk, length_sigMemR, NativeRustc.length_wordBytes, hx]) <;> omega

/-- The chain's spills through a block whose writes miss them. -/
theorem ChainSp.of_block (hpre : r.Pre) {i : Nat} {m m' : MachineData} (hC : ChainSp r i m)
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} (hm : Match (r.env m vars ret) S m')
    (hwf : (r.env m vars ret).WF) (hok : chainOK S = true) : ChainSp r i m' := by
  simp only [chainOK, Bool.and_eq_true] at hok
  exact ⟨r.bytesAt_kept hpre hm hwf (by simp [NativeRustc.length_wordBytes]) hC.1
      (by rw [NativeRustc.length_wordBytes]; exact hok.1),
    r.bytesAt_kept hpre hm hwf (by simp [NativeRustc.length_wordBytes]) hC.2
      (by rw [NativeRustc.length_wordBytes]; exact hok.2)⟩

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

/-- **A block keeping RSP the base** keeps what chain `i` keeps. -/
theorem Keep.of_block (hpre : r.Pre) {x E : List UInt8} (hx : x.length = 64)
    (hE : E.length ≤ 1024) {i : Nat} {m m' : MachineData} (hK : Keep r x E i m)
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} (hm : Match (r.env m vars ret) S m')
    (hwf : (r.env m vars ret).WF) (hok : keepOK S = true) (hsp : S.reg .rsp = some (.ptr 0 0)) :
    Keep r x E i m' :=
  ⟨Run.Frame.of_match r hpre hK.1 hm hwf hsp (frameWrites_of_restOK (restOK_of_keepOK hok)),
    hK.2.1.of_block hpre hx hE hm hwf (restOK_of_keepOK hok),
    hK.2.2.of_block hpre hm hwf (chainOK_of_keepOK hok)⟩

/-- **A block ending in a call** (RSP 8 below the base) keeps what chain `i` keeps. -/
theorem KeepC.of_block (hpre : r.Pre) {x E : List UInt8} (hx : x.length = 64)
    (hE : E.length ≤ 1024) {i : Nat} {m m' : MachineData} (hK : Keep r x E i m)
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} (hm : Match (r.env m vars ret) S m')
    (hwf : (r.env m vars ret).WF) (hok : keepOK S = true) (hsp : S.reg .rsp = some (.ptr 0 (-8))) :
    KeepC r x E i m' :=
  ⟨Run.AtCall.of_match r hpre hK.1 hm hwf hsp (frameWrites_of_restOK (restOK_of_keepOK hok)),
    hK.2.1.of_block hpre hx hE hm hwf (restOK_of_keepOK hok),
    hK.2.2.of_block hpre hm hwf (chainOK_of_keepOK hok)⟩

/-- **A call changing scratch bytes** keeps what chain `i` keeps. -/
theorem Keep.of_call (hpre : r.Pre) {x E : List UInt8} (hx : x.length = 64)
    (hE : E.length ≤ 1024) {i : Nat} {m m' : MachineData} (hK : KeepC r x E i m)
    (hS : Saved m m') (hsp : rspOf m' = rspOf m + 8#64) {a n N : Nat} (ha : Scratch a n)
    (hN : N ≤ finalizeStack) (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) :
    Keep r x E i m' := by
  obtain ⟨hc, ⟨⟨i1, i2⟩, hxa, hEa, h128⟩, ⟨c1, c2⟩⟩ := hK
  unfold Scratch at ha
  have hk : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 144 ∨
      (1680 ≤ o ∧ o + bs.length ≤ 4368) →
      BytesAt m.dmem (r.off o) bs → BytesAt m'.dmem (r.off o) bs := fun ho h ↦
    r.bytesAt_of_call hpre hc (by omega) hN hout (by omega) (by omega) h
  refine ⟨r.frame_of_call hpre hc hS hsp (by omega) hN hout,
    ⟨⟨hk ?_ i1, hk ?_ i2⟩, hk ?_ hxa, hk ?_ hEa, hk ?_ h128⟩, ⟨hk ?_ c1, hk ?_ c2⟩⟩ <;>
    (try simp only [r.hpk, length_sigMemR, NativeRustc.length_wordBytes, hx]) <;> omega

/-- The frame's bytes a call to scratch bytes kept, read off its `CallOut`. -/
theorem kept_of_call (hpre : r.Pre) {m m' : MachineData} (hc : r.AtCall m) {a n N : Nat}
    (ha : Scratch a n) (hN : N ≤ finalizeStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) {o : Nat} {bs : List UInt8}
    (ho : o + bs.length ≤ 4776) (hd : o + bs.length ≤ a ∨ a + n ≤ o)
    (h : BytesAt m.dmem (r.off o) bs) : BytesAt m'.dmem (r.off o) bs :=
  r.bytesAt_of_call hpre hc (by unfold Scratch at ha; omega) hN hout ho hd h

end

end NativeRustcX64.XmssVerifyProof.Chains
