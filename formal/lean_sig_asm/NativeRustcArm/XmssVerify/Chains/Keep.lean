module

public import NativeRustcArm.XmssVerify.Chains.Exec
public import NativeRustc.Xmss.Model
public import NativeRustcArm.XmssVerify.Epilogue

/-!
# What the chains keep

Through the chains the frame's invariant, the inputs, the path's address at `0`, the leaf index at
`8`, the digits `x` at `2640`, the ends so far `E` at `2704` and the registers X19, X23, X25, X28
stay (`Keep`). A call that changes only scratch bytes (`Scratch`: hasher B's `1616 .. 2640`, and
`3728 .. 4688`) keeps them (`Keep.of_call`), as does a block whose writes miss them (`keepOK`,
decided on the literal state, `Keep.of_block`). A fresh symbolic state for a state of the chains
(`match_frameS`).
-/

namespace NativeRustcArm.XmssVerifyProof.Chains

open NativeRustc NativeRustc.Xmss NativeRustcArm.Sym

@[expose] public section

/-- **What the chains keep**: the frame, the inputs, the path's address and the leaf index at `0`
and `8`, the digits `x` at `2640`, the ends so far `E` at `2704`, X19 the clone's buffer, X23
`136`, X25 the step's address, X28 hasher B's buffer. -/
def Keep (r : Run) (x E : List UInt8) (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.WordAt m 0 (r.addr 1084) ∧ r.WordAt m 8 r.e.toUInt64 ∧
    BytesAt m.dmem (r.off 2640) x ∧ BytesAt m.dmem (r.off 2704) E ∧
    Run.RegIs m .X19 (r.off 4000) ∧ Run.RegIs m .X23 136 ∧ Run.RegIs m .X25 (r.off 4528) ∧
    Run.RegIs m .X28 (r.off 1816)

/-- The frame's scratch bytes `a .. a + n` the chains' calls change. -/
def Scratch (a n : Nat) : Prop := (1616 ≤ a ∧ a + n ≤ 2640) ∨ (3728 ≤ a ∧ a + n ≤ 4688)

theorem length_pkB (r : Run) : r.pkB.length = 32 := r.hpk

theorem length_sigMem' (r : Run) : (sigMem r.sig).length = 1556 :=
  SigMemBytes.length_sigMem r.sigB r.hsig

section
variable {r : Run} [Labels]

/-- **A call changing scratch bytes keeps what the chains keep.** -/
theorem Keep.of_call (hpre : r.Pre) {x E : List UInt8} (hx : x.length = 64)
    (hE : E.length ≤ 1024) {m m' : MachineData} (hK : Keep r x E m) (hS : Saved m m')
    {a n N : Nat} (ha : Scratch a n) (hN : N ≤ finalizeStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) : Keep r x E m' := by
  obtain ⟨hF, ⟨h1, h2⟩, w0, w8, hxa, hEa, h19, h23, h25, h28⟩ := hK
  have ha' : a + n ≤ 4688 := by unfold Scratch at ha; omega
  have hk : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 1616 ∨
      (2640 ≤ o ∧ o + bs.length ≤ 3728) → BytesAt m.dmem (r.off o) bs →
      BytesAt m'.dmem (r.off o) bs := fun ho h ↦
    r.bytesAt_of_call hpre hF (by omega) hN hout (by omega) (by unfold Scratch at ha; omega) h
  refine ⟨r.frame_of_call hpre hF hS ha' hN hout, ⟨hk ?_ h1, hk ?_ h2⟩, hk ?_ w0, hk ?_ w8,
    hk ?_ hxa, hk ?_ hEa, RegIs.of_saved hS rfl h19, RegIs.of_saved hS rfl h23,
    RegIs.of_saved hS rfl h25, RegIs.of_saved hS rfl h28⟩ <;>
    (try simp only [length_pkB, length_sigMem', NativeRustc.length_wordBytes, hx]) <;> omega

/-- A block's literal state keeps what the chains keep: its writes in the frame below the saved
registers and off the kept bytes, SP, X29, X19, X23, X25, X28 as they were. -/
def keepOK (S : SState) : Bool :=
  Run.frameWrites S && Run.noWriteIn S 0 1616 && Run.noWriteIn S 2640 1088 &&
    S.sp == .ptr 0 0 && S.reg .X29 == some (.ptr 0 4688) && S.reg .X19 == some (.ptr 0 4000) &&
    S.reg .X23 == some (.lit 136) && S.reg .X25 == some (.ptr 0 4528) &&
    S.reg .X28 == some (.ptr 0 1816)

/-- **A block whose writes miss the kept bytes keeps what the chains keep.** -/
theorem Keep.of_block (hpre : r.Pre) {x E : List UInt8} (hx : x.length = 64)
    (hE : E.length ≤ 1024) {m m' : MachineData} (hK : Keep r x E m) {vars : Nat → BitVec 64}
    {S : SState} (hm : Match (r.env m vars) S m') (hwf : (r.env m vars).WF)
    (hok : keepOK S = true) : Keep r x E m' := by
  obtain ⟨hF, ⟨h1, h2⟩, w0, w8, hxa, hEa, -, -, -, -⟩ := hK
  simp only [keepOK, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hw, n0⟩, n1⟩, hsp⟩, hx29⟩, h19⟩, h23⟩, h25⟩, h28⟩ := hok
  have hk : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 1616 ∨
      (2640 ≤ o ∧ o + bs.length ≤ 3728) → BytesAt m.dmem (r.off o) bs →
      BytesAt m'.dmem (r.off o) bs := fun ho h ↦ by
    refine r.bytesAt_kept hpre hm hwf (by omega) h ?_
    rcases ho with ho | ho
    · exact noWriteIn_mono n0 (by omega) (by omega)
    · exact noWriteIn_mono n1 (by omega) (by omega)
  refine ⟨Run.Frame.of_match r hpre hF hm hwf hsp hx29 hw, ⟨hk ?_ h1, hk ?_ h2⟩, hk ?_ w0,
    hk ?_ w8, hk ?_ hxa, hk ?_ hEa, regIs_ptr hm h19, regIs_lit hm h23, regIs_ptr hm h25,
    regIs_ptr hm h28⟩ <;>
    (try simp only [length_pkB, length_sigMem', NativeRustc.length_wordBytes, hx]) <;> omega

/-- **A fresh symbolic state for a state of the chains**: the registers `k` and `keptK`. -/
theorem match_frameS (hpre : r.Pre) {x E : List UInt8} {m : MachineData} (hK : Keep r x E m)
    {k : List (XReg × Sym)}
    (hk : AllOf (fun p ↦ (m.regs.getXReg p.1).toBitVec = p.2.eval (r.env m)) k) :
    Match (r.env m) (frameS k) m :=
  r.match_frame hpre hK.1 (known := k ++ keptK) (allOf_append hk
    ⟨known_ptr hK.1.2.1, known_ptr hK.2.2.2.2.2.2.1, known_lit hK.2.2.2.2.2.2.2.1,
      known_ptr hK.2.2.2.2.2.2.2.2.1, known_ptr hK.2.2.2.2.2.2.2.2.2, trivial⟩) trivial trivial
    trivial

end

theorem take_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (n : Nat) : BytesAt d a (bs.take n) :=
  BytesAt.left (cs := bs.drop n) (by rwa [List.take_append_drop])

end

end NativeRustcArm.XmssVerifyProof.Chains
