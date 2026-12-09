module

public import NativeRustcArm.WotsLeaf.LeafInv

/-!
# The leaf's blocks: matching and what they keep

`matchF`: `sFr` describes a state of `LF`. `LF.of_block`: a block of `b37` to `b42` keeps `LF` when
it writes only the frame from `F + 504` to `F + 3552`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- A state keeping SP, X20 and X26. -/
def regsOk (S : SState) : Bool :=
  S.reg .X20 == some (.reg .X20) && S.reg .X26 == some (.ptr 0 3184) && S.sp == .ptr 0 0

end

public theorem regsOk_all : regsOk (after b37 sFr) = true ∧ regsOk (after b38 sFr) = true ∧
    regsOk (after b39 sFr) = true ∧ regsOk (after b40 sFr) = true ∧
    regsOk (after b41 sFr) = true ∧ regsOk (after b42 sFr) = true := by
  decide +kernel

public section

theorem bytesOf_eq' {d : DataMem} {a : BitVec 64} {bs : List UInt8} {n : Nat} (h : BytesAt d a bs)
    (hl : bs.length = n) : bytesOf d a n = bs := by
  subst hl
  exact bytesOf_of_bytesAt h

variable [Labels]

/-- `sFr` describes a state of `LF`. -/
theorem matchF {m0 m : MachineData} (hpre : WotsLeafPre m0) (hsp : m.regs.SP.toBitVec = frA m0)
    (hx26 : (m.regs.getXReg .X26).toBitVec = frA m0 + BitVec.ofNat 64 3184) :
    Match (Env.ofMachine m (regsF m0)) sFr m := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  refine match_ofMachine ⟨rfl, fun _ ↦ ?_, trivial⟩ ?_ ⟨?_, trivial⟩ trivial trivial trivial
  · show (frA m0).toNat % 16 = 0
    have := g.al
    omega
  · show m.regs.SP.toBitVec = (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 0
    rw [baseF, hsp]; simp
  · show (m.regs.getXReg .X26).toBitVec = (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 3184
    rw [baseF]; exact hx26

/-- A pointer register of a block's result. -/
theorem evPtr {m0 m m' : MachineData} {S : SState} (hm : Match (Env.ofMachine m (regsF m0)) S m')
    {r : XReg} {o : Nat} (h : S.reg r = some (.ptr 0 (o : Int))) :
    (m'.regs.getXReg r).toBitVec = frA m0 + BitVec.ofNat 64 o := by
  rw [hm.regs r _ h]
  show (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 (o : Int) = _
  rw [baseF, BitVec.ofInt_natCast]

/-- A literal register of a block's result. -/
theorem evLit {m0 m m' : MachineData} {S : SState} (hm : Match (Env.ofMachine m (regsF m0)) S m')
    {r : XReg} {n : Nat} (h : S.reg r = some (.lit n)) :
    (m'.regs.getXReg r).toBitVec = BitVec.ofNat 64 n := by
  rw [hm.regs r _ h]
  rfl

theorem LF.of_block {m0 m m' : MachineData} (hpre : WotsLeafPre m0) (hL : LF m0 m) {S : SState}
    (hm : Match (Env.ofMachine m (regsF m0)) S m') (hS : regsOk S = true)
    (hmem : ∀ w ∈ S.mem, w.r = 0 ∧ 504 ≤ w.off ∧ w.off + w.n ≤ 3552) : LF m0 m' := by
  have hwf := wfF hpre hL.kept
  simp only [regsOk, Bool.and_eq_true, beq_iff_eq] at hS
  obtain ⟨⟨h20, h26⟩, hsp⟩ := hS
  refine LF.step hpre hL (k := 0) (o := 504) (n := 3048) ?_ ((hm.regs .X20 _ h20).trans hL.x20) ?_
    (hm.kept hwf) (by omega) (by omega) (by omega) ?_
  · rw [hm.sp, hsp]
    show (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 0 = _
    rw [baseF]; simp
  · exact evPtr hm h26
  · intro p hp
    exact hm.get?_mem0 hwf fun hw ↦ hp (Or.inl (writtenF hpre (o := 504) (n := 3048) (by omega) hmem hw))

end

end NativeRustcArm.WotsLeaf
