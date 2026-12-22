module

public import NativeRustcArm.SphincsVerify.Parse.Call

/-!
# Small facts the parse's stages share

`bytesOf_eq` (the bytes `bytesOf` reads where `BytesAt` holds), `regs_after` (a callee-saved
register after a block and a call), the frame and a slice of the raw signature as an environment.
-/

namespace NativeRustcArm.SphincsVerifyProof.Parse

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym

public section

theorem bytesOf_eq {d : DataMem} {a : BitVec 64} {bs : List UInt8} {n : Nat} (h : BytesAt d a bs)
    (hl : bs.length = n) : bytesOf d a n = bs := by
  subst hl
  exact bytesOf_of_bytesAt h

theorem add_ofNat_zero (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := by simp

/-- A register after a block and a call, in the block's symbolic value. -/
theorem regs_after [Kraken.Labels] {env : Env} {S : SState} {m₁ m₂ : MachineData} (hm : Match env S m₁)
    (hS : Saved m₁ m₂) {y : XReg} (hy : calleeSaved y = true) {e : Sym} (h : S.reg y = some e) :
    (m₂.regs.getXReg y).toBitVec = e.eval env := by
  rw [hS.1 y hy]
  exact hm.regs y e h

variable (r : Run) [Kraken.Labels]

/-- A slice of the raw signature, in any state of the frame. -/
theorem wire_bytes (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {s k : Nat}
    (hs : s + k ≤ 6772) :
    BytesAt m.dmem (r.sigPtr + BitVec.ofNat 64 s) (slice r.sigBytes s k) :=
  bytesAt_sub (r.sig_bytesAt hpre hF) (by rw [r.hsig]; exact hs)

/-- **The frame and a slice of the raw signature** make a well-formed environment. -/
theorem wf_wire (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {s k : Nat}
    (hs : s + k ≤ 6772) (hk : 0 < k) : (r.envG m [(r.sigPtr + BitVec.ofNat 64 s, k)]).WF := by
  obtain ⟨hmap, hnw⟩ := sig_reg r hpre hF.2.2.2.1 hs hk
  refine r.envG_wf hpre hF hmap hnw ?_
  have hA := (r.pre_sig hpre).2.2
  have hw := (r.pre_sig hpre).2.1
  unfold Apart NoWrap at *
  rw [Sym.toNat_add_ofNat _ _ (by omega)]
  omega

end

end NativeRustcArm.SphincsVerifyProof.Parse
