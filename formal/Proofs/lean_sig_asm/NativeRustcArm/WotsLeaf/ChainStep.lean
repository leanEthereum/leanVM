module

public import NativeRustcArm.WotsLeaf.ChainStep1
public import NativeRustcArm.WotsLeaf.ChainStep6
public import NativeRustcArm.InlineTh.Model
public import NativeRustcArm.WotsLeaf.ChainHead

/-!
# The hash step meets its statement (AArch64)

**`step_spec`**: the segments composed, `b6` to `b6` or `b3`: the head and `memset` (`seg1`), the
seed and the address into the buffer (`seg2`), the value (`seg3`), the state copy (`seg4`), the
final block (`seg5`), the absorb and `keccak_f` (`seg6`) and the digest copy (`seg7`); the value
is `Sphincs.th` by `hashBytes_short`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf
  NativeRustc.Keccak LeanVM.Protocol.KeccakHash

public section

/-- The step's value is the first 20 bytes of the permuted padded block. -/
theorem stepVal_eq (m0 : MachineData) (i j : Nat) {v : List UInt8} (hv : v.length = 20) :
    stepVal m0 i j v =
      (keccakF (xorBlock (List.replicate 200 0) (finalBlock (seedL m0 ++ adrsOf m0 i j ++ v)))).take 20 := by
  have h : (seedL m0 ++ adrsOf m0 i j ++ v).length < 136 := by
    simp [seedL, length_bytesOf, adrsOf, length_adrsOf', hv]
  unfold stepVal Sphincs.th
  show (hashBytes (seedL m0 ++ adrsOf m0 i j ++ v)).take 20 = _
  rw [NativeRustcArm.InlineTh.hashBytes_short h, List.take_take]
  simp

theorem chgS_roam {m0 : MachineData} (g : Geo m0) {p : BitVec 64} (h : ChgS m0 p) : Roam m0 p := by
  rcases h with h | h | h
  · exact roam_frame g (o := 184) (n := 344) (Or.inl ⟨by omega, by omega⟩) h
  · exact roam_frame g (o := 1816) (n := 416) (Or.inr (Or.inr ⟨by omega, by omega⟩)) h
  · exact roam_below g (k := 192) (by omega) h

variable [Kraken.Labels] in
/-- What the step leaves of `CB` and the chain's cells and bytes. -/
theorem cb_post {m0 mc m' : MachineData} {i j : Nat} {v : List UInt8} (hpre : WotsLeafPre m0)
    (hi : i < 40) (hcs : CS m0 mc i j v) (hG : SG m0 mc m' (j + 1)) :
    CB m0 m' ∧ (m'.regs.getXReg .X19).toBitVec = BitVec.ofNat 64 i ∧
      BytesAt m'.dmem (frA m0 + BitVec.ofNat 64 136) (Sphincs.be32 (UInt32.ofNat i)) ∧
      BytesAt m'.dmem (frA m0 + BitVec.ofNat 64 984) (endsBefore m0 i) := by
  have g := geo_of hpre
  have hE : (endsBefore m0 i).length = 20 * i := length_endsBefore m0 (show i ≤ 40 by omega)
  have eq : ∀ {a b : UInt64}, a.toBitVec = b.toBitVec → a = b := fun h ↦ UInt64.toBitVec_inj.mp h
  refine ⟨CB.roam' hpre hcs.toCB (same_mono hG.same (fun p hp hc ↦ hp (chgS_roam g hc))) ?_ ?_ hG.keptc,
    hG.x19.trans hcs.x19, ?_, ?_⟩
  · intro r hr
    simp only [keptRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact eq (hG.x20.trans hcs.x20.symm)
    · exact eq (hG.x22.trans hcs.x22.symm)
    · exact eq (hG.x26.trans hcs.x26.symm)
    · exact eq (hG.x27.trans hcs.x27.symm)
    · exact eq (hG.x29.trans hcs.x29.symm)
  · exact eq (hG.sp.trans hcs.sp.symm)
  · exact keepS g (by simp [Sphincs.be32]) (Or.inl (by simp [Sphincs.be32])) (Or.inl (by simp [Sphincs.be32])) hG.same hcs.c136
  · exact keepS g (by omega) (Or.inr (by omega)) (Or.inl (by omega)) hG.same hcs.ends

end

public section

variable [Host]

/-- **The hash step.** -/
theorem step_spec : StepSpec := by
  intro k m0 m i j v hp hc hpre hi hcs hj hvl
  have hs0 := hcs.same
  have hAl : (adrsOf m0 i j).length = 22 := length_adrsOf' _ _ _
  have hbl42 : (seedL m0 ++ adrsOf m0 i j).length = 42 := by simp [seedL, length_bytesOf, hAl]
  have hbl62 : (seedL m0 ++ adrsOf m0 i j ++ v).length = 62 := by
    simp [seedL, length_bytesOf, hAl, hvl]
  refine seg1 hp hc hpre hj hvl hcs fun m1 hG1 hz hvc had ↦ ?_
  refine seg2 hp hc hpre hs0 hG1 hz hvl hvc had fun m2 hS2 x21 x23 x24 x25 ↦ ?_
  refine seg3 hp hc hpre hS2 hvl hbl42 x21 x23 x24 x25 fun m3 hS3 y21 y23 y24 y25 ↦ ?_
  refine seg4 hp hc hpre hS3 hbl62 y21 y23 y24 y25 fun m4 hK4 z25 ↦ ?_
  refine seg5 hp hc hpre hK4 hbl62 z25 fun m5 hF5 w25 ↦ ?_
  refine seg6 hp hc hpre hs0 hF5 hbl62 w25 fun m6 hS6 hbytes ↦ ?_
  have hKl : (keccakF (xorBlock (List.replicate 200 0) (finalBlock (seedL m0 ++ adrsOf m0 i j ++ v)))).length = 200 := by
    rw [keccakF, length_stateBytes]
  refine seg7 hp hpre hj hS6 hKl hbytes fun m7 hS7 hv ↦ ?_
  rw [← stepVal_eq m0 i j hvl] at hv
  obtain ⟨hCB, hx19, hc136, hends⟩ := cb_post hpre hi hcs hS7
  refine Eventually.done _ ?_
  by_cases h15 : j + 1 = 15
  · exact Or.inl ⟨h15, by simp [h15], ⟨hCB, hx19, hv, hends⟩⟩
  · exact Or.inr ⟨h15, by simp [h15], ⟨hCB, hS7.x28, hx19, hc136, hv, hends⟩⟩

end

end NativeRustcArm.WotsLeaf
