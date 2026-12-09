module

public import NativeRustcArm.WotsLeaf.ChainStep1
public import NativeRustcArm.WotsLeaf.ChainStep6
public import NativeRustcArm.InlineTh.Model

/-!
# The hash step meets its statement (AArch64)

**`step_spec`**: the segments composed, `b8` to `b8` or `b5`: the head and `memset` (`seg1`), the
seed and the address into the buffer (`seg2`), the value (`seg3`), the state copy (`seg4`), the
final block (`seg5`), the absorb and `keccak_f` (`seg6`) and the digest copy (`seg7`); the value
is `Sphincs.th` by `hashBytes_short`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf
  NativeRustc.Keccak LeanVM.Protocol.KeccakHash

public section

theorem length_chain_fold_s (seed : List UInt8) (key : Sphincs.OtsKey) (i : Nat) :
    ∀ (L : List Nat) (v : List UInt8), v.length = 18 →
      (L.foldl (fun current pos ↦ Sphincs.th seed (key.adrs 0 i.toUInt32 pos.toUInt32) current) v).length = 18
  | [], v, h => h
  | pos :: L, v, _ => by
    apply length_chain_fold_s seed key i L
    simp only [Sphincs.th, List.length_take, length_hashBytes]
    omega

theorem length_chainEnd_s (m0 : MachineData) {i : Nat} (hi : i < 72) : (chainEnd m0 i).length = 18 := by
  unfold chainEnd Sphincs.chain
  apply length_chain_fold_s
  simp [digestsOfMem, hi, length_bytesOf]

theorem length_ends_prefix (m0 : MachineData) {i : Nat} (hi : i ≤ 72) :
    (((List.range i).map (chainEnd m0)).flatten).length = 18 * i := by
  rw [List.length_flatten]
  have : (List.map List.length (List.map (chainEnd m0) (List.range i))) = List.replicate i 18 := by
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_replicate]
    simp only [List.getElem_map, List.getElem_range]
    exact length_chainEnd_s m0 (by omega)
  rw [this]
  simp [Nat.mul_comm]

/-- The step's value is the first 18 bytes of the permuted padded block. -/
theorem stepVal_eq (m0 : MachineData) (i j : Nat) {v : List UInt8} (hv : v.length = 18) :
    stepVal m0 i j v =
      (keccakF (xorBlock (List.replicate 200 0) (finalBlock (seedL m0 ++ adrsOf m0 i j ++ v)))).take 18 := by
  have h : (seedL m0 ++ adrsOf m0 i j ++ v).length < 136 := by
    simp [seedL, length_bytesOf, adrsOf, length_adrsOf', hv]
  unfold stepVal Sphincs.th
  show (hashBytes (seedL m0 ++ adrsOf m0 i j ++ v)).take 18 = _
  rw [NativeRustcArm.InlineTh.hashBytes_short h, List.take_take]
  simp

theorem chgS_roam {m0 : MachineData} (g : Geo m0) {p : BitVec 64} (h : ChgS m0 p) : Roam m0 p := by
  rcases h with h | h | h
  · exact roam_frame g (o := 504) (n := 344) (by omega) h
  · exact roam_frame g (o := 3128) (n := 424) (by omega) h
  · exact roam_below g (k := 192) (by omega) h

variable [Labels] in
/-- What the step leaves of `CB` and the chain's bytes. -/
theorem cb_post {m0 mc m' : MachineData} {i j : Nat} {v : List UInt8} (hpre : WotsLeafPre m0)
    (hi : i < 72) (hcs : CS m0 mc i j v) (hG : SG m0 mc m' (j + 1)) :
    CB m0 m' ∧ (m'.regs.getXReg .X19).toBitVec = BitVec.ofNat 64 i ∧
      BytesAt m'.dmem (frA m0 + BitVec.ofNat 64 1800) (endsBefore m0 i) := by
  have g := geo_of hpre
  have hE : (endsBefore m0 i).length = 18 * i := length_ends_prefix m0 (show i ≤ 72 by omega)
  have eq : ∀ {a b : UInt64}, a.toBitVec = b.toBitVec → a = b := fun h ↦ UInt64.toBitVec_inj.mp h
  refine ⟨CB.roam' hpre hcs.toCB (same_mono hG.same (fun p hp hc ↦ hp (chgS_roam g hc))) ?_ ?_ hG.keptc, ?_, ?_⟩
  · intro r hr
    simp only [keptRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact eq (hG.x20.trans hcs.x20.symm)
    · exact eq (hG.x22.trans hcs.x22.symm)
    · exact eq (hG.x26.trans hcs.x26.symm)
    · exact eq (hG.x27.trans hcs.x27.symm)
    · exact eq (hG.x29.trans hcs.x29.symm)
  · exact eq (hG.sp.trans hcs.sp.symm)
  · rw [hG.x19]; exact hcs.x19
  · exact keepS g (by omega) (by omega) (by omega) hG.same hcs.ends

end

public section

variable [Host]

/-- **The hash step.** -/
theorem step_spec : StepSpec := by
  intro k m0 m i j v hp hc hpre hi hcs hj hvl
  have hs0 := hcs.same
  have hAl : (adrsOf m0 i j).length = 22 := length_adrsOf' _ _ _
  have hbl40 : (seedL m0 ++ adrsOf m0 i j).length = 40 := by simp [seedL, length_bytesOf, hAl]
  have hbl58 : (seedL m0 ++ adrsOf m0 i j ++ v).length = 58 := by
    simp [seedL, length_bytesOf, hAl, hvl]
  refine seg1 hp hc hpre hj hvl hcs fun m1 hG1 hz hvc had ↦ ?_
  refine seg2 hp hc hpre hs0 hG1 hz hvl hvc had fun m2 hS2 x21 x23 x24 x25 ↦ ?_
  refine seg3 hp hc hpre hS2 hvl hbl40 x21 x23 x24 x25 fun m3 hS3 y21 y23 y24 y25 ↦ ?_
  refine seg4 hp hc hpre hS3 hbl58 y21 y23 y24 y25 fun m4 hK4 z25 ↦ ?_
  refine seg5 hp hc hpre hK4 hbl58 z25 fun m5 hF5 w25 ↦ ?_
  refine seg6 hp hc hpre hs0 hF5 hbl58 w25 fun m6 hS6 hbytes ↦ ?_
  have hKl : (keccakF (xorBlock (List.replicate 200 0) (finalBlock (seedL m0 ++ adrsOf m0 i j ++ v)))).length = 200 := by
    rw [keccakF, length_stateBytes]
  refine seg7 hp hpre hj hS6 hKl hbytes fun m7 hS7 hv ↦ ?_
  rw [← stepVal_eq m0 i j hvl] at hv
  obtain ⟨hCB, hx19, hends⟩ := cb_post hpre hi hcs hS7
  refine Eventually.done _ ?_
  by_cases h3 : j + 1 = 3
  · exact Or.inl ⟨h3, by simp [h3], ⟨hCB, hx19, hv, hends⟩⟩
  · refine Or.inr ⟨h3, by simp [h3], ⟨hCB, hx19, hS7.x28, ?_, hv, hends⟩⟩
    exact keepS (geo_of hpre) (by simp [Sphincs.be32]) (by simp [Sphincs.be32]) (by simp [Sphincs.be32])
      hS7.same hcs.c424

end

end NativeRustcArm.WotsLeaf
