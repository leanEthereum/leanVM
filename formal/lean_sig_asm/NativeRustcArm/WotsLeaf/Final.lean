module

public import NativeRustcArm.WotsLeaf.Epi
public import NativeRustcArm.WotsLeaf.ChainHead
public import NativeRustcArm.WotsLeaf.LeafSpec
public import NativeRustcArm.Callees

/-!
# `wots_leaf` meets its contract (AArch64)

The regions composed: the prologue, the hash call, the digit loop and the sum (`enc_hash`,
`enc_digits`, `enc_sum`: from the entry to the `None` exit `b34` or to `b6` with `Ready`), the
chains (`ChainsSpec`: `b6` to `b37`), the leaf (`LeafSpec`: `b37` to `b35`) and the epilogue.
**`wots_leaf_spec_of`**: from the chains' and the leaf's statements, `wots_leaf` placed anywhere
meets `WotsLeafPre`, `WotsLeafPost`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

theorem length_chainEnds (m0 : MachineData) : (chainEnds m0).length = 1296 := by
  unfold chainEnds
  rw [List.length_flatten]
  have : (List.map List.length (List.map (chainEnd m0) (List.range 72))) = List.replicate 72 18 := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_replicate]
    simp only [List.getElem_map, List.getElem_range]
    exact length_chainEnd m0 h1
  rw [this]
  simp

variable [Labels]

/-- The round constants are as at the entry. -/
theorem rc_of_same {m0 m : MachineData} (hpre : WotsLeafPre m0) (hs : SameOutside m0.dmem m.dmem (ChgW m0)) :
    BytesAt m.dmem rcAddr rcBytes := by
  have g := geo_of hpre
  have hmst := stk_toNat g
  obtain ⟨-, ⟨hrcb, hrcn, hrca⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrco⟩ := hpre
  have hrcn' : rcAddr.toNat + 192 ≤ 2 ^ 64 := hrcn
  unfold Apart at hrca hrco
  rw [hmst] at hrca
  have hl : rcBytes.length = 192 := by
    rw [rcBytes, List.length_flatMap]
    simp only [NativeRustc.length_wordBytes]
    rfl
  intro i hi
  rw [hl] at hi
  rw [hs _ (not_chg (a := rcAddr) (n := 192) g hrcn' hrco (by
    have : wotsLeafStack = 4240 := rfl
    rw [this] at hrca
    have hs := g.s
    exact hrca.imp id fun h ↦ by omega) hi)]
  exact hrcb i (by rw [hl]; exact hi)

/-- The chains' end state is the leaf's start state. -/
theorem leafIn_of {m0 m : MachineData} (hpre : WotsLeafPre m0) (h : AtEnds m0 m) :
    LeafIn m0 m (chainEnds m0) :=
  ⟨length_chainEnds m0, h.sp, h.x20, h.x26, h.c384, h.slots, h.c28, h.c16, h.c12, h.digits, h.ends,
    rc_of_same hpre h.same, h.same, h.kept⟩

end

public section

variable [Host]

/-- **`wots_leaf` meets its contract**, given the chains' and the leaf's regions. -/
theorem wots_leaf_spec_of (hCh : ChainsSpec) (hLf : LeafSpec) {k : Nat}
    (hp : Placed code k) (hc : Callees) :
    Spec (Labels.label entryLabel) WotsLeafPre WotsLeafPost := by
  intro m0 hpre
  rw [hp.label entry_at]
  obtain ⟨-, -, -, -, -, hhash⟩ := id hc
  refine Eventually.bind (enc_hash hp hhash hpre) fun st1 ⟨pc1, hH⟩ ↦ ?_
  obtain ⟨m1, pc⟩ := st1
  simp only at pc1
  subst pc1
  refine Eventually.bind (enc_digits hp hpre hH) fun st2 ⟨pc2, hL⟩ ↦ ?_
  obtain ⟨m2, pc⟩ := st2
  simp only at pc2
  subst pc2
  refine Eventually.bind (enc_sum hp hpre hH hL) fun st3 h ↦ ?_
  obtain ⟨m3, pc⟩ := st3
  rcases h with ⟨pc3, hcw, hEp⟩ | ⟨pc3, hcw, hR⟩
  · simp only at pc3
    subst pc3
    refine Eventually.bind (exit_none hp hpre hEp) fun st4 ⟨pc4, hb, hs, hS⟩ ↦ ?_
    exact .done _ ⟨pc4, post_none hcw hb hs hS⟩
  · simp only at pc3
    subst pc3
    refine Eventually.bind (hCh k hp hc hpre hR) fun st4 ⟨pc4, hA⟩ ↦ ?_
    obtain ⟨m4, pc⟩ := st4
    simp only at pc4
    subst pc4
    refine Eventually.bind (hLf hp hc hpre (leafIn_of hpre hA)) fun st5 ⟨pc5, hO⟩ ↦ ?_
    obtain ⟨m5, pc⟩ := st5
    simp only at pc5
    subst pc5
    refine Eventually.bind (epilogue hp hpre hO.ep.sp hO.ep.slots hO.ep.kept) fun st6 ⟨pc6, hdm, hS⟩ ↦ ?_
    have hcw' := hcw
    simp only [encOf, seedA, keyA, msgA] at hcw'
    have hw : Sphincs.wotsLeaf (bytesOf m0.dmem m0.regs.X1.toBitVec 18) (keyOfMem m0.dmem m0.regs.X2.toBitVec)
        (bytesOf m0.dmem m0.regs.X3.toBitVec 18) (UInt32.ofNat m0.regs.X4.toNat)
        (digestsOfMem m0.dmem m0.regs.X5.toBitVec 72) = some (digOf m0, leafOf m0 (chainEnds m0)) := by
      simp only [Sphincs.wotsLeaf, Sphincs.encode, hcw', Option.map_some]
      rfl
    exact .done _ ⟨pc6, post_some hw (by rw [hdm]; exact hO.out) (by rw [hdm]; exact hO.ep.same) hS⟩

end

end NativeRustcArm.WotsLeaf
