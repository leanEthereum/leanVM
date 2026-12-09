module

public import NativeRustcArm.WotsLeaf.Leaf4

/-!
# The leaf's copy to the output (`b43`)

`b43` copies the digits and the leaf to the output after the tag, through the frame's bytes at
`F + 1800`, and jumps to the epilogue. The environment has the frame and the output as regions.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The environment's regions of `b43`: the frame and the output. -/
def regsO (m0 : MachineData) : List (BitVec 64 × Nat) := [(frA m0, 3648), (outA m0, 91)]

end

public section

theorem chunks_bytes {d : DataMem} {a : BitVec 64} {L : List UInt8}
    (h : ∀ j, 8 * j < L.length → BytesAt d (a + BitVec.ofNat 64 (8 * j)) ((L.drop (8 * j)).take 8)) :
    BytesAt d a L := by
  intro i hi
  have h2 := h (i / 8) (by omega) (i % 8) (by simp only [List.length_take, List.length_drop]; omega)
  rw [addr_add_add, show 8 * (i / 8) + i % 8 = i from by omega] at h2
  rw [h2]
  simp
  congr 1
  omega

variable [Labels]

omit [Labels] in
theorem baseO0 (m m0 : MachineData) : (Env.ofMachine m (regsO m0)).base 0 = frA m0 :=
  Env.base_ofMachine m _ _ rfl
omit [Labels] in
theorem baseO1 (m m0 : MachineData) : (Env.ofMachine m (regsO m0)).base 1 = outA m0 :=
  Env.base_ofMachine m _ _ rfl

theorem wfO {m0 m : MachineData} (hpre : WotsLeafPre m0) (hk : Kept m0.dmem m.dmem) :
    (Env.ofMachine m (regsO m0)).WF := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hom : Mapped m0.dmem m0.regs.X0.toBitVec 91 := hpre.2.2.1
  have hon : NoWrap m0.regs.X0.toBitVec 91 := hpre.2.2.2.1
  have hos := g.os
  refine Env.wf_of ⟨⟨fun i hi ↦ hk _ (mapped_frame0 hpre i hi), ?_⟩,
    ⟨fun i hi ↦ hk _ (hom i hi), hon⟩, trivial⟩ ?_
  · show (frA m0).toNat + 3648 ≤ 2 ^ 64
    omega
  · simp only [Env.ofMachine_regions, regsO, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq, List.Pairwise.nil, and_true]
    refine ⟨?_, fun _ h ↦ h.elim⟩
    unfold Apart
    dsimp only [outA]
    omega

theorem match43 {m0 m : MachineData} (hpre : WotsLeafPre m0) (hsp : m.regs.SP.toBitVec = frA m0)
    (hx21 : (m.regs.getXReg .X21).toBitVec = BitVec.ofNat 64 1)
    (hc : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 384) (wordB (outA m0))) :
    Match (Env.ofMachine m (regsO m0)) s43 m := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  refine match_ofMachine ⟨rfl, fun _ ↦ ?_, rfl, fun h ↦ Bool.noConfusion h, trivial⟩ ?_ ⟨?_, trivial⟩
    trivial trivial ⟨?_, trivial⟩
  · show (frA m0).toNat % 16 = 0
    have := g.al
    omega
  · show m.regs.SP.toBitVec = (Env.ofMachine m (regsO m0)).base 0 + BitVec.ofInt 64 0
    rw [baseO0, hsp]; simp
  · exact hx21
  · show (Env.ofMachine m (regsO m0)).load 0 384 8 = (Env.ofMachine m (regsO m0)).base 1 + BitVec.ofInt 64 0
    rw [load_wordB (baseO0 m m0) hc, baseO1]; simp

omit [Labels] in
theorem ld_chunk {m0 m : MachineData} {c0 o n : Nat} {L : List UInt8} (hn : n ≤ 8)
    (h : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 c0) L) (hle : o + n ≤ L.length) [Labels] :
    (List.range n).map (byteOf ((Env.ofMachine m (regsO m0)).load 0 (c0 + o) n)) = (L.drop o).take n := by
  rw [bytes_load hn]
  show bytesOf m.dmem ((Env.ofMachine m (regsO m0)).base 0 + BitVec.ofNat 64 (c0 + o)) n = _
  rw [baseO0, ← addr_add_add]
  exact bytesOf_eq' (BytesAt.slice h o n) (by simp; omega)

end

end NativeRustcArm.WotsLeaf
