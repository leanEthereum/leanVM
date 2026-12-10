module

public import NativeRustcArm.WotsLeaf.Exec
public import NativeRustcArm.WotsLeaf.Inv
public import NativeRustcArm.WotsLeaf.Bytes
public import NativeRustcArm.Callees
public import NativeRustcArm.WotsLeaf.KeyMath
public import NativeRustcArm.WotsLeaf.Places

/-!
# The prologue

`b0` writes the 62-byte encoding input at `F + 832`, the key's layer, tree and leaf at `F + 20`,
`F + 8` and `F + 16`, the pointers at `F + 80`, `F + 88`, `F + 128` and `F + 136`, and saves the
callee-saved registers (`B0`, `B0k`); it calls `keccak256::hash`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The environment's regions of the prologue's blocks: the frame, the seed, the key, the message. -/
def regs0 (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(frA m0, 2032), (seedA m0, 18), (keyA m0, 24), (msgA m0, 18)]

end

public section

variable [Labels]

theorem wf0 {m0 : MachineData} (hpre : WotsLeafPre m0) : (Env.ofMachine m0 (regs0 m0)).WF := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hmap := mapped_frame0 hpre
  obtain ⟨-, -, -, -, hp, hnp, hk, hnk, hx, hnx, -⟩ := hpre
  have hlt := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hl := m0.regs.SP.toBitVec.isLt
  refine Env.wf_of ⟨⟨hmap, ?_⟩, ⟨hp, hnp⟩, ⟨hk, hnk⟩, ⟨hx, hnx⟩, trivial⟩ ?_
  · show (frA m0).toNat + 2032 ≤ 2 ^ 64
    have := g.s
    omega
  · simp only [Env.ofMachine_regions, regs0, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    unfold Apart
    dsimp only [seedA, keyA, msgA]
    have := g.s
    have := g.ps
    have := g.ks
    have := g.xs
    have := g.pk
    have := g.px
    have := g.kx
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, fun _ h => h.elim⟩⟩ <;> omega

end

public section

variable [Labels]

omit [Labels] in
theorem base0 (m0 : MachineData) : (Env.ofMachine m0 (regs0 m0)).base 0 = frA m0 :=
  Env.base_ofMachine m0 _ _ rfl
omit [Labels] in
theorem base1 (m0 : MachineData) : (Env.ofMachine m0 (regs0 m0)).base 1 = seedA m0 :=
  Env.base_ofMachine m0 _ _ rfl
omit [Labels] in
theorem base2 (m0 : MachineData) : (Env.ofMachine m0 (regs0 m0)).base 2 = keyA m0 :=
  Env.base_ofMachine m0 _ _ rfl
omit [Labels] in
theorem base3 (m0 : MachineData) : (Env.ofMachine m0 (regs0 m0)).base 3 = msgA m0 :=
  Env.base_ofMachine m0 _ _ rfl

/-- The entry's symbolic state describes the entry. -/
theorem match0 {m0 : MachineData} (hpre : WotsLeafPre m0) :
    Match (Env.ofMachine m0 (regs0 m0)) entryS m0 := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  refine match_ofMachine ⟨rfl, fun _ => ?_, rfl, fun h => Bool.noConfusion h, rfl,
    fun h => Bool.noConfusion h, rfl, fun h => Bool.noConfusion h, trivial⟩ ?_ ⟨?_, ?_, ?_, trivial⟩
    trivial trivial trivial
  · show (frA m0).toNat % 16 = 0
    have := g.al
    omega
  · show m0.regs.SP.toBitVec = frA m0 + BitVec.ofInt 64 2032
    show _ = m0.regs.SP.toBitVec - 2032#64 + BitVec.ofInt 64 2032
    exact (BitVec.sub_add_cancel _ _).symm
  · show (m0.regs.getXReg .X1).toBitVec = seedA m0 + BitVec.ofInt 64 0
    simp [seedA]; rfl
  · show (m0.regs.getXReg .X2).toBitVec = keyA m0 + BitVec.ofInt 64 0
    simp [keyA]; rfl
  · show (m0.regs.getXReg .X3).toBitVec = msgA m0 + BitVec.ofInt 64 0
    simp [msgA]; rfl


omit [Labels] in
/-- The prologue's writes, each the newest of its bytes. -/
theorem b0_cov : covers (after b0 entryS).mem 0 890 4 (.un .rev .W32 (.reg .X4)) = true ∧
    covers (after b0 entryS).mem 0 888 2 (.load 3 16 2) = true ∧
    covers (after b0 entryS).mem 0 864 8 (.lit 0) = true ∧
    covers (after b0 entryS).mem 0 850 1 (.load 2 0 1) = true ∧
    covers (after b0 entryS).mem 0 880 8 (.load 3 8 8) = true ∧
    covers (after b0 entryS).mem 0 872 8 (.load 3 0 8) = true ∧
    covers (after b0 entryS).mem 0 20 4 (.load 2 0 1) = true ∧
    covers (after b0 entryS).mem 0 848 2 (.load 1 16 2) = true ∧
    covers (after b0 entryS).mem 0 860 4 (.un .rev .W32 (.load 2 16 4)) = true ∧
    covers (after b0 entryS).mem 0 16 4 (.un .rev .W32 (.load 2 16 4)) = true ∧
    covers (after b0 entryS).mem 0 859 1 (.lit 7) = true ∧
    covers (after b0 entryS).mem 0 851 8 (.un .rev .W64 (.load 2 8 8)) = true ∧
    covers (after b0 entryS).mem 0 8 8 (.un .rev .W64 (.load 2 8 8)) = true ∧
    covers (after b0 entryS).mem 0 840 8 (.load 1 8 8) = true ∧
    covers (after b0 entryS).mem 0 832 8 (.load 1 0 8) = true ∧
    covers (after b0 entryS).mem 0 128 8 (.ptr 2 0) = true ∧
    covers (after b0 entryS).mem 0 136 8 (.ptr 1 0) = true ∧
    covers (after b0 entryS).mem 0 88 8 (.reg .X5) = true ∧
    covers (after b0 entryS).mem 0 80 8 (.reg .X0) = true ∧
    (∀ p ∈ slotList, covers (after b0 entryS).mem 0 p.1 8 (.reg p.2) = true) := by
  decide +kernel

omit [Labels] in
theorem b0_mem : ∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 2032 := by
  decide +kernel


/-- A block's writes in the frame change only the frame. -/
theorem written_frame {m0 : MachineData} (hpre : WotsLeafPre m0) {S : SState}
    (hS : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 2032) {a : BitVec 64}
    (h : Written (Env.ofMachine m0 (regs0 m0)) S a) : InRange (frA m0) 2032 a := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hr, hn⟩ := hS w hw
  rw [hr] at hb
  have hb' : (regs0 m0)[0]? = some (frA m0, 2032) := rfl
  have := Option.some.inj (hb.symm.trans hb')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
  rw [inRange_iff (by omega)]
  omega

omit [Labels] in
theorem b0_regs : (after b0 entryS).reg .X0 = some (.ptr 0 184) ∧
    (after b0 entryS).reg .X1 = some (.ptr 0 832) ∧ (after b0 entryS).reg .X2 = some (.lit 62) ∧
    (after b0 entryS).reg .X26 = some (.ptr 0 832) ∧ (after b0 entryS).reg .X27 = some (.ptr 0 184) ∧
    (after b0 entryS).reg .X29 = some (.ptr 0 1936) ∧ (after b0 entryS).sp = .ptr 0 0 := by
  decide +kernel

/-- The bytes of a word. -/
@[expose] def wordB (x : BitVec 64) : List UInt8 := (List.range 8).map (byteOf x)

/-- What the prologue leaves. -/
structure B0 (m0 m1 : MachineData) : Prop where
  sp : m1.regs.SP.toBitVec = frA m0
  x0 : (m1.regs.getXReg .X0).toBitVec = frA m0 + BitVec.ofNat 64 184
  x1 : (m1.regs.getXReg .X1).toBitVec = frA m0 + BitVec.ofNat 64 832
  x2 : (m1.regs.getXReg .X2).toBitVec = BitVec.ofNat 64 62
  x26 : (m1.regs.getXReg .X26).toBitVec = frA m0 + BitVec.ofNat 64 832
  x27 : (m1.regs.getXReg .X27).toBitVec = frA m0 + BitVec.ofNat 64 184
  x29 : (m1.regs.getXReg .X29).toBitVec = frA m0 + BitVec.ofNat 64 1936
  c80 : BytesAt m1.dmem (frA m0 + BitVec.ofNat 64 80) (wordB (outA m0))
  c88 : BytesAt m1.dmem (frA m0 + BitVec.ofNat 64 88) (wordB (sigA m0))
  c128 : BytesAt m1.dmem (frA m0 + BitVec.ofNat 64 128) (wordB (keyA m0))
  c136 : BytesAt m1.dmem (frA m0 + BitVec.ofNat 64 136) (wordB (seedA m0))
  slots : ∀ p ∈ slotList, BytesAt m1.dmem (frA m0 + BitVec.ofNat 64 p.1)
    (wordB (m0.regs.getXReg p.2).toBitVec)
  same : SameOutside m0.dmem m1.dmem (InRange (frA m0) 2032)
  kept : Kept m0.dmem m1.dmem

theorem b0_post {m0 m1 : MachineData} (hpre : WotsLeafPre m0)
    (hm : Match (Env.ofMachine m0 (regs0 m0)) (after b0 entryS) m1) : B0 m0 m1 := by
  have hwf := wf0 hpre
  have hb : (Env.ofMachine m0 (regs0 m0)).regions[0]? = some (frA m0, 2032) := rfl
  obtain ⟨r0, r1, r2, r26, r27, r29, rsp⟩ := b0_regs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ckey, cseed, c88, c80, cslots⟩ := b0_cov
  have hf : ∀ n : Nat, (Env.ofMachine m0 (regs0 m0)).base 0 + BitVec.ofInt 64 (n : Int) =
      frA m0 + BitVec.ofNat 64 n := fun n => by rw [base0, BitVec.ofInt_natCast]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm.sp]; show (Env.ofMachine m0 (regs0 m0)).base 0 + BitVec.ofInt 64 0 = _
    rw [base0]; simp
  · rw [hm.regs .X0 _ r0]; exact hf 184
  · rw [hm.regs .X1 _ r1]; exact hf 832
  · rw [hm.regs .X2 _ r2]; rfl
  · rw [hm.regs .X26 _ r26]; exact hf 832
  · rw [hm.regs .X27 _ r27]; exact hf 184
  · rw [hm.regs .X29 _ r29]; exact hf 1936
  · exact bytesAt_write_val hm hb (by decide) c80
  · exact bytesAt_write_val hm hb (by decide) c88
  · have := bytesAt_write_val hm hb (by decide) ckey
    have e : Sym.eval (Env.ofMachine m0 (regs0 m0)) (.ptr 2 0) = keyA m0 := by
      show (Env.ofMachine m0 (regs0 m0)).base 2 + BitVec.ofInt 64 0 = _
      rw [base2]; simp
    rw [e] at this
    exact this
  · have := bytesAt_write_val hm hb (by decide) cseed
    have e : Sym.eval (Env.ofMachine m0 (regs0 m0)) (.ptr 1 0) = seedA m0 := by
      show (Env.ofMachine m0 (regs0 m0)).base 1 + BitVec.ofInt 64 0 = _
      rw [base1]; simp
    rw [e] at this
    exact this
  · intro p hp
    have hle : p.1 + 8 ≤ 2032 := by
      simp only [slotList, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact bytesAt_write_val hm hb hle (cslots p hp)
  · exact fun p hp ↦ hm.get?_mem0 hwf fun h ↦ hp (written_frame hpre (fun w hw ↦ b0_mem w hw) h)
  · exact hm.kept hwf


omit [Labels] in
/-- The bytes of a load from a region, as a slice of the region's bytes at the entry. -/
theorem load_slice {m0 : MachineData} {r o n N : Nat} {A : BitVec 64} (hn : n ≤ 8) (hle : o + n ≤ N)
    (hbase : (Env.ofMachine m0 (regs0 m0)).base r = A) :
    (List.range n).map (byteOf ((Env.ofMachine m0 (regs0 m0)).load r o n)) =
      ((bytesOf m0.dmem A N).drop o).take n := by
  rw [bytes_load hn]
  show bytesOf m0.dmem ((Env.ofMachine m0 (regs0 m0)).base r + BitVec.ofNat 64 o) n = _
  rw [hbase]
  exact Hasher.bytesOf_add _ _ hle

/-- A one-byte word: the layer's. -/
@[expose] def layerW (l : Nat) : List UInt8 := (List.range 4).map (byteOf (BitVec.ofNat 64 l))

/-- The key's fields as the prologue writes them. -/
structure B0k (m0 m1 : MachineData) : Prop where
  input : BytesAt m1.dmem (frA m0 + BitVec.ofNat 64 832)
    (Sphincs.encodeInput (bytesOf m0.dmem (seedA m0) 18) (keyOfMem m0.dmem (keyA m0))
      (bytesOf m0.dmem (msgA m0) 18) (UInt32.ofNat m0.regs.X4.toNat))
  c20 : BytesAt m1.dmem (frA m0 + BitVec.ofNat 64 20) (layerW (keyOfMem m0.dmem (keyA m0)).layer)
  c8 : BytesAt m1.dmem (frA m0 + BitVec.ofNat 64 8) (Sphincs.be64 (keyOfMem m0.dmem (keyA m0)).tree)
  c16 : BytesAt m1.dmem (frA m0 + BitVec.ofNat 64 16) (Sphincs.be32 (keyOfMem m0.dmem (keyA m0)).leaf)

theorem b0_key {m0 m1 : MachineData}
    (hm : Match (Env.ofMachine m0 (regs0 m0)) (after b0 entryS) m1) : B0k m0 m1 := by
  have hb : (Env.ofMachine m0 (regs0 m0)).regions[0]? = some (frA m0, 2032) := rfl
  obtain ⟨cx4, cm2, c0, cl, cm8, cm0, c20, cs16, cl32, c16, c7, ct, c8, cs8, cs0, -, -, -, -, -⟩ := b0_cov
  let env := Env.ofMachine m0 (regs0 m0)
  have lenS : ∀ (d : DataMem) (a : BitVec 64) (N o n : Nat), o + n ≤ N →
      (((bytesOf d a N).drop o).take n).length = n := fun d a N o n h => by
    simp [length_bytesOf]; omega
  have ev : ∀ r o n, Sym.eval env (.load r o n) = env.load r o n := fun _ _ _ => rfl
  -- the seed and the message
  have hS : BytesAt m1.dmem (frA m0 + BitVec.ofNat 64 832) (bytesOf m0.dmem (seedA m0) 18) := by
    have s0 := bytesAt_write_val hm hb (by decide) cs0
    have s1 := bytesAt_write_val hm hb (by decide) cs8
    have s2 := bytesAt_write_val hm hb (by decide) cs16
    rw [ev, load_slice (N := 18) (by decide) (by decide) (base1 m0)] at s0 s1 s2
    have := BytesAt.cat' s0 (BytesAt.cat' s1 s2 (by rw [lenS _ _ _ _ _ (by decide)]) ) (by rw [lenS _ _ _ _ _ (by decide)])
    rwa [split3 _ (a := 8) (b := 8) (c := 2) (by simp [length_bytesOf])] at this
  have hM : BytesAt m1.dmem (frA m0 + BitVec.ofNat 64 872) (bytesOf m0.dmem (msgA m0) 18) := by
    have s0 := bytesAt_write_val hm hb (by decide) cm0
    have s1 := bytesAt_write_val hm hb (by decide) cm8
    have s2 := bytesAt_write_val hm hb (by decide) cm2
    rw [ev, load_slice (N := 18) (by decide) (by decide) (base3 m0)] at s0 s1 s2
    have := BytesAt.cat' s0 (BytesAt.cat' s1 s2 (by rw [lenS _ _ _ _ _ (by decide)]) ) (by rw [lenS _ _ _ _ _ (by decide)])
    rwa [split3 _ (a := 8) (b := 8) (c := 2) (by simp [length_bytesOf])] at this
  -- the key's fields
  have hkey : keyOfMem m0.dmem (keyA m0) = ⟨leNat (bytesOf m0.dmem (keyA m0) 1),
      UInt64.ofNat (leNat (bytesOf m0.dmem (keyA m0 + BitVec.ofNat 64 8) 8)),
      UInt32.ofNat (leNat (bytesOf m0.dmem (keyA m0 + BitVec.ofNat 64 16) 4))⟩ := rfl
  have hk0 : keyA m0 + BitVec.ofNat 64 0 = keyA m0 := by simp
  have hlayer : (List.range 1).map (byteOf (env.load 2 0 1)) =
      [(leNat (bytesOf m0.dmem (keyA m0) 1)).toUInt8] := by
    rw [bytes_load (by decide)]
    show bytesOf m0.dmem (env.base 2 + BitVec.ofNat 64 0) 1 = _
    rw [base2, hk0]
    obtain ⟨b, hb1⟩ : ∃ b, bytesOf m0.dmem (keyA m0) 1 = [b] := ⟨_, rfl⟩
    rw [hb1, leNat_one_toUInt8]
  have htree : (List.range 8).map (byteOf (UnOp.apply .rev .W64 (env.load 2 8 8))) =
      Sphincs.be64 (keyOfMem m0.dmem (keyA m0)).tree := by
    rw [bytes_rev64, uint64_ofBitVec_load, base2]
    rfl
  have hleaf : (List.range 4).map (byteOf (UnOp.apply .rev .W32 (env.load 2 16 4))) =
      Sphincs.be32 (keyOfMem m0.dmem (keyA m0)).leaf := by
    rw [bytes_rev32, uint32_ofNat_load, base2]
    rfl
  have hadrs : BytesAt m1.dmem (frA m0 + BitVec.ofNat 64 850)
      ((keyOfMem m0.dmem (keyA m0)).adrs 7 0 0) := by
    have a0 := bytesAt_write_val hm hb (by decide) cl
    have a1 := bytesAt_write_val hm hb (by decide) ct
    have a2 := bytesAt_write_val hm hb (by decide) c7
    have a3 := bytesAt_write_val hm hb (by decide) cl32
    have a4 := bytesAt_write_val hm hb (by decide) c0
    rw [ev, hlayer] at a0
    rw [show Sym.eval env (.un .rev .W64 (.load 2 8 8)) = UnOp.apply .rev .W64 (env.load 2 8 8) from rfl,
      htree] at a1
    rw [show Sym.eval env (.un .rev .W32 (.load 2 16 4)) = UnOp.apply .rev .W32 (env.load 2 16 4) from rfl,
      hleaf] at a3
    have h7 : (List.range 1).map (byteOf (Sym.eval env (.lit 7))) = [7] := by
      show (List.range 1).map (byteOf (BitVec.ofNat 64 7)) = [7]
      decide
    have h0 : (List.range 8).map (byteOf (Sym.eval env (.lit 0))) =
        Sphincs.be32 0 ++ Sphincs.be32 0 := by
      show (List.range 8).map (byteOf (BitVec.ofNat 64 0)) = _
      decide
    rw [h7] at a2
    rw [h0] at a4
    rw [hkey]
    show BytesAt m1.dmem _ ([_] ++ (Sphincs.be64 _ ++ ([7] ++ (Sphincs.be32 _ ++ (Sphincs.be32 0 ++ Sphincs.be32 0)))))
    refine BytesAt.cat' a0 (BytesAt.cat' a1 (BytesAt.cat' a2 (BytesAt.cat' a3 a4 ?_) ?_) ?_) ?_ <;>
      simp [Sphincs.be64, Sphincs.be32]
  have hc : BytesAt m1.dmem (frA m0 + BitVec.ofNat 64 890) (Sphincs.be32 (UInt32.ofNat m0.regs.X4.toNat)) := by
    have := bytesAt_write_val hm hb (by decide) cx4
    rw [show Sym.eval env (.un .rev .W32 (.reg .X4)) = UnOp.apply .rev .W32 (m0.regs.getXReg .X4).toBitVec from rfl,
      bytes_rev32] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine BytesAt.cat' (BytesAt.cat' (BytesAt.cat' hS hadrs ?_) hM ?_) hc ?_ <;>
      simp [length_bytesOf, Sphincs.OtsKey.adrs, Sphincs.adrs, Sphincs.be64, Sphincs.be32]
  · have := bytesAt_write_val hm hb (by decide) c20
    rw [ev, env_load_eq, base2, hk0] at this
    exact this
  · have := bytesAt_write_val hm hb (by decide) c8
    rw [show Sym.eval env (.un .rev .W64 (.load 2 8 8)) = UnOp.apply .rev .W64 (env.load 2 8 8) from rfl,
      htree] at this
    exact this
  · have := bytesAt_write_val hm hb (by decide) c16
    rw [show Sym.eval env (.un .rev .W32 (.load 2 16 4)) = UnOp.apply .rev .W32 (env.load 2 16 4) from rfl,
      hleaf] at this
    exact this


end

end NativeRustcArm.WotsLeaf
