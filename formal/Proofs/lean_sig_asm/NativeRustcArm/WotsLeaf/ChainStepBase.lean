module

public import NativeRustcArm.WotsLeaf.ChainStepSpec
public import NativeRustcArm.WotsLeaf.ChainKeep

/-!
# The hash step's frame facts (AArch64)

`ChgS`: the bytes the step changes (the hasher's area, the value and address cells with the state
and block copies, and the stack below the frame); `SG`: what the machine keeps through the step;
`regsStep`, `wfStep`: the environment of the step's blocks (the frame and the seed); byte facts kept
across a call.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The bytes the step changes: the hasher's 344 bytes, `F + 1816 .. 2232`, the stack below. -/
def ChgS (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (frA m0 + BitVec.ofNat 64 184) 344 p ∨ InRange (frA m0 + BitVec.ofNat 64 1816) 416 p ∨
    InRange (frA m0 - BitVec.ofNat 64 192) 192 p

/-- The environment's regions of the step's blocks: the frame and the seed. -/
def regsStep (m0 : MachineData) : List (BitVec 64 × Nat) := [(frA m0, 2336), (seedA m0, 20)]

/-- What the machine keeps through the step, `mc` the state at `b6`: the position `j` in `X28`,
the chain's index in `X19` as at `b6`. -/
structure SG (m0 mc m : MachineData) (j : Nat) : Prop where
  sp : m.regs.SP.toBitVec = frA m0
  x20 : (m.regs.getXReg .X20).toBitVec = seedA m0
  x22 : (m.regs.getXReg .X22).toBitVec = frA m0 + BitVec.ofNat 64 384
  x26 : (m.regs.getXReg .X26).toBitVec = frA m0 + BitVec.ofNat 64 1872
  x27 : (m.regs.getXReg .X27).toBitVec = BitVec.ofNat 64 136
  x29 : (m.regs.getXReg .X29).toBitVec = frA m0 + BitVec.ofNat 64 2240
  x28 : (m.regs.getXReg .X28).toBitVec = BitVec.ofNat 64 j
  x19 : (m.regs.getXReg .X19).toBitVec = (mc.regs.getXReg .X19).toBitVec
  same : SameOutside mc.dmem m.dmem (ChgS m0)
  kept : Kept m0.dmem m.dmem
  keptc : Kept mc.dmem m.dmem

end

public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem baseStep0 (m m0 : MachineData) : (Env.ofMachine m (regsStep m0)).base 0 = frA m0 :=
  Env.base_ofMachine m _ _ rfl
omit [Kraken.Labels] in
theorem baseStep1 (m m0 : MachineData) : (Env.ofMachine m (regsStep m0)).base 1 = seedA m0 :=
  Env.base_ofMachine m _ _ rfl

theorem wfStep {m0 m : MachineData} (hpre : WotsLeafPre m0) (hk : Kept m0.dmem m.dmem) :
    (Env.ofMachine m (regsStep m0)).WF := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hmap := mapped_frame0 hpre
  obtain ⟨-, -, -, -, hp, hnp, -⟩ := hpre
  refine Env.wf_of ⟨⟨fun i hi ↦ hk _ (hmap i hi), ?_⟩, ⟨fun i hi ↦ hk _ (hp i hi), hnp⟩, trivial⟩ ?_
  · show (frA m0).toNat + 2336 ≤ 2 ^ 64
    omega
  · simp only [Env.ofMachine_regions, regsStep, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq, List.Pairwise.nil, and_true]
    refine ⟨?_, fun _ h ↦ h.elim⟩
    unfold Apart
    have := g.ps
    dsimp only [seedA]
    omega

omit [Kraken.Labels] in
theorem chgS_sub {m0 : MachineData} (g : Geo m0) {p : BitVec 64} (h : ChgS m0 p) : ChgW m0 p := by
  rcases h with h | h | h
  · exact chg_sub g (o := 184) (n := 344) (by omega) h
  · exact chg_sub g (o := 1816) (n := 416) (by omega) h
  · exact chg_below g (k := 192) (by omega) h

omit [Kraken.Labels] in
theorem BytesAt.sliceF {d : DataMem} {F : BitVec 64} {c : Nat} {bs : List UInt8}
    (h : BytesAt d (F + BitVec.ofNat 64 c) bs) (o n : Nat) :
    BytesAt d (F + BitVec.ofNat 64 (c + o)) ((bs.drop o).take n) := by
  have := BytesAt.slice h o n
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this

omit [Kraken.Labels] in
theorem same_mono {d d' : DataMem} {W P : BitVec 64 → Prop} (h : SameOutside d d' W)
    (hP : ∀ p, ¬P p → ¬W p) : SameOutside d d' P := fun p hp ↦ h p (hP p hp)

omit [Kraken.Labels] in
theorem byteOf_ofNat_zero (l : Nat) : byteOf (BitVec.ofNat 64 l) 0 = l.toUInt8 := by
  apply UInt8.toNat.inj
  simp only [byteOf, UInt8.toNat_ofNat', BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    Nat.toUInt8_eq]
  rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 2 ^ 64)]

omit [Kraken.Labels] in
/-- The low two bytes of a value have its low two bytes. -/
theorem byteOf_bytes02 (x : BitVec 64) {t : Nat} (ht : t < 2) :
    byteOf (UnOp.apply (.bytes 0 2) .W64 x) t = byteOf x t := by
  have hx := x.isLt
  simp only [UnOp.apply, byteOf_mod, Sym.bytesOf, BitVec.toNat_ofNat]
  interval_cases t
  · simp
  · simp
    congr 1
    omega

omit [Kraken.Labels] in
theorem same_trans {d d' d'' : DataMem} {P Q : BitVec 64 → Prop} (h1 : SameOutside d d' P)
    (h2 : SameOutside d' d'' Q) (hQ : ∀ p, Q p → P p) : SameOutside d d'' P := fun p hp ↦ by
  rw [h2 p fun h ↦ hp (hQ p h), h1 p hp]

omit [Kraken.Labels] in
/-- **Bytes of the frame kept** outside `ChgS`. -/
theorem keepS {d d' : DataMem} {m0 : MachineData} {c : Nat} {bs : List UInt8}
    (g : Geo m0) (hcl : c + bs.length ≤ 2336)
    (hd1 : c + bs.length ≤ 184 ∨ 528 ≤ c) (hd2 : c + bs.length ≤ 1816 ∨ 2232 ≤ c)
    (hs : SameOutside d d' (ChgS m0)) (h : BytesAt d (frA m0 + BitVec.ofNat 64 c) bs) :
    BytesAt d' (frA m0 + BitVec.ofNat 64 c) bs := by
  have hf := frA_toNat g
  have hsp := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  intro i hi
  have e : frA m0 + BitVec.ofNat 64 c + BitVec.ofNat 64 i = frA m0 + BitVec.ofNat 64 (c + i) :=
    addr_add_add _ _ _
  rw [e, hs]
  · rw [← e]; exact h i hi
  · rintro (hr | hr | hr)
    · rw [inRange_add_iff (by omega) (by omega) (by omega)] at hr; omega
    · rw [inRange_add_iff (by omega) (by omega) (by omega)] at hr; omega
    · exact not_inRange_below (by omega) (by omega) hr

omit [Kraken.Labels] in
/-- **Bytes of the frame kept** outside one range of it. -/
theorem keepF {d d' : DataMem} {F : BitVec 64} {o n c : Nat} {bs : List UInt8}
    (hF : F.toNat + 2336 ≤ 2 ^ 64) (hon : o + n ≤ 2336) (hcl : c + bs.length ≤ 2336)
    (hdisj : c + bs.length ≤ o ∨ o + n ≤ c)
    (hs : SameOutside d d' (InRange (F + BitVec.ofNat 64 o) n))
    (h : BytesAt d (F + BitVec.ofNat 64 c) bs) : BytesAt d' (F + BitVec.ofNat 64 c) bs := by
  intro i hi
  have e : F + BitVec.ofNat 64 c + BitVec.ofNat 64 i = F + BitVec.ofNat 64 (c + i) :=
    addr_add_add _ _ _
  rw [e, hs]
  · rw [← e]; exact h i hi
  · intro hr
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact absurd hr (by simp [InRange])
    · rw [inRange_add_iff (by omega) (by omega) hn] at hr; omega

/-- The seed's bytes in a state that changes only what `ChgW` allows. -/
theorem seed_at {m0 m : MachineData} (hpre : WotsLeafPre m0)
    (hs : SameOutside m0.dmem m.dmem (ChgW m0)) :
    BytesAt m.dmem (seedA m0) (bytesOf m0.dmem (seedA m0) 20) := by
  have g := geo_of hpre
  obtain ⟨-, -, -, -, hp, -⟩ := hpre
  intro i hi
  rw [length_bytesOf] at hi
  have h0 := bytesAt_bytesOf hp i (by rw [length_bytesOf]; exact hi)
  have e : seedA m0 + BitVec.ofNat 64 i = seedA m0 + BitVec.ofNat 64 i := rfl
  have hn := not_chg (a := seedA m0) (n := 20) g g.p g.op g.ps hi
  rw [hs _ hn]
  exact h0

end

end NativeRustcArm.WotsLeaf
