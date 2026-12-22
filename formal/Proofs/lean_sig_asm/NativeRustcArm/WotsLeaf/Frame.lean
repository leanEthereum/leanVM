module

public import NativeRustcArm.WotsLeaf.Enc1
public import NativeRustcArm.Callees

/-!
# Frame facts shared by the stages

`encOf`, `digOf`: the encoding and its digits; `not_chg`: a region apart from the output and the
stack is not changed; `keyOfMem_congr`; `load_wordB`: a load of a stored word; `Ep`: what the
epilogue needs.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The encoding's digest. -/
def encOf (m0 : MachineData) : List UInt8 :=
  Sphincs.encoding (bytesOf m0.dmem (seedA m0) 20) (keyOfMem m0.dmem (keyA m0))
    (bytesOf m0.dmem (msgA m0) 20) (UInt32.ofNat m0.regs.X4.toNat)

/-- The 40 digits. -/
def digOf (m0 : MachineData) : List UInt8 := Sphincs.digits (encOf m0)

/-- The environment's regions of the blocks that work in the frame alone. -/
def regsF (m0 : MachineData) : List (BitVec 64 × Nat) := [(frA m0, 2336)]

end

public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem baseF (m m0 : MachineData) : (Env.ofMachine m (regsF m0)).base 0 = frA m0 :=
  Env.base_ofMachine m _ _ rfl

theorem wfF {m0 m : MachineData} (hpre : WotsLeafPre m0) (hk : Kept m0.dmem m.dmem) :
    (Env.ofMachine m (regsF m0)).WF := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  refine Env.wf_of ⟨⟨fun i hi ↦ hk _ (mapped_frame0 hpre i hi), ?_⟩, trivial⟩
    (List.pairwise_singleton _ _)
  show (frA m0).toNat + 2336 ≤ 2 ^ 64
  omega

omit [Kraken.Labels] in
theorem inRange_sub {F : BitVec 64} {o o' n n' : Nat} {a : BitVec 64} (hF : F.toNat + 2336 ≤ 2 ^ 64)
    (hon : o + n ≤ 2336) (h : o ≤ o' ∧ o' + n' ≤ o + n)
    (hr : InRange (F + BitVec.ofNat 64 o') n' a) : InRange (F + BitVec.ofNat 64 o) n a := by
  rcases Nat.eq_zero_or_pos n' with hn | hn
  · subst hn
    exact absurd hr (by simp [InRange])
  rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)] at hr
  rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
  omega

/-- A block's writes inside bytes `o .. o + n` of the frame stay inside. -/
theorem writtenF {m0 m : MachineData} (hpre : WotsLeafPre m0) {S : SState} {o n : Nat}
    (hon : o + n ≤ 2336) (hS : ∀ w ∈ S.mem, w.r = 0 ∧ o ≤ w.off ∧ w.off + w.n ≤ o + n)
    {a : BitVec 64} (h : Written (Env.ofMachine m (regsF m0)) S a) :
    InRange (frA m0 + BitVec.ofNat 64 o) n a := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hr, ho1, ho2⟩ := hS w hw
  rw [hr] at hb
  have hb' : (regsF m0)[0]? = some (frA m0, 2336) := rfl
  have := Option.some.inj (hb.symm.trans hb')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
  rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
  omega

end

public section

theorem not_chg {m0 : MachineData} {a : BitVec 64} {n : Nat} (g : Geo m0)
    (ha : a.toNat + n ≤ 2 ^ 64) (hout : m0.regs.X0.toBitVec.toNat + 61 ≤ a.toNat ∨ a.toNat + n ≤ m0.regs.X0.toBitVec.toNat)
    (hstk : a.toNat + n ≤ m0.regs.SP.toNat - 2928 ∨ m0.regs.SP.toNat ≤ a.toNat) {i : Nat} (hi : i < n) :
    ¬ChgW m0 (a + BitVec.ofNat 64 i) := by
  have hs := g.s
  have hai := toNat_add_ofNat' (a := a) (i := i) (by omega)
  have hl := m0.regs.SP.toBitVec.isLt
  rintro (h | h)
  · have := g.o
    have h' : InRange m0.regs.X0.toBitVec 61 (a + BitVec.ofNat 64 i) := h
    rw [inRange_iff this, hai] at h'
    omega
  · rw [inRange_stack g, hai] at h
    omega

variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- A word's value: the little-endian number of its bytes. -/
theorem toNat_eq_leNat (y : BitVec 64) : y.toNat = leNat ((List.range 8).map (byteOf y)) := by
  have hb := Sym.ofBytes_byteOf y 0 8
  simp only [Nat.zero_add] at hb
  rw [Sym.ofBytes_natCast] at hb
  have h := Int.ofNat.inj hb
  rw [← natOfBytes_eq_leNat, h]
  have := y.isLt
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  omega

/-- **A load of a stored word** is the word. -/
theorem load_wordB {m0 m : MachineData} {regions : List (BitVec 64 × Nat)} {o : Nat}
    {x : BitVec 64} (hb : (Env.ofMachine m regions).base 0 = frA m0)
    (h : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 o) (wordB x)) :
    (Env.ofMachine m regions).load 0 o 8 = x := by
  rw [env_load_eq, hb]
  have hl : (wordB x).length = 8 := by simp [wordB]
  have := bytesOf_of_bytesAt h
  rw [hl] at this
  show BitVec.ofNat 64 (leNat (bytesOf m.dmem (frA m0 + BitVec.ofNat 64 o) 8)) = x
  rw [this, wordB, ← toNat_eq_leNat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

omit [Kraken.Labels] in
theorem keyOfMem_congr {d d' : DataMem} {p : BitVec 64}
    (h : ∀ i < 24, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    keyOfMem d' p = keyOfMem d p := by
  unfold keyOfMem
  have h1 : bytesOf d' p 1 = bytesOf d p 1 := bytesOf_congr fun i hi ↦ h i (by omega)
  have h2 : bytesOf d' (p + 8) 8 = bytesOf d (p + 8) 8 := bytesOf_congr fun i hi ↦ by
    have := h (8 + i) (by omega)
    rwa [← addr_add_add] at this
  have h3 : bytesOf d' (p + 16) 4 = bytesOf d (p + 16) 4 := bytesOf_congr fun i hi ↦ by
    have := h (16 + i) (by omega)
    rwa [← addr_add_add] at this
  rw [h1, h2, h3]

omit [Kraken.Labels] in
theorem same_chg {m0 m m' : MachineData} (h1 : SameOutside m0.dmem m.dmem (ChgW m0)) {R : BitVec 64 → Prop}
    (h2 : SameOutside m.dmem m'.dmem R) (hR : ∀ p, R p → ChgW m0 p) :
    SameOutside m0.dmem m'.dmem (ChgW m0) := fun p hp ↦ by
  rw [h2 p fun h ↦ hp (hR p h), h1 p hp]

omit [Kraken.Labels] in
/-- **Bytes kept** outside two ranges of the frame. -/
theorem keep_two {d d' : DataMem} {F : BitVec 64} {o1 n1 o2 n2 c : Nat} {bs : List UInt8}
    (hF : F.toNat + 2336 ≤ 2 ^ 64) (hon1 : o1 + n1 ≤ 2336) (hon2 : o2 + n2 ≤ 2336)
    (hcl : c + bs.length ≤ 2336) (hd1 : c + bs.length ≤ o1 ∨ o1 + n1 ≤ c)
    (hd2 : c + bs.length ≤ o2 ∨ o2 + n2 ≤ c)
    (hs : SameOutside d d' (fun p ↦ InRange (F + BitVec.ofNat 64 o1) n1 p ∨
      InRange (F + BitVec.ofNat 64 o2) n2 p))
    (h : BytesAt d (F + BitVec.ofNat 64 c) bs) : BytesAt d' (F + BitVec.ofNat 64 c) bs := by
  intro i hi
  have hi' : c + i < 2336 := by omega
  have e : F + BitVec.ofNat 64 c + BitVec.ofNat 64 i = F + BitVec.ofNat 64 (c + i) :=
    addr_add_add _ _ _
  rw [e, hs]
  · rw [← e]; exact h i hi
  · rintro (hr | hr)
    · rcases Nat.eq_zero_or_pos n1 with hn | hn
      · subst hn; exact absurd hr (by simp [InRange])
      · rw [inRange_add_iff (by omega) (by omega) hn] at hr
        omega
    · rcases Nat.eq_zero_or_pos n2 with hn | hn
      · subst hn; exact absurd hr (by simp [InRange])
      · rw [inRange_add_iff (by omega) (by omega) hn] at hr
        omega

/-- What the epilogue needs: SP, the output's pointer and the saved registers in the frame. -/
structure Ep (m0 m : MachineData) : Prop where
  sp : m.regs.SP.toBitVec = frA m0
  c96 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 96) (wordB (outA m0))
  slots : ∀ p ∈ slotList, BytesAt m.dmem (frA m0 + BitVec.ofNat 64 p.1)
    (wordB (m0.regs.getXReg p.2).toBitVec)
  same : SameOutside m0.dmem m.dmem (ChgW m0)
  kept : Kept m0.dmem m.dmem

end

end NativeRustcArm.WotsLeaf
