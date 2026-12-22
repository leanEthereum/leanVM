module

public import NativeRustcArm.WotsLeaf.LeafSpec
public import NativeRustcArm.WotsLeaf.LeafExec

/-!
# What the leaf's calls and blocks keep

`LF m0 m`: the frame's cells below `F + 184` and above `F + 2240`, the registers SP, X20 and X26,
the round constants, and the bounds of the changed bytes, as the leaf's stages need them. `LF.of_call`:
a callee changing only bytes of the frame from `F + 184` to `F + 2240` and the stack below keeps it.
The lemmas give the preconditions of `memcpy`, `memset`, `update` and `finalize` in such a state.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

section
variable [Kraken.Labels]

/-- What every stage of the leaf keeps. -/
structure LF (m0 m : MachineData) : Prop where
  sp : m.regs.SP.toBitVec = frA m0
  x20 : (m.regs.getXReg .X20).toBitVec = seedA m0
  x26 : (m.regs.getXReg .X26).toBitVec = frA m0 + BitVec.ofNat 64 1872
  c96 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 96) (wordB (outA m0))
  slots : ∀ p ∈ slotList, BytesAt m.dmem (frA m0 + BitVec.ofNat 64 p.1)
    (wordB (m0.regs.getXReg p.2).toBitVec)
  c12 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 12) (layerW (keyOfMem m0.dmem (keyA m0)).layer)
  c0 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 0) (Sphincs.be64 (keyOfMem m0.dmem (keyA m0)).tree)
  c8 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 8) (Sphincs.be32 (keyOfMem m0.dmem (keyA m0)).leaf)
  digits : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 144) (digOf m0)
  rc : BytesAt m.dmem rcAddr rcBytes
  same : SameOutside m0.dmem m.dmem (ChgW m0)
  kept : Kept m0.dmem m.dmem

theorem LeafIn.lf {m0 m : MachineData} {E : List UInt8} (h : LeafIn m0 m E) : LF m0 m :=
  ⟨h.sp, h.x20, h.x26, h.c96, h.slots, h.c12, h.c0, h.c8, h.digits, h.rc, h.same, h.kept⟩

omit [Kraken.Labels] in
theorem rcBytes_length : rcBytes.length = 192 := by
  rw [rcBytes, List.length_flatMap]
  simp only [NativeRustc.length_wordBytes]
  rfl

theorem rc_apart {m0 : MachineData} (hpre : WotsLeafPre m0) :
    rcAddr.toNat + 192 ≤ m0.regs.SP.toNat - 2928 ∨ m0.regs.SP.toNat ≤ rcAddr.toNat := by
  have g := geo_of hpre
  have hrca := hpre.2.1.2.2
  unfold Apart at hrca
  rw [stk_toNat g] at hrca
  have : wotsLeafStack = 2928 := rfl
  rw [this] at hrca
  omega

theorem rc_nw {m0 : MachineData} (hpre : WotsLeafPre m0) : rcAddr.toNat + 192 ≤ 2 ^ 64 :=
  hpre.2.1.2.1

omit [Kraken.Labels] in
theorem sbN {m0 m : MachineData} (g : Geo m0) (hsp : m.regs.SP.toBitVec = frA m0) {N : Nat}
    (hN : N ≤ 592) : (stackBelow m N).toNat = m0.regs.SP.toNat - 2336 - N := by
  have hf := frA_toNat g
  have := g.s
  rw [stackBelow, hsp, toNat_sub_ofNat'' (by omega), hf]

omit [Kraken.Labels] in
theorem fr_toNat {m0 : MachineData} (g : Geo m0) {c : Nat} (hc : c ≤ 2336) :
    (frA m0 + BitVec.ofNat 64 c).toNat = m0.regs.SP.toNat - 2336 + c := by
  have hf := frA_toNat g
  have := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  rw [toNat_add_ofNat' (by omega), hf]

/-- A callee changing only the frame from `F + 184` to `F + 2240` and the stack below keeps the
round constants. -/
theorem rc_keep {m0 : MachineData} (hpre : WotsLeafPre m0) {d d' : DataMem}
    (hrc : BytesAt d rcAddr rcBytes) {o n k : Nat} (hon : o + n ≤ 2336) (hk : k ≤ 592)
    (hs : SameOutside d d' (fun p ↦ InRange (frA m0 + BitVec.ofNat 64 o) n p ∨
      InRange (frA m0 - BitVec.ofNat 64 k) k p)) : BytesAt d' rcAddr rcBytes := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs0 := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hra := rc_apart hpre
  have hrn := rc_nw hpre
  intro i hi
  have hi' : i < 192 := by rw [← rcBytes_length]; exact hi
  have hai := toNat_add_ofNat' (a := rcAddr) (i := i) (by omega)
  rw [hs, hrc i hi]
  rintro (h | h)
  · rw [inRange_iff (by rw [fr_toNat g (by omega)]; omega), hai, fr_toNat g (by omega)] at h
    omega
  · have h1 : (frA m0 - BitVec.ofNat 64 k).toNat = m0.regs.SP.toNat - 2336 - k := by
      rw [toNat_sub_ofNat'' (by omega), hf]
    rw [inRange_iff (by omega), hai, h1] at h
    omega

/-- **A step keeps** what the leaf's stages need: it changes only the frame from `F + 184` to
`F + 2240` and the stack below, and keeps SP, X20 and X26. -/
theorem LF.step {m0 m m' : MachineData} (hpre : WotsLeafPre m0) (hL : LF m0 m)
    (hsp : m'.regs.SP.toBitVec = frA m0) (hx20 : (m'.regs.getXReg .X20).toBitVec = seedA m0)
    (hx26 : (m'.regs.getXReg .X26).toBitVec = frA m0 + BitVec.ofNat 64 1872)
    (hk' : Kept m.dmem m'.dmem) {o n k : Nat} (ho : 184 ≤ o) (hon : o + n ≤ 2240) (hk : k ≤ 592)
    (hs : SameOutside m.dmem m'.dmem (fun p ↦ InRange (frA m0 + BitVec.ofNat 64 o) n p ∨
      InRange (frA m0 - BitVec.ofNat 64 k) k p)) : LF m0 m' := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs0 := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hFn : (frA m0).toNat + 2336 ≤ 2 ^ 64 := by omega
  have kf : ∀ c (bs : List UInt8), BytesAt m.dmem (frA m0 + BitVec.ofNat 64 c) bs →
      c + bs.length ≤ 2336 → (c + bs.length ≤ o ∨ o + n ≤ c) →
      BytesAt m'.dmem (frA m0 + BitVec.ofNat 64 c) bs := fun c bs h h1 h2 ↦
    keep_frame hFn (k := k) (o := o) (n := n) (by omega) (by omega) h1 h2 hs h
  refine ⟨hsp, hx20, hx26, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact kf _ _ hL.c96 (by simp [wordB]) (by simp [wordB]; omega)
  · intro q hq
    have h1 : 2240 ≤ q.1 ∧ q.1 + 8 ≤ 2336 := by
      simp only [slotList, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact kf _ _ (hL.slots q hq) (by simp [wordB]; omega) (by simp [wordB]; omega)
  · exact kf _ _ hL.c12 (by simp [layerW]) (by simp [layerW]; omega)
  · exact kf _ _ hL.c0 (by simp [Sphincs.be64]) (by simp [Sphincs.be64]; omega)
  · exact kf _ _ hL.c8 (by simp [Sphincs.be32]) (by simp [Sphincs.be32]; omega)
  · have hD : (digOf m0).length = 40 := by simp [digOf, Sphincs.digits]
    exact kf _ _ hL.digits (by omega) (by omega)
  · exact rc_keep hpre hL.rc (by omega) hk hs
  · exact same_chg hL.same hs (fun p hp ↦ hp.elim (fun h ↦ chg_sub g (by omega) h)
      (fun h ↦ chg_below g hk h))
  · exact fun q hq ↦ hk' q (hL.kept q hq)

/-- **A callee keeps** what the leaf's stages need. -/
theorem LF.of_call {m0 m m' : MachineData} (hpre : WotsLeafPre m0) (hL : LF m0 m) (hS : Saved m m')
    {o n k : Nat} (ho : 184 ≤ o) (hon : o + n ≤ 2240) (hk : k ≤ 592)
    (hs : SameOutside m.dmem m'.dmem (fun p ↦ InRange (frA m0 + BitVec.ofNat 64 o) n p ∨
      InRange (frA m0 - BitVec.ofNat 64 k) k p)) : LF m0 m' :=
  LF.step hpre hL (by rw [← hL.sp]; exact congrArg UInt64.toBitVec hS.2.1)
    (by rw [hS.1 .X20 rfl]; exact hL.x20) (by rw [hS.1 .X26 rfl]; exact hL.x26) hS.2.2 ho hon hk hs

/-- The frame's bytes are mapped. -/
theorem fr_mapped {m0 m : MachineData} (hpre : WotsLeafPre m0) (hk : Kept m0.dmem m.dmem) {c n : Nat}
    (h : c + n ≤ 2336) : Mapped m.dmem (frA m0 + BitVec.ofNat 64 c) n := fun i hi ↦ by
  rw [addr_add_add]
  exact hk _ (mapped_frame0 hpre (c + i) (by omega))

theorem fr_nw {m0 : MachineData} (hpre : WotsLeafPre m0) {c n : Nat} (h : c + n ≤ 2336) :
    NoWrap (frA m0 + BitVec.ofNat 64 c) n := by
  have g := geo_of hpre
  have := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  unfold NoWrap
  rw [fr_toNat g (by omega)]
  omega

/-- The frame's bytes are apart from the stack below it. -/
theorem fr_below {m0 m : MachineData} (hpre : WotsLeafPre m0) (hsp : m.regs.SP.toBitVec = frA m0)
    {c n N : Nat} (h : c + n ≤ 2336) (hN : N ≤ 592) :
    Apart (frA m0 + BitVec.ofNat 64 c) n (stackBelow m N) N := by
  have g := geo_of hpre
  unfold Apart
  rw [fr_toNat g (by omega), sbN g hsp hN]
  have := g.s
  omega

/-- The frame's bytes are apart from the round constants. -/
theorem fr_rc {m0 : MachineData} (hpre : WotsLeafPre m0) {c n : Nat} (h : c + n ≤ 2336) :
    Apart (frA m0 + BitVec.ofNat 64 c) n rcAddr 192 := by
  have g := geo_of hpre
  have hra := rc_apart hpre
  unfold Apart
  rw [fr_toNat g (by omega)]
  have := g.s
  omega

theorem stackOk_lf {m0 m : MachineData} (hpre : WotsLeafPre m0) (hL : LF m0 m) {N : Nat}
    (hN : N ≤ 592) : StackOk m N := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs0 := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hsp : m.regs.SP.toNat = m0.regs.SP.toNat - 2336 := by
    have := congrArg BitVec.toNat hL.sp
    rw [hf] at this
    exact this
  have hmst : Mapped m0.dmem (stackBelow m0 wotsLeafStack) 2928 := hpre.1.2.2
  refine ⟨?_, ?_, fun i hi ↦ ?_⟩
  · have := g.al
    omega
  · omega
  · rw [hL.sp]
    have e2 : frA m0 - BitVec.ofNat 64 N + BitVec.ofNat 64 i =
        stackBelow m0 wotsLeafStack + BitVec.ofNat 64 (592 - N + i) := by
      apply BitVec.eq_of_toNat_eq
      have h1 := stk_toNat g
      have h2 : (frA m0 - BitVec.ofNat 64 N).toNat = m0.regs.SP.toNat - 2336 - N := by
        rw [toNat_sub_ofNat'' (by omega), hf]
      rw [toNat_add_ofNat' (by omega), toNat_add_ofNat' (by omega), h1, h2]
      omega
    rw [e2]
    exact hL.kept _ (hmst _ (by show 592 - N + i < 2928; omega))

theorem rcAt_lf {m0 m : MachineData} (hpre : WotsLeafPre m0) (hL : LF m0 m) {N : Nat}
    (hN : N ≤ 592) : RcAt m N := by
  have g := geo_of hpre
  have hra := rc_apart hpre
  refine ⟨hL.rc, rc_nw hpre, ?_⟩
  unfold Apart
  rw [sbN g hL.sp hN]
  have := g.s
  omega

end

end

end NativeRustcArm.WotsLeaf
