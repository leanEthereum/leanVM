module

public import NativeRustcArm.WotsLeaf.ChainStepBase
public import NativeRustcArm.WotsLeaf.ChainStepExec

/-!
# The hash step's states describe the machine (AArch64)

`matchS`: the step's symbolic state `stS extra` describes a machine state that holds `SG`'s
registers and the registers `extra` gives; `writtenS`: a block's writes in the step's ranges are
among `ChgS`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

variable [Labels]

omit [Labels] in
theorem allOf_append {α : Type} {P : α → Prop} {l l' : List α} (h : AllOf P l) (h' : AllOf P l') :
    AllOf P (l ++ l') := by
  induction l with
  | nil => exact h'
  | cons a l ih => exact ⟨h.1, ih h.2⟩

theorem matchS {m0 mc m : MachineData} {j : Nat} (hpre : WotsLeafPre m0) (hG : SG m0 mc m j)
    {extra : List (XReg × Sym)}
    (hx : AllOf (fun p ↦ (m.regs.getXReg p.1).toBitVec = p.2.eval (Env.ofMachine m (regsStep m0))) extra) :
    Match (Env.ofMachine m (regsStep m0)) (stS extra) m := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  refine match_ofMachine ⟨rfl, fun _ ↦ ?_, rfl, fun h ↦ Bool.noConfusion h, trivial⟩ ?_
    (allOf_append hx ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩) trivial trivial ⟨?_, trivial⟩
  · show (frA m0).toNat % 16 = 0
    have := g.al
    omega
  · show m.regs.SP.toBitVec = (Env.ofMachine m (regsStep m0)).base 0 + BitVec.ofInt 64 0
    rw [baseStep0, hG.sp]; simp
  · show (m.regs.getXReg .X21).toBitVec = BitVec.ofNat 64 136
    exact hG.x21
  · show (m.regs.getXReg .X22).toBitVec = (Env.ofMachine m (regsStep m0)).base 0 + BitVec.ofInt 64 384
    rw [baseStep0, hG.x22]; rfl
  · show (m.regs.getXReg .X26).toBitVec = (Env.ofMachine m (regsStep m0)).base 0 + BitVec.ofInt 64 832
    rw [baseStep0, hG.x26]; rfl
  · show (m.regs.getXReg .X27).toBitVec = (Env.ofMachine m (regsStep m0)).base 0 + BitVec.ofInt 64 184
    rw [baseStep0, hG.x27]; rfl
  · show (m.regs.getXReg .X28).toBitVec = (Env.ofMachine m (regsStep m0)).base 0 + BitVec.ofInt 64 1568
    rw [baseStep0, hG.x28]; rfl
  · show (m.regs.getXReg .X29).toBitVec = (Env.ofMachine m (regsStep m0)).base 0 + BitVec.ofInt 64 1936
    rw [baseStep0, hG.x29]; rfl
  · show (Env.ofMachine m (regsStep m0)).load 0 136 8 =
      (Env.ofMachine m (regsStep m0)).base 1 + BitVec.ofInt 64 0
    rw [load_wordB (baseStep0 m m0) hG.c136, baseStep1]; simp

/-- **A state that keeps `knS`** describes a machine state that holds `SG`'s registers. -/
theorem sg_of_match {m0 mc m m' : MachineData} {j : Nat} {S : SState}
    (hm : Match (Env.ofMachine m (regsStep m0)) S m') (hK : KeepsS S)
    (hx19 : (m'.regs.getXReg .X19).toBitVec = BitVec.ofNat 64 j)
    (hc : BytesAt m'.dmem (frA m0 + BitVec.ofNat 64 136) (wordB (seedA m0)))
    (hs : SameOutside mc.dmem m'.dmem (ChgS m0)) (hk : Kept m0.dmem m'.dmem)
    (hkc : Kept mc.dmem m'.dmem) : SG m0 mc m' j := by
  obtain ⟨k21, k22, k26, k27, k28, k29, ksp⟩ := hK
  have hf : ∀ n : Nat, (Env.ofMachine m (regsStep m0)).base 0 + BitVec.ofInt 64 (n : Int) =
      frA m0 + BitVec.ofNat 64 n := fun n ↦ by rw [baseStep0, BitVec.ofInt_natCast]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hx19, hc, hs, hk, hkc⟩
  · rw [hm.sp, ksp]
    show (Env.ofMachine m (regsStep m0)).base 0 + BitVec.ofInt 64 0 = _
    rw [baseStep0]; simp
  · rw [hm.regs .X21 _ k21]; rfl
  · rw [hm.regs .X22 _ k22]; exact hf 384
  · rw [hm.regs .X26 _ k26]; exact hf 832
  · rw [hm.regs .X27 _ k27]; exact hf 184
  · rw [hm.regs .X28 _ k28]; exact hf 1568
  · rw [hm.regs .X29 _ k29]; exact hf 1936

/-- A block's writes in `F + 184 .. 528` and `F + 1512 .. 1928` are among `ChgS`. -/
theorem writtenS {m0 m : MachineData} (hpre : WotsLeafPre m0) {S : SState}
    (hS : ∀ w ∈ S.mem, w.r = 0 ∧ ((184 ≤ w.off ∧ w.off + w.n ≤ 528) ∨ (1512 ≤ w.off ∧ w.off + w.n ≤ 1928)))
    {a : BitVec 64} (h : Written (Env.ofMachine m (regsStep m0)) S a) : ChgS m0 a := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hr, ho⟩ := hS w hw
  rw [hr] at hb
  have hb' : (regsStep m0)[0]? = some (frA m0, 2032) := rfl
  have := Option.some.inj (hb.symm.trans hb')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
  rcases ho with ho | ho
  · left
    rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
    omega
  · right; left
    rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
    omega

/-- **Zeros written**: every byte of `o .. o + n` in region `0` is a byte of a written `0`. -/
theorem bytesAt_zeros {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {o n : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[0]? = some (b, sz)) (hle : o + n ≤ sz)
    (hz : (List.range n).all (fun i ↦ match findWrite 0 (o + i) S.mem with
      | some (.lit 0, _) => true
      | _ => false) = true) :
    BytesAt m.dmem (b + BitVec.ofNat 64 o) (List.replicate n 0) := by
  intro i hi
  rw [List.length_replicate] at hi
  rw [addr_add, hm.mem 0 b sz hb (o + i) (by omega)]
  have := List.all_eq_true.mp hz i (List.mem_range.mpr hi)
  unfold memByte
  revert this
  cases hf : findWrite 0 (o + i) S.mem with
  | none => simp
  | some vt =>
    obtain ⟨v, t⟩ := vt
    cases v with
    | lit c =>
      cases c with
      | zero => intro _; simp [byteOf, Sym.eval]
      | succ c => intro h; simp at h
    | _ => intro h; simp at h

/-- A block's writes inside bytes `o .. o + n` of the frame stay inside. -/
theorem writtenR {m0 m : MachineData} (hpre : WotsLeafPre m0) {S : SState} {o n : Nat}
    (hon : o + n ≤ 2032) (hS : ∀ w ∈ S.mem, w.r = 0 ∧ o ≤ w.off ∧ w.off + w.n ≤ o + n)
    {a : BitVec 64} (h : Written (Env.ofMachine m (regsStep m0)) S a) :
    InRange (frA m0 + BitVec.ofNat 64 o) n a := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hr, ho1, ho2⟩ := hS w hw
  rw [hr] at hb
  have hb' : (regsStep m0)[0]? = some (frA m0, 2032) := rfl
  have := Option.some.inj (hb.symm.trans hb')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
  rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
  omega

end

end NativeRustcArm.WotsLeaf
