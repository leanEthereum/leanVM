module

public import X86.Pilot.NC3Done

/-!
# `product::polynomial`'s pool task (`New_call_3`): the output

The fold's end (385): `out[i] = (bits, sums)` written, then the next item's head (36) or the exit (403) (`nstep`).
-/

namespace X86.Pilot.NC3Out

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3Done

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
theorem shiftCnt {k : Nat} (hk : k < 64) : shiftCount .W64 (BitVec.ofNat 64 k) = k := by
  simp only [shiftCount, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits, shiftMask]
  rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

omit [AllocModel] [XHostV] in
/-- `out[i]`'s address as the binary computes it. -/
theorem slot_val (b : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 b (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 i)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) =
      b + BitVec.ofNat 64 (48 * i) := by
  rw [mulN, addN]
  simp only [BinOp.apply, low_W64, ext_W64, shiftCnt (show 4 < 64 by decide)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_mul_mod, show (i + i * 2) * 2 ^ 4 = 48 * i by omega]

/-- **What every point keeps**, through frame writes missing its constants and writes outside the stack region. -/
theorem fx_keepO {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hF : Fx m st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → (Lo m p ∧ Cs m p) ∨ ¬((T0 m).toNat ≤ p.toNat ∧ p.toNat < (T0 m).toNat + stack + 43864))
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (hrbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hr13 : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (hr14 : st'.data.regs.get64 .r14 = st.data.regs.get64 .r14) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Fx m st' := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  have hc : ∀ o, (o = 88 ∨ (112 ≤ o ∧ o + 8 ≤ 144) ∨ (448 ≤ o ∧ o + 8 ≤ 480)) →
      fw m st'.data.dmem o = fw m st.data.dmem o := fun o ho => by
    refine fw_keep hpre hf (by omega) fun p hp => ?_
    rcases hX p hp with ⟨-, h⟩ | h
    · unfold Cs at h; omega
    · omega
  refine ⟨hrbp.trans hF.rbp, hrbx.trans hF.rbx, hr13.trans hF.r13, hr14.trans hF.r14,
    hF.cf.keep hf (fun p hp i hi h => ?_) hdf hk, (hc 88 (by omega)).trans hF.c88,
    (hc 112 (by omega)).trans hF.c112, (hc 120 (by omega)).trans hF.c120, (hc 128 (by omega)).trans hF.c128,
    (hc 136 (by omega)).trans hF.c136, fun t ht => (hc (448 + 8 * t) (by omega)).trans (hF.c448 t ht)⟩
  have hp8 : p.1 + 8 ≤ 56 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  have ha : (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (SA m).toNat + p.1 + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  rcases hX _ h with ⟨⟨-, h'⟩, -⟩ | h'
  · omega
  · omega

end

end X86.Pilot.NC3Out
