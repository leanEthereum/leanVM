module

public import Bridge.NativeRustcArm.Code.Common.Hash.Names
public import Bridge.NativeRustcArm.Code.Common.KeccakF.Names
public import Bridge.NativeRustcArm.Code.Common.Memcpy.Names
public import Bridge.NativeRustcArm.Code.Common.Memset.Names

public import NativeRustcArm.Hasher.HashInv

/-!
# `keccak256::hash` on AArch64

**`hash_spec`**: rustc's `keccak256::hash`, placed anywhere in the program, meets its contract
(`HashPre`, `HashPost`) given the contracts of `memcpy`, `memset` and `keccak_f`. The prologue
(`b0`) saves the callee-saved registers, zeroes the state's last 64 bytes and calls `memset` on the
block past the input; `b1` copies the input into the block (`memcpy`); `b2a` XORs `PAD_FIRST` after
it; `b2b` XORs `PAD_LAST` into the block's last byte, copies the block into the state's rate (the
zero state XOR the final block, `xorBlock`) and calls `keccak_f`; `b3` copies the digest out
(`Keccak.hashBytes_short`) and restores the callee-saved registers.
-/

namespace NativeRustcArm.Hasher.Hash

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm.Common.Hash NativeRustcArm

public section

theorem addW64 (a b : BitVec 64) : BinOp.apply .add .W64 a b = a + b := by
  simp [BinOp.apply, ext, low, BitVec.take]

theorem subW64 (a b : BitVec 64) : BinOp.apply .sub .W64 a b = a - b := by
  simp [BinOp.apply, ext, low, BitVec.take]

theorem length_input (m0 : MachineData) : (input m0).length = nOf m0 := length_bytesOf ..

variable [Host] {k : Nat}

/-- **`keccak256::hash` meets its contract.** -/
theorem hash_spec (hp : Placed code k)
    (hmemcpy : Spec (Kraken.Labels.label! NativeRustcArm.Common.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmemset : Spec (Kraken.Labels.label! NativeRustcArm.Common.Memset.entryLabel) MemsetPre MemsetPost)
    (hkf : Spec (Kraken.Labels.label! NativeRustcArm.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost) :
    Spec (Kraken.Labels.label! entryLabel) HashPre HashPost := by
  intro m0 hpre
  have g := geo_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hn := g.n
  have hlt := (spAt m0).isLt
  have hnX : nOf m0 = m0.regs.X2.toNat := rfl
  have hFnw : (frAt m0).toNat + 400 ≤ 2 ^ 64 := by rw [hf]; omega
  have hF : ∀ i, i < 400 → (frAt m0 + BitVec.ofNat 64 i).toNat = (frAt m0).toNat + i := fun i hi =>
    toNat_add_ofNat' (by omega)
  have hmapF0 := mapped_frame0 hpre
  rw [lbl_entry hp]
  -- The prologue.
  have hwf0 : (Env.ofMachine m0 [(frAt m0, 400)]).WF :=
    Env.wf_of ⟨⟨hmapF0, hFnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hbF0 := base_frame m0 [] (frAt m0)
  have hm0 : Match (Env.ofMachine m0 [(frAt m0, 400)]) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ => by rw [hf]; have := g.al; omega, trivial⟩
      (by
        simp only [Sym.eval, hbF0]
        show spAt m0 = spAt m0 - 400#64 + 400#64
        exact (BitVec.sub_add_cancel _ _).symm)
      trivial trivial trivial trivial
  refine exec_then (hb0 hp) run_b0 hwf0 hm0 fun st1 hm1 hpc1 => ?_
  have hl0 := b0_mem
  rw [after_eq run_b0] at hl0
  have hsl0 := b0_slots
  rw [after_eq run_b0] at hsl0
  have hz0 := b0_zero
  rw [after_eq run_b0] at hz0
  have hpro : Pro m0 st1.data :=
    ⟨fun p hp => hm1.get?_mem0 hwf0 fun hw => hp ((inRange_iff hFnw).mpr
      (written_hasher (fun w hw => ⟨(hl0 w hw).1, by have := (hl0 w hw).2.2; omega⟩) hw)),
    fun p hpm => hm1.bytesAt_write (r := 0) (o := p.1) (n := 8) (sz := 400) rfl (by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with h | h | h | h | h | h | h <;> rw [h] <;> decide)
      (hsl0 p hpm)⟩
  have hfr1 : Fr m0 st1.data st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, fun _ _ => rfl, hm1.kept hwf0⟩
    · rw [hm1.sp]; simp only [Sym.eval, hbF0]; simp
    · rw [hm1.regs .X29 _ rfl]; simp only [Sym.eval, hbF0]; rfl
    · rw [hm1.regs .X19 _ rfl]; rfl
    · rw [hm1.regs .X20 _ rfl]; rfl
    · rw [hm1.regs .X21 _ rfl]; rfl
    · rw [hm1.regs .X22 _ rfl]; simp only [Sym.eval, hbF0]; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Match.reg_atom hm1 rfl
  -- `memset` past the input.
  have hX0 : st1.data.regs.X0.toBitVec = frAt m0 + BitVec.ofNat 64 (200 + nOf m0) := by
    show (st1.data.regs.getXReg .X0).toBitVec = _
    rw [hm1.regs .X0 _ rfl]
    simp only [Sym.eval, hbF0, addW64, Env.ofMachine_regs]
    rw [← add_ofNat_add, show BitVec.ofInt 64 (200 : Int) = BitVec.ofNat 64 200 from rfl]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (UInt64.toNat_lt _)).symm
  have hX2 : st1.data.regs.X2.toNat = 136 - nOf m0 := by
    show (st1.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [hm1.regs .X2 _ rfl]
    simp only [Sym.eval, subW64, Env.ofMachine_regs]
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    show (2 ^ 64 - m0.regs.X2.toNat + 136 % 2 ^ 64) % 2 ^ 64 = 136 - m0.regs.X2.toNat
    omega
  have hP : (frAt m0 + BitVec.ofNat 64 (200 + nOf m0)).toNat = (frAt m0).toNat + 200 + nOf m0 := by
    rw [hF _ (by omega)]; omega
  refine call_then hpc1 hmemset ⟨fun i hi => ?_, ?_⟩ fun st2 hpc2 hpost2 => ?_
  · rw [hX0, add_ofNat_add]; rw [hX2] at hi
    exact hfr1.kept _ (hmapF0 _ (by omega))
  · show st1.data.regs.X0.toBitVec.toNat + st1.data.regs.X2.toNat ≤ _
    rw [hX0, hX2, hP]; omega
  obtain ⟨-, hbytes2, hsame2, hsaved2⟩ := hpost2
  rw [hX0, hX2] at hbytes2 hsame2
  have hx1 : st1.data.regs.X1.toUInt8 = 0 := by
    have := hm1.regs .X1 _ rfl
    simp only [Sym.eval] at this
    apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8]
    show (st1.data.regs.getXReg .X1).toBitVec.toNat % 256 = 0
    rw [this]; rfl
  rw [hx1] at hbytes2
  have hout2 : ∀ i < 400, ¬(200 + nOf m0 ≤ i ∧ i < 336) → frByte m0 st2.data i = frByte m0 st1.data i := by
    intro i hi hni
    unfold frByte
    rw [hsame2 _ fun hr => hni ((inRange_add_iff (by omega) (by omega) (by omega)).mp hr |>.imp
      (by omega) (by omega))]
  have hfr2 : Fr m0 st1.data st2.data := hfr1.call hsaved2 fun p hp => hsame2 p fun hr => hp (by
    rw [inRange_iff (by rw [hP]; omega), hP] at hr
    rw [chgF_iff g]; omega)
  -- `memcpy` of the input.
  obtain ⟨d2, pc2⟩ := st2
  simp only [Nat.add_assoc, b0_next] at hpc2
  subst hpc2
  have hwf2 := wf_frame hpre hfr2
  have hbF2 := base_frame d2 [] (frAt m0)
  have hm2 : Match (Env.ofMachine d2 [(frAt m0, 400)]) cpyS d2 :=
    match_ofMachine ⟨rfl, fun _ => by rw [hf]; have := g.al; omega, trivial⟩
      (by rw [hfr2.sp]; simp only [Sym.eval, hbF2]; simp)
      ⟨by
        show (d2.regs.getXReg .X29).toBitVec = _
        rw [hfr2.x29]; simp only [Sym.eval, hbF2]; rfl, trivial⟩ trivial trivial trivial
  refine exec_then (hb1 hp) run_b1 hwf2 hm2 fun st3 hm3 hpc3 => ?_
  have hdm3 : st3.data.dmem = d2.dmem := hm3.dmem_eq hwf2 b1_mem
  have hfr3 : Fr m0 st1.data st3.data := hfr2.update
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Match.reg_eq hm2 hm3 rfl rfl)
    (Match.sp_eq hm2 hm3 rfl) (fun p _ => by rw [hdm3]) (fun p hp => by rw [hdm3]; exact hp)
  have hY0 : st3.data.regs.X0.toBitVec = frAt m0 + BitVec.ofNat 64 200 := by
    show (st3.data.regs.getXReg .X0).toBitVec = _
    rw [hm3.regs .X0 _ rfl]; simp only [Sym.eval, hbF2]; rfl
  have hY1 : st3.data.regs.X1.toBitVec = dAt m0 := by
    show (st3.data.regs.getXReg .X1).toBitVec = _
    rw [hm3.regs .X1 _ rfl]; exact hfr2.x21
  have hY2 : st3.data.regs.X2.toNat = nOf m0 := by
    show (st3.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [hm3.regs .X2 _ rfl]
    show (d2.regs.getXReg .X20).toBitVec.toNat = _
    rw [hfr2.x20]; rfl
  have h200 : (frAt m0 + BitVec.ofNat 64 200).toNat = (frAt m0).toNat + 200 := hF _ (by omega)
  refine call_then hpc3 hmemcpy ⟨fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_⟩
    fun st4 hpc4 hpost4 => ?_
  · rw [hY0, add_ofNat_add]; rw [hY2] at hi; exact hfr3.kept _ (hmapF0 _ (by omega))
  · rw [hY1]; rw [hY2] at hi; exact hfr3.kept _ (hpre.2.2.2.1 _ hi)
  · show st3.data.regs.X0.toBitVec.toNat + st3.data.regs.X2.toNat ≤ _
    rw [hY0, hY2, h200]; omega
  · show st3.data.regs.X1.toBitVec.toNat + st3.data.regs.X2.toNat ≤ _
    rw [hY1, hY2]; exact g.d
  · show st3.data.regs.X0.toBitVec.toNat + st3.data.regs.X2.toNat ≤ st3.data.regs.X1.toBitVec.toNat ∨
      st3.data.regs.X1.toBitVec.toNat + st3.data.regs.X2.toNat ≤ st3.data.regs.X0.toBitVec.toNat
    rw [hY0, hY1, hY2, h200, hf]
    have := g.ds
    omega
  obtain ⟨-, hbytes4, hsame4, hsaved4⟩ := hpost4
  rw [hY0, hY1, hY2] at hbytes4
  rw [hY0, hY2] at hsame4
  have hfr4 : Fr m0 st1.data st4.data := hfr3.call hsaved4 fun p hp => hsame4 p fun hr => hp (by
    rcases Nat.eq_zero_or_pos (nOf m0) with h0 | h0
    · rw [h0] at hr; exact absurd hr (Nat.not_lt_zero _)
    rw [inRange_iff (by rw [h200]; omega), h200] at hr
    rw [chgF_iff g]; omega)
  -- The block before the padding.
  have hblk : ∀ j < 136, frByte m0 st4.data (200 + j) = if j < nOf m0 then (input m0).getD j 0 else 0 := by
    intro j hj
    by_cases h : j < nOf m0
    · rw [ite_pos' h]
      unfold frByte
      rw [show frAt m0 + BitVec.ofNat 64 (200 + j) = frAt m0 + BitVec.ofNat 64 200 + BitVec.ofNat 64 j by
        rw [add_ofNat_add], hbytes4 j (by rw [length_bytesOf]; exact h), Option.getD_some,
        getElem_eq_getD, getD_bytesOf _ _ h, input, getD_bytesOf _ _ h, hdm3,
        input_same g hfr2 hpro h]
    · rw [ite_neg' h]
      unfold frByte
      rw [hsame4 _ fun hr => by
        rcases Nat.eq_zero_or_pos (nOf m0) with h0 | h0
        · rw [h0] at hr; exact absurd hr (Nat.not_lt_zero _)
        have := (inRange_add_iff (by omega) (by omega) h0).mp hr
        omega, hdm3]
      have := hbytes2 (j - nOf m0) (by simp; omega)
      rw [add_ofNat_add, show 200 + nOf m0 + (j - nOf m0) = 200 + j by omega] at this
      rw [this]
      simp
  have hzero : ∀ j, 136 ≤ j → j < 200 → frByte m0 st4.data j = 0 := by
    intro j hj1 hj2
    unfold frByte
    rw [hsame4 _ fun hr => by
        rcases Nat.eq_zero_or_pos (nOf m0) with h0 | h0
        · rw [h0] at hr; exact absurd hr (Nat.not_lt_zero _)
        have := (inRange_add_iff (by omega) (by omega) h0).mp hr
        omega, hdm3]
    have := hout2 j (by omega) (by omega)
    unfold frByte at this
    rw [this, hm1.mem 0 _ 400 rfl j (by omega)]
    unfold memByte
    rw [show j = 136 + (j - 136) by omega, hz0 _ (by omega)]
    simp [Sym.eval, byteOf]
  -- `PAD_FIRST`.
  obtain ⟨d4, pc4⟩ := st4
  simp only [Nat.add_assoc, b1_next] at hpc4
  subst hpc4
  have hP' : (frAt m0 + BitVec.ofNat 64 (200 + nOf m0)).toNat = (frAt m0).toNat + 200 + nOf m0 := hP
  have h335 : (frAt m0 + BitVec.ofNat 64 335).toNat = (frAt m0).toNat + 335 := hF _ (by omega)
  have hwfa : (Env.ofMachine d4 [(frAt m0 + BitVec.ofNat 64 (200 + nOf m0), 1),
      (frAt m0 + BitVec.ofNat 64 335, 1)]).WF :=
    Env.wf_of ⟨⟨fun i hi => by rw [add_ofNat_add]; exact hfr4.kept _ (hmapF0 _ (by omega)),
      by show _ + 1 ≤ _; rw [hP']; omega⟩,
      ⟨fun i hi => by rw [add_ofNat_add]; exact hfr4.kept _ (hmapF0 _ (by omega)),
      by show _ + 1 ≤ _; rw [h335]; omega⟩, trivial⟩
      (List.pairwise_pair.mpr (by
        show _ + 1 ≤ (frAt m0 + BitVec.ofNat 64 335).toNat ∨ _
        rw [hP', h335]; omega))
  have hbP : (Env.ofMachine d4 [(frAt m0 + BitVec.ofNat 64 (200 + nOf m0), 1),
      (frAt m0 + BitVec.ofNat 64 335, 1)]).base 0 = frAt m0 + BitVec.ofNat 64 (200 + nOf m0) :=
    Env.base_ofMachine d4 _ _ rfl
  have hbL : (Env.ofMachine d4 [(frAt m0 + BitVec.ofNat 64 (200 + nOf m0), 1),
      (frAt m0 + BitVec.ofNat 64 335, 1)]).base 1 = frAt m0 + BitVec.ofNat 64 335 :=
    Env.base_ofMachine d4 _ _ rfl
  have hma : Match (Env.ofMachine d4 [(frAt m0 + BitVec.ofNat 64 (200 + nOf m0), 1),
      (frAt m0 + BitVec.ofNat 64 335, 1)]) padS d4 :=
    match_ofMachine ⟨rfl, by simp, rfl, by simp, trivial⟩ rfl
      ⟨by
        show (d4.regs.getXReg .X29).toBitVec = _
        rw [hfr4.x29]; simp only [Sym.eval, hbL]
        rw [show BitVec.ofInt 64 (1 : Int) = BitVec.ofNat 64 1 from rfl, add_ofNat_add], trivial⟩ trivial trivial ⟨by
      simp only [padAddr, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, Env.ofMachine_regs,
        hbP, hfr4.x22, hfr4.x20, BitVec.apply_mem_extend, BitVec.unsigned]
      rw [BitVec.ofInt_natCast]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt, MemWidth.bits]
      simp only [Int.zero_emod, Int.toNat_zero]
      rw [show m0.regs.X2.toBitVec.toNat = nOf m0 from rfl]
      omega, trivial⟩
  refine exec_then (hb2a hp) run_b2a hwfa hma fun st5 hm5 hpc5 => ?_
  have hla := b2a_mem
  rw [after_eq run_b2a] at hla
  have hmem5 : ∀ p, ¬p = frAt m0 + BitVec.ofNat 64 (200 + nOf m0) → st5.data.dmem.get? p = d4.dmem.get? p :=
    fun p hp => hm5.get?_mem0 hwfa fun hw => hp (by
      have := written_hasher (fun w hw => by rw [hla] at hw; simp at hw; subst hw; simp) hw
      apply BitVec.eq_of_toNat_eq
      omega)
  have hpad : st5.data.dmem.get? (frAt m0 + BitVec.ofNat 64 (200 + nOf m0)) =
      some ((d4.dmem.get? (frAt m0 + BitVec.ofNat 64 (200 + nOf m0))).getD 0 ^^^ 1) := by
    have := hm5.mem 0 _ 1 rfl 0 (by omega)
    rw [BitVec.add_zero] at this
    rw [this, hla]
    simp only [memByte, findWrite, Nat.le_refl, Nat.zero_add, Nat.zero_lt_one, and_self, ↓reduceIte,
      Nat.sub_zero, Sym.eval]
    rw [Finalize.byteOf_eorW32, byteOf_load (by omega) (by omega), hbP, Env.ofMachine_mem0,
      Nat.add_zero, BitVec.add_zero, Finalize.byteOf_ofNat_lt 1 (by omega)]
    rfl
  have hby5 : ∀ i < 400, frByte m0 st5.data i =
      if i = 200 + nOf m0 then frByte m0 d4 i ^^^ 1 else frByte m0 d4 i := by
    intro i hi
    unfold frByte
    by_cases h : i = 200 + nOf m0
    · subst h; rw [hpad, ite_pos' rfl]; rfl
    · rw [ite_neg' h, hmem5 _ fun he => h (by
        have := congrArg BitVec.toNat he
        rw [hP', hF _ hi] at this
        omega)]
  have hfr5 : Fr m0 st1.data st5.data := hfr4.update
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Match.reg_eq hma hm5 rfl rfl)
    (Match.sp_eq hma hm5 rfl)
    (fun p hp => hmem5 p fun h => hp (by rw [h, chgF_iff g, hP']; omega)) (hm5.kept hwfa)
  -- `PAD_LAST`, the block into the state, `keccak_f`.
  have hwfb := wf_frame hpre hfr5
  have hbF5 := base_frame st5.data [] (frAt m0)
  have hL9 : (Env.ofMachine d4 [(frAt m0 + BitVec.ofNat 64 (200 + nOf m0), 1),
      (frAt m0 + BitVec.ofNat 64 335, 1)]).load 1 0 1 =
      (Env.ofMachine st5.data [(frAt m0, 400)]).load 0 335 1 := by
    unfold Env.load
    rw [hbL, hbF5]
    simp only [List.range_one, List.map_cons, List.map_nil, Env.ofMachine_mem0, Nat.add_zero,
      BitVec.add_zero]
    rw [hmem5 _ fun he => by
      have := congrArg BitVec.toNat he
      rw [hP', h335] at this
      omega]
  have hmb : Match (Env.ofMachine st5.data [(frAt m0, 400)]) xorS st5.data :=
    match_ofMachine ⟨rfl, fun _ => by rw [hf]; have := g.al; omega, trivial⟩
      (by rw [hfr5.sp]; simp only [Sym.eval, hbF5]; simp)
      ⟨by
        show (st5.data.regs.getXReg .X29).toBitVec = _
        rw [hfr5.x29]; simp only [Sym.eval, hbF5]; rfl,
        by
          show (st5.data.regs.getXReg .X0).toBitVec = _
          rw [hm5.regs .X0 _ rfl]
          simp only [Sym.eval, hbF5]
          show d4.regs.SP.toBitVec = _
          rw [hfr4.sp]
          simp,
        by
          show (st5.data.regs.getXReg .X9).toBitVec = _
          rw [hm5.regs .X9 _ rfl]
          simp only [padLast, Sym.eval]
          rw [hL9], trivial⟩
      trivial trivial trivial
  have hpc5' : st5.pc = Host.addrOf (k + (b2Offset + b2a.length)) := by rw [hpc5, Nat.add_assoc]
  refine exec_at (hb2b hp) run_b2b hwfb hpc5' hmb fun st6 hm6 hpc6 => ?_
  have hlb := b2b_mem
  rw [after_eq run_b2b] at hlb
  have hff := findWrite_fin
  rw [after_eq run_b2b] at hff
  have hfr6 : Fr m0 st1.data st6.data := hfr5.update
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Match.reg_eq hmb hm6 rfl rfl)
    (Match.sp_eq hmb hm6 rfl)
    (fun p hp => hm6.get?_mem0 hwfb fun hw => hp (by
      obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hw
      obtain ⟨hr0, hoff⟩ := hlb w hw
      rw [hr0] at hb
      simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [chgF_iff g]
      rcases hoff with hoff | rfl
      · omega
      · simp only [padW] at h1 h2; omega))
    (hm6.kept hwfb)
  have hmb0 : ∀ i < 400, ((Env.ofMachine st5.data [(frAt m0, 400)]).mem0.get?
      (frAt m0 + BitVec.ofNat 64 i)).getD 0 = frByte m0 st5.data i := fun _ _ => rfl
  have hfin6 : ∀ j < 200, frByte m0 st6.data j =
      if j < 136 then (finalBlock (input m0)).getD j 0 else 0 := by
    intro j hj
    rw [frByte_match hm6 (by omega)]
    unfold memByte
    by_cases h1 : j < 136
    · rw [ite_pos' h1, Finalize.getD_finalBlock (by rw [length_input]; omega) h1, length_input]
      have hB : frByte m0 st5.data (200 + j) =
          (if j < nOf m0 then (input m0).getD j 0 else 0) ^^^ (if j = nOf m0 then 1 else 0) := by
        rw [hby5 _ (by omega), hblk j h1]
        by_cases hjn : j = nOf m0
        · rw [ite_pos' (by omega), ite_pos' hjn]
        · rw [ite_neg' (by omega), ite_neg' hjn, UInt8.xor_zero]
      rw [hff j h1]
      by_cases h2 : j < 128
      · rw [ite_pos' h2]
        simp only [Option.getD_some, Sym.eval]
        rw [byteOf_load (by omega) (by omega), hbF5, show 200 + 8 * (j / 8) + j % 8 = 200 + j by omega,
          hmb0 _ (by omega), hB, ite_neg' (show ¬j = 135 by omega), UInt8.xor_zero]
      · rw [ite_neg' h2]
        simp only [Option.getD_some, lane16]
        rw [eval_assemble hbF5, Finalize.byteOf_ofNat_ofBytes _ (by simp)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range
          (show j - 128 < 8 by omega), Option.map_some, Option.getD_some]
        have hmbe := memByte_eq (ws := [padW]) (r := 0) (b := frAt m0) (sz := 400) hwfb rfl
          (j := 328 + (j - 128)) (by omega)
        rw [show 328 + (j - 128) = 200 + j by omega] at hmbe ⊢
        unfold memByte at hmbe
        by_cases h4 : j = 135
        · subst h4
          rw [show findWrite 0 (200 + 135) [padW] = some (padW.v, 0) from rfl, Option.some.injEq] at hmbe
          rw [← hmbe, ite_pos' rfl]
          simp only [padW, padLast, Sym.eval]
          rw [Finalize.byteOf_eorW32, byteOf_load (by omega) (by omega), hbF5,
            Finalize.byteOf_ofNat_lt 128 (by omega), Nat.add_zero, hmb0 _ (by omega), hB]
          rfl
        · rw [show findWrite 0 (200 + j) [padW] = none by
            simp only [findWrite, padW]; rw [ite_neg' (by omega)]] at hmbe
          have hmb' : st5.data.dmem.get? (frAt m0 + BitVec.ofNat 64 (200 + j)) = some _ := hmbe
          rw [ite_neg' h4, UInt8.xor_zero]
          unfold frByte at hB
          rw [hmb', Option.getD_some, List.getD_eq_getElem?_getD] at hB
          exact hB
    · rw [ite_neg' h1]
      have : findWrite 0 j (after b2b xorS).mem = none := by
        rw [after_eq run_b2b]
        cases hfw : findWrite 0 j _ with
        | none => rfl
        | some vt =>
          obtain ⟨w, hw, hwr, hw1, hw2⟩ := mem_of_findWrite hfw
          rcases (hlb w hw).2 with hoff | rfl
          · omega
          · simp only [padW] at hw1 hw2; omega
      rw [after_eq run_b2b] at this
      rw [this]
      show frByte m0 st5.data j = 0
      rw [hby5 _ (by omega), ite_neg' (by omega)]
      exact hzero j (by omega) hj
  have hst6 : stOf m0 st6.data = xorBlock (List.replicate 200 0) (finalBlock (input m0)) := by
    refine ext_getD (by simp only [stOf, length_bytesOf, xorBlock, length_stateBytes]) fun j hj => ?_
    rw [stOf, length_bytesOf] at hj
    have hz : (List.replicate 200 (0 : UInt8)).getD j 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    rw [stOf, getD_bytesOf _ _ hj, getD_xorBlock _ _ hj, hz, UInt8.zero_xor]
    exact hfin6 j hj
  have hX06 : st6.data.regs.X0.toBitVec = frAt m0 := by
    show (st6.data.regs.getXReg .X0).toBitVec = _
    rw [hm6.regs .X0 _ rfl]
    simp only [Sym.eval, hbF5]
    simp
  refine call_then hpc6 hkf (kf_pre hpre hpro hfr6 hX06) fun st7 hpc7 hpost7 => ?_
  obtain ⟨hfr7, hst7⟩ := kf_post hpre hfr6 hX06 hpost7
  rw [hst6] at hst7
  obtain ⟨d, pc⟩ := st7
  have hpc7' : pc = Host.addrOf (k + b3Offset) := by
    rw [show pc = _ from hpc7, Nat.add_assoc, Nat.add_assoc, show b2a.length + b2b.length = b2.length by
      rw [b2a, b2b, ← List.length_append, List.take_append_drop], b2_next]
  subst hpc7'
  -- The epilogue.
  have hmapO : Mapped d.dmem (oAt m0) 32 := fun i hi => hfr7.kept _ (hpre.2.2.2.2.2.1 i hi)
  have hwf : (Env.ofMachine d [(frAt m0, 400), (oAt m0, 32)]).WF :=
    Env.wf_of ⟨⟨fun i hi => hfr7.kept _ (hmapF0 i hi), hFnw⟩, ⟨hmapO, g.o⟩, trivial⟩
      (List.pairwise_pair.mpr (by
        show (frAt m0).toNat + 400 ≤ (oAt m0).toNat ∨ (oAt m0).toNat + 32 ≤ (frAt m0).toNat
        rw [hf]; have := g.os; omega))
  have hbF := base_frame d [(oAt m0, 32)] (frAt m0)
  have hbO : (Env.ofMachine d [(frAt m0, 400), (oAt m0, 32)]).base 1 = oAt m0 :=
    Env.base_ofMachine d _ _ rfl
  have hslot : ∀ p ∈ slots, (Env.ofMachine d [(frAt m0, 400), (oAt m0, 32)]).load 0 p.1 8 =
      (m0.regs.getXReg p.2).toBitVec := by
    intro p hpm
    have hle : 336 ≤ p.1 ∧ p.1 + 8 ≤ 400 := by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with h | h | h | h | h | h | h <;> rw [h] <;> decide
    rw [Env.load_of_bytesAt (bs := (List.range 8).map (byteOf (m0.regs.getXReg p.2).toBitVec))
      (by simp) ?_, ofInt_ofBytes_byteOf]
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [hbF, add_ofNat_add, Env.ofMachine_mem0, hfr7.same _ (by
      rw [chgF_iff g, hF _ (by omega), hf]
      omega), ← add_ofNat_add, hpro.slots p hpm i (by simp [hi])]
  have hm : Match (Env.ofMachine d [(frAt m0, 400), (oAt m0, 32)]) outS d :=
    match_ofMachine ⟨rfl, fun _ => by rw [hf]; have := g.al; omega, rfl, by simp, trivial⟩
      (by rw [hfr7.sp]; simp only [Sym.eval, hbF]; simp)
      ⟨by
        show (d.regs.getXReg .X19).toBitVec = _
        rw [hfr7.x19]; simp only [Sym.eval, hbO]; simp, trivial⟩ trivial trivial trivial
  refine exec_then (hb3 hp) run_b3 hwf hm fun st hm' hpc' => ?_
  have hl := b3_mem
  rw [after_eq run_b3] at hl
  have hlo := b3_out
  rw [after_eq run_b3] at hlo
  have hsl3 := b3_slots
  rw [after_eq run_b3] at hsl3
  have hreg : ∀ p ∈ slots, st.data.regs.getXReg p.2 = m0.regs.getXReg p.2 := by
    intro p hpm
    apply UInt64.toBitVec_inj.mp
    rw [hm'.regs p.2 _ (hsl3 p hpm), Sym.eval, hslot p hpm]
  have hmem' : ∀ p, ¬((oAt m0).toNat ≤ p.toNat ∧ p.toNat < (oAt m0).toNat + 32) →
      st.data.dmem.get? p = d.dmem.get? p := fun p hp =>
    hm'.get?_mem0 hwf fun hw => hp (written_in (r := 1) rfl hl hw)
  have hX30 : retOf st.data = retOf m0 := by
    unfold retOf
    rw [show st.data.regs.X30 = m0.regs.X30 from hreg (344, .X30) (by simp [slots])]
  have hs592 : (stackBelow m0 hashStack).toNat = (spAt m0).toNat - 592 :=
    Finalize.toNat_sub_ofNat' (by show 592 ≤ (spAt m0).toNat; omega)
  refine Eventually.done _ ⟨by simpa [PcOk, hX30] using hpc', ?_, ?_, ?_⟩
  · -- The digest.
    have hshort := hashBytes_short (d := input m0) (by rw [length_input]; omega)
    have hlen : (hashBytes (input m0)).length = 32 := by
      rw [hshort, List.length_take, keccakF, length_stateBytes]
      rfl
    intro j hj
    change j < (hashBytes (input m0)).length at hj
    rw [hlen] at hj
    show st.data.dmem.get? (oAt m0 + BitVec.ofNat 64 j) = _
    rw [hm'.mem 1 (oAt m0) 32 rfl j hj]
    unfold memByte
    rw [hlo j hj]
    simp only [Sym.eval]
    rw [byteOf_load (by omega) (by omega), hbF, Env.ofMachine_mem0,
      show 8 * (j / 8) + j % 8 = j by omega]
    have hget := congrArg (·.getD j 0) hst7
    simp only at hget
    rw [stOf, getD_bytesOf _ _ (by omega)] at hget
    rw [hget]
    refine congrArg some ?_
    change _ = (hashBytes (input m0))[j]'(by rw [hlen]; exact hj)
    rw [getElem_eq_getD, hshort, Native.Keccak.Proof.getD_take, ite_pos' hj]
  · -- Memory outside the output and the stack.
    intro p hp
    change ¬(InRange (oAt m0) 32 p ∨ InRange (stackBelow m0 hashStack) 592 p) at hp
    rw [inRange_iff g.o, inRange_iff (by rw [hs592]; omega), hs592] at hp
    rw [hmem' p (by omega), hfr7.same p (by rw [chgF_iff g]; omega),
      hpro.same p (by rw [frame_iff g]; omega)]
  · -- The registers kept.
    refine ⟨fun r hr => ?_, ?_, fun p hp => ?_⟩
    · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
      · exact hreg (392, .X19) (by simp [slots])
      · exact hreg (384, .X20) (by simp [slots])
      · exact hreg (376, .X21) (by simp [slots])
      · exact hreg (368, .X22) (by simp [slots])
      · exact (Match.reg_atom hm' rfl).trans (hfr7.saved .X23 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr7.saved .X24 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr7.saved .X25 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr7.saved .X26 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr7.saved .X27 (by simp))
      · exact hreg (352, .X28) (by simp [slots])
      · exact hreg (336, .X29) (by simp [slots])
    · apply UInt64.toBitVec_inj.mp
      rw [hm'.sp]
      simp only [Sym.eval, hbF]
      exact BitVec.sub_add_cancel _ _
    · by_cases hpo : (oAt m0).toNat ≤ p.toNat ∧ p.toNat < (oAt m0).toNat + 32
      · exact hm'.kept hwf p (hfr7.kept p hp)
      · rw [hmem' p hpo]
        exact hfr7.kept p hp

end

end NativeRustcArm.Hasher.Hash
