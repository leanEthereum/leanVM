module

public import NativeRustcArm.Code.Common.Memcpy.Names
public import NativeRustcArm.Code.Common.Memset.Names

public import NativeRustcArm.Hasher.HashInv

/-!
# `keccak256::hash`: the input copied into the block

From the entry, the prologue (`b0`) saves the callee-saved registers at the frame's bytes 336 to
399 (`Pro`), zeroes the state's last 64 bytes (the frame's bytes 136 to 199) and zeroes the block
past the input (`memset`); `b1` copies the input to the block's start (`memcpy`): `StageA`,
`stageA_spec`.
-/

namespace NativeRustcArm.Hasher.Hash

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm.Common.Hash NativeRustcArm

@[expose] public section

/-- After `memcpy`: the state's last 64 bytes zero, the block the input then zeros. -/
structure StageA (m0 m1 m : MachineData) : Prop where
  fr : Fr m0 m1 m
  bytes : ∀ i, 136 ≤ i → i < 336 → frByte m0 m i =
    if i < 200 then 0 else if i < 200 + nOf m0 then (dataOf m0).getD (i - 200) 0 else 0

end

public section

/-- The frame's byte `i`, as a number. -/
theorem frAddr_toNat {m0 : MachineData} (g : Geo m0) {i : Nat} (hi : i ≤ 400) :
    (frAt m0 + BitVec.ofNat 64 i).toNat = (frAt m0).toNat + i :=
  toNat_add_ofNat' (by rw [frAt_toNat g]; have := (spAt m0).isLt; have := g.s; omega)

/-- The frame's bytes from `o` on, `t` of them, as offsets from the frame. -/
theorem frame_inRange_iff {m0 : MachineData} (g : Geo m0) {o t : Nat} (hot : o + t ≤ 400)
    (p : BitVec 64) :
    InRange (frAt m0 + BitVec.ofNat 64 o) t p ↔
      (frAt m0).toNat + o ≤ p.toNat ∧ p.toNat < (frAt m0).toNat + o + t := by
  have hnw := frAt_noWrap g
  rw [inRange_iff (by rw [frAddr_toNat g (by omega)]; omega), frAddr_toNat g (by omega)]

/-- A range in the frame's first 336 bytes is in `ChgF`. -/
theorem chgF_of_frame {m0 : MachineData} (g : Geo m0) {o t : Nat} (hot : o + t ≤ 336)
    {p : BitVec 64} (h : InRange (frAt m0 + BitVec.ofNat 64 o) t p) : ChgF m0 p := by
  rw [frame_inRange_iff g (by omega)] at h
  rw [chgF_iff g]
  have := frAt_toNat g
  have := g.s
  omega

variable [Host] {k : Nat}

/-- **The prologue and the copies into the block.** -/
theorem stageA_spec (hp : Placed code k)
    (hmemset : Spec (Labels.label NativeRustcArm.Common.Memset.entryLabel) MemsetPre MemsetPost)
    (hmemcpy : Spec (Labels.label NativeRustcArm.Common.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {m0 : MachineData} (hpre : HashPre m0) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + b2Offset) ∧ ∃ m1, Pro m0 m1 ∧ StageA m0 m1 st.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have g := geo_of hpre
  have hs := g.s
  have hn := g.n
  have hf := frAt_toNat g
  have hFnw := frAt_noWrap g
  have hmapF := mapped_frame hpre
  have hmapD : Mapped m0.dmem (dAt m0) (nOf m0) := hpre.2.2.2.1
  -- The prologue.
  have hwf0 : (Env.ofMachine m0 [(frAt m0, 400)]).WF :=
    Env.wf_of ⟨⟨hmapF, hFnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hbF0 : (Env.ofMachine m0 [(frAt m0, 400)]).base 0 = frAt m0 := Env.base_ofMachine m0 _ _ rfl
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
  have h01 : SameOutside m0.dmem st1.data.dmem (InRange (frAt m0) 400) := fun p hp =>
    hm1.get?_mem0 hwf0 fun hw => hp ((inRange_iff hFnw).mpr
      (written_hasher (fun w hw => ⟨(hl0 w hw).1, (hl0 w hw).2.2⟩) hw))
  have hpro : Pro m0 st1.data := ⟨h01, fun p hpm => hm1.bytesAt_write (r := 0) (o := p.1) (n := 8)
    (sz := 400) rfl (by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with h | h | h | h | h | h | h <;> rw [h] <;> decide) (hsl0 p hpm)⟩
  have hk1 := hm1.kept hwf0
  have hz1 : ∀ i, 136 ≤ i → i < 200 → frByte m0 st1.data i = 0 := fun i h1 h2 => by
    unfold frByte
    rw [hm1.mem 0 (frAt m0) 400 rfl i (by omega)]
    unfold memByte
    rw [show i = 136 + (i - 136) by omega, hz0 (i - 136) (by omega)]
    simp [Sym.eval, byteOf]
  have hX0 : st1.data.regs.X0.toBitVec = frAt m0 + BitVec.ofNat 64 (200 + nOf m0) := by
    show (st1.data.regs.getXReg .X0).toBitVec = _
    rw [hm1.regs .X0 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hbF0]
    show frAt m0 + BitVec.ofInt 64 200 + m0.regs.X2.toBitVec = _
    rw [← add_ofNat_add]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [nOf]
  have hX1 : st1.data.regs.X1.toBitVec = 0#64 := by
    show (st1.data.regs.getXReg .X1).toBitVec = _
    rw [hm1.regs .X1 _ rfl]
    rfl
  have hX2 : st1.data.regs.X2.toNat = 136 - nOf m0 := by
    show (st1.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [hm1.regs .X2 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
    show (2 ^ 64 - m0.regs.X2.toNat + 136 % 2 ^ 64) % 2 ^ 64 = 136 - nOf m0
    have : nOf m0 = m0.regs.X2.toNat := rfl
    omega
  have hfr1 : Fr m0 st1.data st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun r hr => ?_, fun _ _ => rfl, hk1⟩
    · rw [hm1.sp]; simp only [Sym.eval, hbF0]; simp
    · rw [hm1.regs .X19 _ rfl]; rfl
    · rw [hm1.regs .X20 _ rfl]; rfl
    · rw [hm1.regs .X22 _ rfl]; simp only [Sym.eval, hbF0]; rfl
    · rw [hm1.regs .X29 _ rfl]; simp only [Sym.eval, hbF0]; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Match.reg_atom hm1 rfl
  -- `memset`: the block past the input.
  have hpn : (frAt m0 + BitVec.ofNat 64 (200 + nOf m0)).toNat = (frAt m0).toNat + 200 + nOf m0 := by
    rw [frAddr_toNat g (by omega)]; omega
  refine call_then hpc1 hmemset ?pre1 fun st2 hpc2 hpost2 => ?_
  case pre1 =>
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [hX0, add_ofNat_add]; rw [hX2] at hi; exact hk1 _ (hmapF _ (by omega))
    · show st1.data.regs.X0.toBitVec.toNat + st1.data.regs.X2.toNat ≤ _
      rw [hX0, hX2, hpn]; omega
  obtain ⟨-, hbytes2, hsame2, hsaved2⟩ := hpost2
  rw [hX0, hX2] at hbytes2 hsame2
  rw [show st1.data.regs.X1.toUInt8 = 0 by
    rw [UInt64.toUInt8, show st1.data.regs.X1.toNat = 0 by
      show st1.data.regs.X1.toBitVec.toNat = 0
      rw [hX1]; rfl]; rfl] at hbytes2
  have hfr2 : Fr m0 st1.data st2.data := hfr1.call hsaved2 fun p hp => hsame2 p fun hr =>
    hp (chgF_of_frame g (o := 200 + nOf m0) (t := 136 - nOf m0) (by omega) hr)
  -- `b1`, then `memcpy`: the input.
  have hpc2' : st2.pc = Host.addrOf (k + b1Offset) := by rw [hpc2]; rfl
  have hwf2 : (Env.ofMachine st2.data [(frAt m0, 400)]).WF :=
    Env.wf_of ⟨⟨fun i hi => hfr2.kept _ (hmapF i hi), hFnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hbF2 : (Env.ofMachine st2.data [(frAt m0, 400)]).base 0 = frAt m0 :=
    Env.base_ofMachine _ _ _ rfl
  have hm2 : Match (Env.ofMachine st2.data [(frAt m0, 400)]) copyS st2.data :=
    match_ofMachine ⟨rfl, fun _ => by rw [hf]; have := g.al; omega, trivial⟩
      (by rw [hfr2.sp]; simp only [Sym.eval, hbF2]; simp)
      ⟨by
        show (st2.data.regs.getXReg .X29).toBitVec = _
        rw [hfr2.x29]; simp only [Sym.eval, hbF2]; rfl, trivial⟩ trivial trivial trivial
  refine exec_at (hb1 hp) run_b1 hwf2 hpc2' hm2 fun st3 hm3 hpc3 => ?_
  have hX0' : st3.data.regs.X0.toBitVec = frAt m0 + BitVec.ofNat 64 200 := by
    show (st3.data.regs.getXReg .X0).toBitVec = _
    rw [hm3.regs .X0 _ rfl]; simp only [Sym.eval, hbF2]; rfl
  have hX1' : st3.data.regs.X1.toBitVec = dAt m0 := by
    show (st3.data.regs.getXReg .X1).toBitVec = _
    rw [hm3.regs .X1 _ rfl]
    show (st2.data.regs.getXReg .X21).toBitVec = _
    rw [hsaved2.1 .X21 rfl, hm1.regs .X21 _ rfl]
    rfl
  have hX2' : st3.data.regs.X2.toNat = nOf m0 := by
    show (st3.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [hm3.regs .X2 _ rfl]
    exact hfr2.x20
  have hfr3 : Fr m0 st1.data st3.data := hfr2.update
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Match.reg_eq hm2 hm3 rfl rfl)
    (Match.sp_eq hm2 hm3 rfl)
    (fun p _ => hm3.get?_mem0 hwf2 fun hw => by
      obtain ⟨w, hw, _⟩ := hw
      simp at hw)
    (hm3.kept hwf2)
  have hp200 : (frAt m0 + BitVec.ofNat 64 200).toNat = (frAt m0).toNat + 200 := frAddr_toNat g (by omega)
  have hdata : ∀ i < nOf m0, st3.data.dmem.get? (dAt m0 + BitVec.ofNat 64 i) =
      m0.dmem.get? (dAt m0 + BitVec.ofNat 64 i) := fun i hi => outside_same g hpro hfr3 (by
    rw [toNat_add_ofNat' (by have := g.d; omega)]
    have := g.ds
    omega)
  refine call_then hpc3 hmemcpy ?pre2 fun st4 hpc4 hpost4 => ?_
  case pre2 =>
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_⟩
    · rw [hX0', add_ofNat_add]; rw [hX2'] at hi; exact hfr3.kept _ (hmapF _ (by omega))
    · rw [hX1']; rw [hX2'] at hi; exact hfr3.kept _ (hmapD i hi)
    · show st3.data.regs.X0.toBitVec.toNat + st3.data.regs.X2.toNat ≤ _
      rw [hX0', hX2', hp200]; omega
    · show st3.data.regs.X1.toBitVec.toNat + st3.data.regs.X2.toNat ≤ _
      rw [hX1', hX2']; exact g.d
    · show st3.data.regs.X0.toBitVec.toNat + st3.data.regs.X2.toNat ≤ st3.data.regs.X1.toBitVec.toNat ∨
        st3.data.regs.X1.toBitVec.toNat + st3.data.regs.X2.toNat ≤ st3.data.regs.X0.toBitVec.toNat
      rw [hX0', hX1', hX2', hp200, hf]
      have := g.ds
      omega
  obtain ⟨-, hbytes4, hsame4, hsaved4⟩ := hpost4
  rw [hX0', hX1', hX2', bytesOf_congr hdata] at hbytes4
  rw [hX0', hX2'] at hsame4
  have hfr4 : Fr m0 st1.data st4.data := hfr3.call hsaved4 fun p hp => hsame4 p fun hr =>
    hp (chgF_of_frame g (o := 200) (t := nOf m0) (by omega) hr)
  refine Eventually.done _ ⟨by rw [hpc4]; rfl, st1.data, hpro, hfr4, fun i h1 h2 => ?_⟩
  -- The frame's byte `i` after each copy.
  have hi : (frAt m0 + BitVec.ofNat 64 i).toNat = (frAt m0).toNat + i := frAddr_toNat g (by omega)
  by_cases hc : 200 ≤ i ∧ i < 200 + nOf m0
  · rw [ite_neg' (by omega), ite_pos' hc.2]
    unfold frByte
    rw [show frAt m0 + BitVec.ofNat 64 i = frAt m0 + BitVec.ofNat 64 200 + BitVec.ofNat 64 (i - 200) by
      rw [add_ofNat_add, show 200 + (i - 200) = i by omega],
      hbytes4 (i - 200) (by rw [length_bytesOf]; omega), Option.getD_some, getElem_eq_getD]
    rfl
  have h43 : frByte m0 st4.data i = frByte m0 st2.data i := by
    unfold frByte
    rw [hsame4 _ fun hr => hc (by rw [inRange_iff (by omega), hp200, hi] at hr; omega)]
    exact congrArg (·.getD 0) (Match.get?_mem0 hm3 hwf2 fun hw => by
      obtain ⟨w, hw, _⟩ := hw
      simp at hw)
  rw [h43]
  by_cases hz : 200 + nOf m0 ≤ i
  · rw [ite_neg' (by omega), ite_neg' (by omega)]
    unfold frByte
    rw [show frAt m0 + BitVec.ofNat 64 i =
        frAt m0 + BitVec.ofNat 64 (200 + nOf m0) + BitVec.ofNat 64 (i - (200 + nOf m0)) by
      rw [add_ofNat_add, show 200 + nOf m0 + (i - (200 + nOf m0)) = i by omega],
      hbytes2 (i - (200 + nOf m0)) (by simp; omega)]
    simp
  · rw [ite_pos' (by omega)]
    unfold frByte
    rw [hsame2 _ fun hr => hz (by rw [inRange_iff (by omega), hpn, hi] at hr; omega)]
    exact hz1 i h1 (by omega)

end

end NativeRustcArm.Hasher.Hash
