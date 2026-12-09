module

public import NativeRustcArm.Code.Common.KeccakF.Names

public import NativeRustcArm.Hasher.HashA

/-!
# `keccak256::hash`: the padding and the permutation

From `StageA`, `b2a` loads the block's last byte into X9 (`0`, since the input is shorter than 135
bytes) and XORs `PAD_FIRST` into the byte after the input (`StageB`, `stageB_spec`); `b2b` XORs
`PAD_LAST` into the block's last byte and copies the block over the state's first 136 bytes, its
last 64 zero: the state is the final block (`finalBlock`) absorbed into the zero state
(`xorBlock`). It calls `keccak_f` on the state (`StageC`, `stageC_spec`).
-/

namespace NativeRustcArm.Hasher.Hash

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm.Common.Hash NativeRustcArm

@[expose] public section

/-- After `PAD_FIRST`: the state's last 64 bytes zero, the block the input then zeros,
`PAD_FIRST` after the input; X0 the state, X9's low byte zero. -/
structure StageB (m0 m1 m : MachineData) : Prop where
  fr : Fr m0 m1 m
  x0 : m.regs.X0.toBitVec = frAt m0
  x9 : byteOf m.regs.X9.toBitVec 0 = 0
  bytes : ∀ i, 136 ≤ i → i < 336 → frByte m0 m i =
    (if i < 200 then 0 else if i < 200 + nOf m0 then (dataOf m0).getD (i - 200) 0 else 0) ^^^
      (if i = 200 + nOf m0 then 1 else 0)

/-- After `keccak_f`: the zero state absorbed the final block. -/
structure StageC (m0 m1 m : MachineData) : Prop where
  fr : Fr m0 m1 m
  state : bytesOf m.dmem (frAt m0) 200 =
    keccakF (NativeRustc.Keccak.xorBlock (List.replicate 200 0) (finalBlock (dataOf m0)))

end

public section

theorem length_dataOf (m0 : MachineData) : (dataOf m0).length = nOf m0 := length_bytesOf ..

/-- The writes `[padW]` give byte `j` of the frame. -/
theorem findWrite_padW (j : Nat) : findWrite 0 j [padW] =
    if j = 335 then some (padW.v, 0) else none := by
  by_cases h : j = 335
  · subst h; rfl
  · simp only [findWrite, padW, h, ↓reduceIte]
    rw [ite_neg' (by omega)]

variable [Host] {k : Nat}

/-- **`PAD_FIRST`.** -/
theorem stageB_spec (hp : Placed code k) {m0 m1 m : MachineData} (hpre : HashPre m0)
    (hA : StageA m0 m1 m) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + (b2Offset + b2a.length)) ∧ StageB m0 m1 st.data)
      ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  have g := geo_of hpre
  have hn := g.n
  have hfr := hA.fr
  have hFnw := frAt_noWrap g
  have hmapF : Mapped m.dmem (frAt m0) 400 := fun i hi => hfr.kept _ (mapped_frame hpre i hi)
  have hpa := frAddr_toNat g (i := 200 + nOf m0) (by omega)
  have hpl := frAddr_toNat g (i := 335) (by omega)
  have hwf : (Env.ofMachine m [(frAt m0 + BitVec.ofNat 64 (200 + nOf m0), 1),
      (frAt m0 + BitVec.ofNat 64 335, 1)]).WF :=
    Env.wf_of ⟨⟨fun i hi => by rw [add_ofNat_add]; exact hmapF _ (by omega),
        by show _ + 1 ≤ _; rw [hpa]; omega⟩,
      ⟨fun i hi => by rw [add_ofNat_add]; exact hmapF _ (by omega),
        by show _ + 1 ≤ _; rw [hpl]; omega⟩, trivial⟩
      (List.pairwise_pair.mpr (by
        show _ + 1 ≤ _ ∨ _ + 1 ≤ _
        rw [hpa, hpl]; omega))
  have hb0 : (Env.ofMachine m [(frAt m0 + BitVec.ofNat 64 (200 + nOf m0), 1),
      (frAt m0 + BitVec.ofNat 64 335, 1)]).base 0 = frAt m0 + BitVec.ofNat 64 (200 + nOf m0) :=
    Env.base_ofMachine m _ _ rfl
  have hb1 : (Env.ofMachine m [(frAt m0 + BitVec.ofNat 64 (200 + nOf m0), 1),
      (frAt m0 + BitVec.ofNat 64 335, 1)]).base 1 = frAt m0 + BitVec.ofNat 64 335 :=
    Env.base_ofMachine m _ _ rfl
  have hma : Match (Env.ofMachine m [(frAt m0 + BitVec.ofNat 64 (200 + nOf m0), 1),
      (frAt m0 + BitVec.ofNat 64 335, 1)]) padS m :=
    match_ofMachine ⟨rfl, by simp, rfl, by simp, trivial⟩ rfl
      ⟨by
        show (m.regs.getXReg .X29).toBitVec = _
        rw [hfr.x29]
        simp only [Sym.eval, hb1]
        show _ = frAt m0 + BitVec.ofNat 64 335 + BitVec.ofNat 64 1
        rw [add_ofNat_add], trivial⟩ trivial trivial
      ⟨by
        simp only [padAddr, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64,
          Env.ofMachine_regs, hb0, hfr.x22, BitVec.apply_mem_extend, BitVec.unsigned]
        rw [hfr.x20, BitVec.ofInt_natCast]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt, MemWidth.bits]
        omega, trivial⟩
  refine exec_then (hb2a hp) run_b2a hwf hma fun st hm' hpc => ?_
  have hl := b2a_mem
  rw [after_eq run_b2a] at hl
  have hmem : ∀ p, ¬p = frAt m0 + BitVec.ofNat 64 (200 + nOf m0) →
      st.data.dmem.get? p = m.dmem.get? p := fun p hp =>
    hm'.get?_mem0 hwf fun hw => hp (by
      have := written_hasher (fun w hw => by rw [hl] at hw; simp at hw; subst hw; simp) hw
      apply BitVec.eq_of_toNat_eq
      omega)
  have hpad : st.data.dmem.get? (frAt m0 + BitVec.ofNat 64 (200 + nOf m0)) =
      some ((m.dmem.get? (frAt m0 + BitVec.ofNat 64 (200 + nOf m0))).getD 0 ^^^ 1) := by
    have := hm'.mem 0 _ 1 rfl 0 (by omega)
    rw [BitVec.add_zero] at this
    rw [this, hl]
    simp only [memByte, findWrite, Nat.le_refl, Nat.zero_add, Nat.zero_lt_one, and_self, ↓reduceIte,
      Nat.sub_zero, Sym.eval]
    rw [byteOf_eorW32, byteOf_load (by omega) (by omega), hb0, Env.ofMachine_mem0,
      Nat.add_zero, BitVec.add_zero, byteOf_ofNat_lt 1 (by omega)]
    rfl
  have hfr' : Fr m0 m1 st.data := hfr.update
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Match.reg_eq hma hm' rfl rfl)
    (Match.sp_eq hma hm' rfl)
    (fun p hp => hmem p fun h => hp (chgF_of_frame g (o := 200 + nOf m0) (t := 1) (by omega)
      (by rw [h, frame_inRange_iff g (by omega), hpa]; omega)))
    (hm'.kept hwf)
  have hx9 : byteOf st.data.regs.X9.toBitVec 0 = 0 := by
    show byteOf (st.data.regs.getXReg .X9).toBitVec 0 = 0
    rw [hm'.regs .X9 _ rfl]
    simp only [Sym.eval]
    rw [byteOf_load (by omega) (by omega), hb1, Env.ofMachine_mem0]
    have := hA.bytes 335 (by omega) (by omega)
    unfold frByte at this
    rw [ite_neg' (by omega), ite_neg' (by omega)] at this
    simpa using this
  refine Eventually.done _ ⟨by rw [hpc]; rfl, hfr', ?_, hx9, fun i h1 h2 => ?_⟩
  · show (st.data.regs.getXReg .X0).toBitVec = _
    rw [hm'.regs .X0 _ rfl]
    exact hfr.sp
  have hA' := hA.bytes i h1 h2
  unfold frByte at hA' ⊢
  by_cases hi : i = 200 + nOf m0
  · subst hi
    rw [hpad, Option.getD_some, hA', ite_pos' rfl]
  · rw [hmem _ fun h => hi (by
      have := congrArg BitVec.toNat h
      rw [hpa, frAddr_toNat g (by omega)] at this
      omega), hA', ite_neg' hi, UInt8.xor_zero]

/-- **The final block absorbed.** -/
theorem stageC_spec (hp : Placed code k)
    (hkf : Spec (Labels.label NativeRustcArm.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {m0 m1 m : MachineData} (hpre : HashPre m0) (hpro : Pro m0 m1) (hB : StageB m0 m1 m) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + b3Offset) ∧ StageC m0 m1 st.data)
      ⟨m, Host.addrOf (k + (b2Offset + b2a.length))⟩ := by
  have g := geo_of hpre
  have gr := geoRc_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hn := g.n
  have hfr := hB.fr
  have hFnw := frAt_noWrap g
  have hmapS := mapped_stack hpre
  have hmapF : Mapped m.dmem (frAt m0) 400 := fun i hi => hfr.kept _ (mapped_frame hpre i hi)
  have hS192 : (frAt m0 - 192#64).toNat = (spAt m0).toNat - 592 := by
    rw [stack_keccak g, stackBelow_toNat hs]
  have hwf : (Env.ofMachine m [(frAt m0, 400)]).WF :=
    Env.wf_of ⟨⟨hmapF, hFnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hbF : (Env.ofMachine m [(frAt m0, 400)]).base 0 = frAt m0 := Env.base_ofMachine m _ _ rfl
  have hmx : Match (Env.ofMachine m [(frAt m0, 400)]) xorS m :=
    match_ofMachine ⟨rfl, fun _ => by rw [hf]; have := g.al; omega, trivial⟩
      (by rw [hfr.sp]; simp only [Sym.eval, hbF]; simp)
      ⟨by
        show (m.regs.getXReg .X29).toBitVec = _
        rw [hfr.x29]; simp only [Sym.eval, hbF]; rfl, trivial⟩ trivial trivial trivial
  refine exec_then (hb2b hp) run_b2b hwf hmx fun st5 hm5 hpc5 => ?_
  have hl := b2b_mem
  rw [after_eq run_b2b] at hl
  have hTl := length_dataOf m0
  -- The frame's bytes before `b2b`.
  have hold : ∀ i, 136 ≤ i → i < 336 → (m.dmem.get? (frAt m0 + BitVec.ofNat 64 i)).getD 0 =
      (if i < 200 then 0 else if i < 200 + nOf m0 then (dataOf m0).getD (i - 200) 0 else 0) ^^^
        (if i = 200 + nOf m0 then 1 else 0) := hB.bytes
  -- The state is the final block absorbed into the zero state.
  have hbyte : ∀ j < 200, (st5.data.dmem.get? (frAt m0 + BitVec.ofNat 64 j)).getD 0 =
      (NativeRustc.Keccak.xorBlock (List.replicate 200 0) (finalBlock (dataOf m0))).getD j 0 := by
    intro j hj
    rw [getD_xorBlock _ _ hj, hm5.mem 0 (frAt m0) 400 rfl j (by omega), hl]
    unfold memByte
    rw [findWrite_blockMem j (by omega)]
    have hz : (List.replicate 200 (0 : UInt8)).getD j 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
    rw [hz]
    -- A byte of the block below its last, as `b2b` reads it.
    have hblk : ∀ t < 135, (m.dmem.get? (frAt m0 + BitVec.ofNat 64 (200 + t))).getD 0 =
        (finalBlock (dataOf m0)).getD t 0 := fun t ht => by
      rw [hold (200 + t) (by omega) (by omega), getD_finalBlock (by omega) (by omega), hTl,
        ite_neg' (by omega : ¬t = 135), UInt8.xor_zero, ite_neg' (by omega)]
      by_cases h1 : t < nOf m0
      · rw [ite_pos' (by omega), ite_pos' h1, show 200 + t - 200 = t by omega,
          ite_neg' (by omega : ¬200 + t = 200 + nOf m0), ite_neg' (by omega : ¬t = nOf m0)]
      · rw [ite_neg' (by omega), ite_neg' h1]
        by_cases h2 : t = nOf m0
        · rw [ite_pos' (by omega), ite_pos' h2]
        · rw [ite_neg' (by omega), ite_neg' h2]
    by_cases h1 : j < 128
    · rw [ite_pos' h1, ite_pos' (by omega), UInt8.zero_xor]
      simp only [Option.getD_some, laneW, Sym.eval]
      rw [byteOf_load (by omega) (by omega), hbF, Env.ofMachine_mem0,
        show 200 + 8 * (j / 8) + j % 8 = 200 + j by omega]
      exact hblk j (by omega)
    rw [ite_neg' h1]
    by_cases h2 : j < 136
    · rw [ite_pos' h2, ite_pos' h2, UInt8.zero_xor]
      simp only [Option.getD_some, lane16]
      rw [eval_assemble hbF, byteOf_ofNat_ofBytes _ (by simp)]
      conv_lhs => simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range
        (show j - 128 < 8 by omega), Option.map_some, Option.getD_some]
      have hmb := memByte_eq (ws := [padW]) (r := 0) (b := frAt m0) (sz := 400) hwf rfl
        (j := 328 + (j - 128)) (by omega)
      unfold memByte at hmb
      rw [findWrite_padW] at hmb
      by_cases h3 : j = 135
      · subst h3
        rw [ite_pos' rfl] at hmb
        simp only [Option.some.injEq] at hmb
        rw [← hmb, getD_finalBlock (by omega) (by omega), hTl, ite_neg' (by omega),
          ite_neg' (by omega), ite_pos' rfl]
        simp only [padW, Sym.eval]
        rw [byteOf_eorW32, Env.ofMachine_regs, show (m.regs.getXReg .X9).toBitVec = m.regs.X9.toBitVec
          from rfl, hB.x9, byteOf_ofNat_lt 128 (by omega)]
        rfl
      · rw [ite_neg' (by omega)] at hmb
        rw [show 328 + (j - 128) = 200 + j by omega] at hmb ⊢
        rw [← hblk j (by omega)]
        have hsome : (m.dmem.get? (frAt m0 + BitVec.ofNat 64 (200 + j))).isSome :=
          hmapF _ (by omega)
        revert hmb hsome
        simp only [Env.ofMachine_mem0]
        cases m.dmem.get? (frAt m0 + BitVec.ofNat 64 (200 + j)) <;> simp
        exact fun h => h.symm
    · rw [ite_neg' h2, ite_neg' (by omega : ¬j = 335)]
      simp only [Env.ofMachine_mem0]
      rw [hold j (by omega) (by omega), ite_pos' (by omega), ite_neg' (by omega), UInt8.xor_zero,
        ite_neg' h2]
  have hxor : bytesOf st5.data.dmem (frAt m0) 200 =
      NativeRustc.Keccak.xorBlock (List.replicate 200 0) (finalBlock (dataOf m0)) := by
    refine ext_getD (by simp [length_bytesOf, NativeRustc.Keccak.xorBlock, length_stateBytes])
      fun j hj => ?_
    rw [length_bytesOf] at hj
    rw [getD_bytesOf _ _ hj, hbyte j hj]
  -- `keccak_f`.
  have hsp5 : st5.data.regs.SP.toBitVec = frAt m0 := by
    rw [Match.sp_eq hmx hm5 rfl]; exact hfr.sp
  have hspN : st5.data.regs.SP.toNat = (spAt m0).toNat - 400 := by
    show st5.data.regs.SP.toBitVec.toNat = _
    rw [hsp5, hf]
  have hsb : stackBelow st5.data 192 = frAt m0 - 192#64 := by
    rw [stackBelow, hsp5]
  have hX0 : st5.data.regs.X0.toBitVec = frAt m0 := by
    show (st5.data.regs.getXReg .X0).toBitVec = _
    rw [Match.reg_atom hm5 rfl]
    exact hB.x0
  have hnw5 : ∀ p, ¬((frAt m0).toNat ≤ p.toNat ∧ p.toNat < (frAt m0).toNat + 336) →
      st5.data.dmem.get? p = m.dmem.get? p := fun p hp =>
    hm5.get?_mem0 hwf fun hw => hp (by
      obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hw
      rw [hl] at hw
      obtain ⟨hr0, hoff⟩ := blockMem_bounds w hw
      rw [hr0] at hb
      simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      omega)
  have hfr5 : Fr m0 m1 st5.data := hfr.update
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Match.reg_eq hmx hm5 rfl rfl)
    (Match.sp_eq hmx hm5 rfl)
    (fun p hp => hnw5 p fun h => hp (Or.inl ((inRange_iff (by omega)).mpr h)))
    (hm5.kept hwf)
  have hstack : ∀ i < 192, frAt m0 - 192#64 + BitVec.ofNat 64 i = stackBelow m0 hashStack +
      BitVec.ofNat 64 i := fun i _ => by rw [stack_keccak g]
  have hstF : ∀ i < 200, frAt m0 + BitVec.ofNat 64 i = stackBelow m0 hashStack +
      BitVec.ofNat 64 (192 + i) := fun i hi => (stack_frame g i (by omega)).symm
  refine call_then hpc5 hkf ?pre fun st6 hpc6 hpost6 => ?_
  case pre =>
    simp only [KeccakFPre, keccakFStack]
    refine ⟨⟨by rw [hspN]; have := g.al; omega, by rw [hspN]; omega, fun i hi => ?_⟩,
      ⟨fun i hi => ?_, gr.nw, ?_⟩, fun i hi => ?_, ?_, ?_, ?_⟩
    · rw [show st5.data.regs.SP.toBitVec - BitVec.ofNat 64 192 = stackBelow st5.data 192 from rfl,
        hsb, hstack i hi]
      exact hfr5.kept _ (hmapS i (by omega))
    · have hrcl : rcBytes.length = 192 := by
        rw [rcBytes, List.length_flatMap]
        simp only [length_wordBytes]
        rfl
      rw [hrcl] at hi
      rw [outside_same g hpro hfr5 (by
        rw [toNat_add_ofNat' (by have := gr.nw; omega)]
        have := gr.rs
        omega)]
      exact hpre.2.1.1 i (by rw [hrcl]; exact hi)
    · show _ + 192 ≤ (stackBelow st5.data 192).toNat ∨ (stackBelow st5.data 192).toNat + 192 ≤ _
      rw [hsb, hS192]
      have := gr.rs
      omega
    · rw [hX0, hstF i hi]
      exact hfr5.kept _ (hmapS (192 + i) (by omega))
    · show st5.data.regs.X0.toBitVec.toNat + 200 ≤ _
      rw [hX0]; omega
    · show st5.data.regs.X0.toBitVec.toNat + 200 ≤ (stackBelow st5.data 192).toNat ∨
        (stackBelow st5.data 192).toNat + 192 ≤ st5.data.regs.X0.toBitVec.toNat
      rw [hX0, hsb, hS192, hf]
      omega
    · show st5.data.regs.X0.toBitVec.toNat + 200 ≤ rcAddr.toNat ∨
        rcAddr.toNat + 192 ≤ st5.data.regs.X0.toBitVec.toNat
      rw [hX0, hf]
      have := gr.rs
      omega
  obtain ⟨hbytesK, hsameK, hsavedK⟩ := hpost6
  rw [hX0, hxor] at hbytesK
  rw [hX0, show keccakFStack = 192 from rfl, hsb] at hsameK
  have hfr6 : Fr m0 m1 st6.data := hfr5.call hsavedK fun p hp => hsameK p fun hr => hp (by
    rcases hr with hr | hr
    · left
      rw [inRange_iff (by omega)] at hr
      rw [inRange_iff (by omega)]
      omega
    · exact Or.inr hr)
  refine Eventually.done _ ⟨by rw [hpc6]; rfl, hfr6, ?_⟩
  have := bytesOf_of_bytesAt hbytesK
  rwa [keccakF, length_stateBytes, ← keccakF] at this

end

end NativeRustcArm.Hasher.Hash
