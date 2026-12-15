module

public import NativeRustcArm.Code.Common.KeccakF.Names
public import NativeRustcArm.Code.Common.Memcpy.Names
public import NativeRustcArm.KeccakF.Spec
public import NativeRustcArm.Mem.Memcpy
public import NativeRustcArm.Rodata

public import NativeRustcProverArm.Transcript.Proof.Frame
public import NativeRustcProverArm.Transcript.Proof.Rodata
public import NativeRustcProverArm.Transcript.Proof.NewInv

/-!
# `transcript_new` on AArch64

**`new_spec`**: rustc's `transcript_new`, placed anywhere in the program, meets its contract
(`NewPre`, `NewPost`) given the contracts of `memcpy` and `keccak_f`. The prologue and the IV's
read (`b0a`) save the callee-saved registers and copy the IV into the frame; `b0b` copies the
public input, writes the tag of `ground` and the seed's lanes (`lanesBytes_seedInput`) and calls
`keccak_f`; `b1` zeroes the rate and the count and copies the state out (`memcpy`); `b2` restores
the callee-saved registers. The bytes it leaves are a seeded state (`stateBytes_seeded`).

**`new_confined`** and **`new_correct`**: the end statements of
`ProverAsm.Statement.Transcript.Arm`, the first from `new_spec` on the confined state, the second
by the frame of a confined run (`returns_of_frame`).
-/

namespace NativeRustcProverArm.Transcript

open NativeRustc NativeRustc.Keccak NativeRustcArm.Sym NativeRustcArm NativeRustcArm.Hasher
open NativeProver.Transcript NativeRustcProverArm.Transcript.New
open ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.Arm
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

public section

/-- A digest is 32 bytes. -/
private theorem length_digestBytes (d : Digest256) : (digestBytes d).length = digestSize := by
  simp [digestBytes, List.length_flatMap, length_wordBytes]

variable [Host]

/-- **`transcript_new` meets its contract.** -/
theorem new_spec {k : Nat} (hp : Placed New.code k)
    (hmemcpy : Spec (Labels.label NativeRustcArm.Common.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hkf : Spec (Labels.label NativeRustcArm.Common.KeccakF.entryLabel) KeccakFPre KeccakFPost) :
    Spec (Labels.label New.entryLabel) NewPre NewPost := by
  intro m0 hpre
  have g := geo_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hlt := (spAt m0).isLt
  have hFnw : (frAt m0).toNat + 336 ≤ 2 ^ 64 := by rw [hf]; omega
  have hF : ∀ i, i < 336 → (frAt m0 + BitVec.ofNat 64 i).toNat = (frAt m0).toNat + i := fun i hi =>
    toNat_add_ofNat' (by omega)
  have hmapF0 := mapped_frame0 hpre
  have hal : (frAt m0).toNat % 16 = 0 := by rw [hf]; have := g.al; omega
  rw [lbl_entry hp]
  -- The prologue and the IV.
  have hwf0 : (Env.ofMachine m0 [(frAt m0, 336), (ivAt m0, 32)]).WF :=
    Env.wf_of ⟨⟨hmapF0, hFnw⟩, ⟨hpre.2.2.2.2.1, g.iv⟩, trivial⟩
      (List.pairwise_pair.mpr (by
        show (frAt m0).toNat + 336 ≤ (ivAt m0).toNat ∨ (ivAt m0).toNat + 32 ≤ (frAt m0).toNat
        rw [hf]; have := g.ivS; omega))
  have hbF0 := base_frame m0 [(ivAt m0, 32)] (frAt m0)
  have hbI0 : (Env.ofMachine m0 [(frAt m0, 336), (ivAt m0, 32)]).base 1 = ivAt m0 :=
    Env.base_ofMachine m0 _ _ rfl
  have hm0 : Match (Env.ofMachine m0 [(frAt m0, 336), (ivAt m0, 32)]) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ => hal, rfl, by simp, trivial⟩
      (by
        simp only [Sym.eval, hbF0]
        show spAt m0 = spAt m0 - 336#64 + 336#64
        exact (BitVec.sub_add_cancel _ _).symm)
      ⟨by
        show ivAt m0 = _
        simp only [Sym.eval, hbI0]
        simp, trivial⟩ trivial trivial trivial
  refine exec_then (hb0a hp) run_b0a hwf0 hm0 fun st1 hm1 hpc1 => ?_
  have hl0 := b0a_mem
  rw [after_eq run_b0a] at hl0
  have hsl0 := b0a_slots
  rw [after_eq run_b0a] at hsl0
  have hiv0 := b0a_iv
  rw [after_eq run_b0a] at hiv0
  have hz0 := b0a_zero
  rw [after_eq run_b0a] at hz0
  have hpro : Pro m0 st1.data :=
    ⟨fun p hp => hm1.get?_mem0 hwf0 fun hw => hp ((inRange_iff hFnw).mpr
      (written_hasher (fun w hw => ⟨(hl0 w hw).1, (hl0 w hw).2.2⟩) hw)),
    fun p hpm => hm1.bytesAt_write (r := 0) (o := p.1) (n := 8) (sz := 336) rfl (by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with h | h | h | h <;> rw [h] <;> decide)
      (hsl0 p hpm)⟩
  have hfr1 : Fr m0 st1.data st1.data := by
    refine ⟨?_, ?_, fun r hr => ?_, fun _ _ => rfl, hm1.kept hwf0⟩
    · rw [hm1.sp]; simp only [Sym.eval, hbF0]; simp
    · rw [hm1.regs .X19 _ rfl]; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Match.reg_atom hm1 rfl
  have hiv1 : ∀ j < 32, frByte m0 st1.data (240 + j) = (bytesOf m0.dmem (ivAt m0) 32).getD j 0 := by
    intro j hj
    rw [frByte_match hm1 (by omega)]
    unfold memByte
    rw [hiv0 j hj]
    simp only [Option.getD_some, Sym.eval]
    rw [byteOf_load (by omega) (by omega), hbI0, Env.ofMachine_mem0,
      show 8 * (j / 8) + j % 8 = j by omega, getD_bytesOf _ _ hj]
  have hz1 : ∀ j < 64, frByte m0 st1.data (176 + j) = 0 := by
    intro j hj
    rw [frByte_match hm1 (by omega)]
    unfold memByte
    rw [hz0 j hj]
    simp [Sym.eval, byteOf]
  -- The public input, the tag, the lanes, `keccak_f`.
  have hwf1 : (Env.ofMachine st1.data [(frAt m0, 336), (piAt m0, 32)]).WF :=
    Env.wf_of ⟨⟨fun i hi => hfr1.kept _ (hmapF0 i hi), hFnw⟩,
      ⟨fun i hi => hfr1.kept _ (hpre.2.2.2.2.2.2.1 i hi), g.pi⟩, trivial⟩
      (List.pairwise_pair.mpr (by
        show (frAt m0).toNat + 336 ≤ (piAt m0).toNat ∨ (piAt m0).toNat + 32 ≤ (frAt m0).toNat
        rw [hf]; have := g.piS; omega))
  have hbF1 := base_frame st1.data [(piAt m0, 32)] (frAt m0)
  have hbP1 : (Env.ofMachine st1.data [(frAt m0, 336), (piAt m0, 32)]).base 1 = piAt m0 :=
    Env.base_ofMachine st1.data _ _ rfl
  have hm1' : Match (Env.ofMachine st1.data [(frAt m0, 336), (piAt m0, 32)]) midS st1.data :=
    match_ofMachine ⟨rfl, fun _ => hal, rfl, by simp, trivial⟩
      (by rw [hfr1.sp]; simp only [Sym.eval, hbF1]; simp)
      ⟨by
        show (st1.data.regs.getXReg .X29).toBitVec = _
        rw [hm1.regs .X29 _ rfl]
        simp only [Sym.eval, hbF0, hbF1],
        by
          show (st1.data.regs.getXReg .X2).toBitVec = _
          rw [Match.reg_atom hm1 rfl]
          show piAt m0 = _
          simp only [Sym.eval, hbP1]
          simp, trivial⟩ trivial trivial trivial
  have hpc1' : st1.pc = Host.addrOf (k + (b0Offset + b0a.length)) := by rw [hpc1, Nat.add_assoc]
  refine exec_at (hb0b hp) run_b0b hwf1 hpc1' hm1' fun st2 hm2 hpc2 => ?_
  have hl1 := b0b_mem
  rw [after_eq run_b0b] at hl1
  have htag1 := b0b_tag
  rw [after_eq run_b0b] at htag1
  have hln1 := b0b_lanes
  rw [after_eq run_b0b] at hln1
  have hfr2 : Fr m0 st1.data st2.data := hfr1.update
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Match.reg_eq hm1' hm2 rfl rfl)
    (Match.sp_eq hm1' hm2 rfl)
    (fun p hp => hm2.get?_mem0 hwf1 fun hw => hp (by
      obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hw
      obtain ⟨hr0, hoff⟩ := hl1 w hw
      rw [hr0] at hb
      simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [chgF_iff g]
      omega))
    (hm2.kept hwf1)
  have htag2 : ∀ j < 8, frByte m0 st2.data j = 0 := by
    intro j hj
    rw [frByte_match hm2 (by omega)]
    unfold memByte
    rw [htag1 j hj]
    simp [Sym.eval, byteOf]
  have hst2 : stOf m0 st2.data = bytesOf m0.dmem (ivAt m0) 32 ++ bytesOf m0.dmem (piAt m0) 32 ++
      List.replicate 136 0 := by
    refine ext_getD (by simp [stOf, length_bytesOf]) fun j hj => ?_
    rw [stOf, length_bytesOf] at hj
    rw [stOf, getD_bytesOf _ _ hj, add_ofNat_add]
    change frByte m0 st2.data (32 + j) = _
    rw [frByte_match hm2 (by omega)]
    unfold memByte
    rw [hln1 j hj]
    by_cases h1 : j < 32
    · rw [ite_pos' h1]
      simp only [Option.getD_some, Sym.eval]
      rw [byteOf_load (by omega) (by omega), hbF1, Env.ofMachine_mem0,
        show 240 + 8 * (j / 8) + j % 8 = 240 + j by omega,
        List.getD_append _ _ _ _ (by simp [length_bytesOf]; omega),
        List.getD_append _ _ _ _ (by rw [length_bytesOf]; exact h1)]
      exact hiv1 j h1
    · rw [ite_neg' h1]
      by_cases h2 : j < 64
      · rw [ite_pos' h2]
        simp only [Option.getD_some, Sym.eval]
        rw [byteOf_load (by omega) (by omega), hbP1, Env.ofMachine_mem0,
          show 8 * (j / 8) - 32 + j % 8 = j - 32 by omega,
          List.getD_append _ _ _ _ (by simp [length_bytesOf]; omega),
          List.getD_append_right _ _ _ _ (by rw [length_bytesOf]; omega), length_bytesOf,
          getD_bytesOf _ _ (by omega),
          hpro.same _ (by
            rw [frame_iff g, toNat_add_ofNat' (by have := g.pi; omega)]
            have := g.piS
            omega)]
      · rw [ite_neg' h2, List.getD_append_right _ _ _ _ (by simp [length_bytesOf]; omega),
          List.getD_replicate _ (by simp [length_bytesOf]; omega)]
        by_cases h3 : j < 144
        · rw [ite_pos' h3]
          simp [Sym.eval, byteOf]
        · rw [ite_neg' h3]
          have := hz1 (j - 144) (by omega)
          rwa [show 176 + (j - 144) = 32 + j by omega] at this
  have hX0 : st2.data.regs.X0.toBitVec = frAt m0 + BitVec.ofNat 64 32 := by
    show (st2.data.regs.getXReg .X0).toBitVec = _
    rw [hm2.regs .X0 _ rfl]
    simp only [Sym.eval, hbF1]
    rfl
  refine call_then hpc2 hkf (kf_pre hpre hpro hfr2 hX0) fun st3 hpc3 hpost3 => ?_
  obtain ⟨hfr3, hst3, hout3⟩ := kf_post hpre hfr2 hX0 hpost3
  rw [hst2] at hst3
  obtain ⟨d3, pc3⟩ := st3
  have hpc3' : pc3 = Host.addrOf (k + b1Offset) := by
    rw [show pc3 = _ from hpc3, Nat.add_assoc, Nat.add_assoc,
      show b0a.length + b0b.length = b0.length by
        rw [b0a, b0b, ← List.length_append, List.take_append_drop], b0_next]
  subst hpc3'
  -- The rate and the count zeroed, `memcpy` of the state.
  have hwf3 := wf_frame hpre hfr3
  have hbF3 := base_frame d3 [] (frAt m0)
  have hm3 : Match (Env.ofMachine d3 [(frAt m0, 336)]) frameS d3 :=
    match_ofMachine ⟨rfl, fun _ => hal, trivial⟩
      (by rw [hfr3.sp]; simp only [Sym.eval, hbF3]; simp) trivial trivial trivial trivial
  refine exec_then (hb1 hp) run_b1 hwf3 hm3 fun st4 hm4 hpc4 => ?_
  have hl3 := b1_mem
  rw [after_eq run_b1] at hl3
  have hs3 := b1_state
  rw [after_eq run_b1] at hs3
  have hfr4 : Fr m0 st1.data st4.data := hfr3.update
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Match.reg_eq hm3 hm4 rfl rfl)
    (Match.sp_eq hm3 hm4 rfl)
    (fun p hp => hm4.get?_mem0 hwf3 fun hw => hp (by
      obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hw
      obtain ⟨hr0, hoff⟩ := hl3 w hw
      rw [hr0] at hb
      simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [chgF_iff g]
      omega))
    (hm4.kept hwf3)
  have hby4 : ∀ j < 240, frByte m0 st4.data j =
      if 32 ≤ j ∧ j < 160 ∨ 232 ≤ j then 0 else frByte m0 d3 j := by
    intro j hj
    rw [frByte_match hm4 (by omega)]
    unfold memByte
    rw [hs3 j hj]
    by_cases h : 32 ≤ j ∧ j < 160 ∨ 232 ≤ j
    · rw [ite_pos' h, ite_pos' h]
      simp [Sym.eval, byteOf]
    · rw [ite_neg' h, ite_neg' h]
      rfl
  have hY0 : st4.data.regs.X0.toBitVec = fsAt m0 := by
    show (st4.data.regs.getXReg .X0).toBitVec = _
    rw [hm4.regs .X0 _ rfl]
    exact hfr3.x19
  have hY1 : st4.data.regs.X1.toBitVec = frAt m0 := by
    show (st4.data.regs.getXReg .X1).toBitVec = _
    rw [hm4.regs .X1 _ rfl]
    simp only [Sym.eval, hbF3]
    simp
  have hY2 : st4.data.regs.X2.toNat = 240 := by
    show (st4.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [hm4.regs .X2 _ rfl]
    rfl
  refine call_then hpc4 hmemcpy ⟨fun i hi => ?_, fun i hi => ?_, ?_, ?_, ?_⟩
    fun st5 hpc5 hpost5 => ?_
  · rw [hY0]; rw [hY2] at hi; exact hfr4.kept _ (hpre.2.2.1 i hi)
  · rw [hY1]; rw [hY2] at hi; exact hfr4.kept _ (hmapF0 i (by omega))
  · show st4.data.regs.X0.toBitVec.toNat + st4.data.regs.X2.toNat ≤ _
    rw [hY0, hY2]; exact g.fs
  · show st4.data.regs.X1.toBitVec.toNat + st4.data.regs.X2.toNat ≤ _
    rw [hY1, hY2, hf]; omega
  · show st4.data.regs.X0.toBitVec.toNat + st4.data.regs.X2.toNat ≤ st4.data.regs.X1.toBitVec.toNat ∨
      st4.data.regs.X1.toBitVec.toNat + st4.data.regs.X2.toNat ≤ st4.data.regs.X0.toBitVec.toNat
    rw [hY0, hY1, hY2, hf]
    rcases g.fsS with h | h
    · exact .inl (Nat.le_trans h (Nat.sub_le_sub_left (by decide) _))
    · exact .inr (by omega)
  obtain ⟨-, hbytes5, hsame5, hsaved5⟩ := hpost5
  rw [hY0, hY1, hY2] at hbytes5
  rw [hY0, hY2] at hsame5
  have hfr5 : Fr m0 st1.data st5.data := hfr4.call hsaved5 fun p hp => hsame5 p fun hr =>
    hp (Or.inr hr)
  -- The epilogue.
  obtain ⟨d5, pc5⟩ := st5
  have hpc5' : pc5 = Host.addrOf (k + b2Offset) := by
    rw [show pc5 = _ from hpc5, Nat.add_assoc, b1_next]
  subst hpc5'
  have hwf5 := wf_frame hpre hfr5
  have hbF5 := base_frame d5 [] (frAt m0)
  have hm5 : Match (Env.ofMachine d5 [(frAt m0, 336)]) frameS d5 :=
    match_ofMachine ⟨rfl, fun _ => hal, trivial⟩
      (by rw [hfr5.sp]; simp only [Sym.eval, hbF5]; simp) trivial trivial trivial trivial
  refine exec_then (hb2 hp) run_b2 hwf5 hm5 fun st hm' hpc' => ?_
  have hdm : st.data.dmem = d5.dmem := hm'.dmem_eq hwf5 b2_mem
  have hsl5 := b2_slots
  rw [after_eq run_b2] at hsl5
  have hslot : ∀ p ∈ slots, (Env.ofMachine d5 [(frAt m0, 336)]).load 0 p.1 8 =
      (m0.regs.getXReg p.2).toBitVec := by
    intro p hpm
    have hle : 304 ≤ p.1 ∧ p.1 + 8 ≤ 336 := by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases hpm with h | h | h | h <;> rw [h] <;> decide
    rw [Env.load_of_bytesAt (bs := (List.range 8).map (byteOf (m0.regs.getXReg p.2).toBitVec))
      (by simp) ?_, ofInt_ofBytes_byteOf]
    intro i hi
    simp only [List.length_map, List.length_range] at hi
    rw [hbF5, add_ofNat_add, Env.ofMachine_mem0, hfr5.same _ (by
      rw [chgF_iff g, hF _ (by omega), hf]
      have := g.fsS
      omega), ← add_ofNat_add, hpro.slots p hpm i (by simp [hi])]
  have hreg : ∀ p ∈ slots, st.data.regs.getXReg p.2 = m0.regs.getXReg p.2 := by
    intro p hpm
    apply UInt64.toBitVec_inj.mp
    rw [hm'.regs p.2 _ (hsl5 p hpm), Sym.eval, hslot p hpm]
  have hX30 : retOf st.data = retOf m0 := by
    unfold retOf
    rw [show st.data.regs.X30 = m0.regs.X30 from hreg (312, .X30) (by simp [slots])]
  have hs528 : (stackBelow m0 newStackSize).toNat = (spAt m0).toNat - 528 :=
    Finalize.toNat_sub_ofNat' (by show 528 ≤ (spAt m0).toNat; omega)
  refine Eventually.done _ ⟨by simpa [PcOk, hX30] using hpc', ?_, ?_, ?_⟩
  · -- The state.
    intro iv publicInput hiv hpi
    have hivB : bytesOf m0.dmem (ivAt m0) 32 = digestBytes iv := by
      have := bytesOf_of_bytesAt hiv
      rwa [length_digestBytes] at this
    have hpiB : bytesOf m0.dmem (piAt m0) 32 = digestBytes publicInput := by
      have := bytesOf_of_bytesAt hpi
      rwa [length_digestBytes] at this
    rw [hivB, hpiB] at hst3
    have hcopy := bytesOf_of_bytesAt hbytes5
    rw [length_bytesOf] at hcopy
    show StateBytes (bytesOf st.data.dmem (fsAt m0) 240) _
    rw [hdm, hcopy]
    refine stateBytes_seeded iv publicInput (length_bytesOf ..) (fun j hj => ?_)
      (fun j h1 h2 => ?_) (fun j h1 h2 => ?_) (fun j h1 h2 => ?_)
    · rw [getD_bytesOf _ _ (by omega)]
      change frByte m0 st4.data j = _
      rw [hby4 j (by omega), ite_neg' (by omega), hout3 j (by omega) (by omega), htag2 j hj]
    · rw [getD_bytesOf _ _ (by omega)]
      change frByte m0 st4.data j = _
      rw [hby4 j (by omega), ite_pos' (by omega)]
    · rw [getD_bytesOf _ _ (by omega)]
      change frByte m0 st4.data j = _
      rw [hby4 j (by omega), ite_neg' (by omega)]
      have hget := congrArg (·.getD (j - 32) 0) hst3
      simp only at hget
      rw [stOf, getD_bytesOf _ _ (by omega), add_ofNat_add, show 32 + (j - 32) = j by omega] at hget
      exact hget
    · rw [getD_bytesOf _ _ (by omega)]
      change frByte m0 st4.data j = _
      rw [hby4 j (by omega), ite_pos' (by omega)]
  · -- Memory outside the state and the stack.
    intro p hp
    change ¬(InRange (fsAt m0) 240 p ∨ InRange (stackBelow m0 newStackSize) 528 p) at hp
    rw [inRange_iff g.fs, inRange_iff (by rw [hs528]; omega), hs528] at hp
    rw [hdm, hfr5.same p (by rw [chgF_iff g]; omega), hpro.same p (by rw [frame_iff g]; omega)]
  · -- The registers kept.
    refine ⟨fun r hr => ?_, ?_, fun p hp => ?_⟩
    · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
      · exact hreg (328, .X19) (by simp [slots])
      · exact (Match.reg_atom hm' rfl).trans (hfr5.saved .X20 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr5.saved .X21 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr5.saved .X22 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr5.saved .X23 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr5.saved .X24 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr5.saved .X25 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr5.saved .X26 (by simp))
      · exact (Match.reg_atom hm' rfl).trans (hfr5.saved .X27 (by simp))
      · exact hreg (320, .X28) (by simp [slots])
      · exact hreg (304, .X29) (by simp [slots])
    · apply UInt64.toBitVec_inj.mp
      rw [hm'.sp]
      simp only [Sym.eval, hbF5]
      exact BitVec.sub_add_cancel _ _
    · rw [hdm]
      exact hfr5.kept p hp

/-! ## The end statements -/

/-- The entry state of a call meets `transcript_new`'s precondition. -/
private theorem newPre_of_hyps {iv publicInput : Digest256} {m : MachineData}
    (h : NewHyps iv publicInput m) : NewPre m := by
  have hrc : roundConstsSize = 192 := by
    show rcTable.length = 192
    rw [rcTable_eq]
    decide +kernel
  have hmap {a : BitVec 64} {d : Digest256} (hb : BytesAt m.dmem a (digestBytes d)) :
      Mapped m.dmem a digestSize := fun i hi => by
    rw [hb i (by rw [length_digestBytes]; exact hi)]
    rfl
  obtain ⟨hcall, ⟨hfs, hfsw, hfsS, hfsR⟩, ⟨hivB, hivW, hivS⟩, ⟨hpiB, hpiW, hpiS⟩, -, -⟩ := h
  rw [length_digestBytes] at hivW hivS hpiW hpiS
  rw [hrc] at hfsR
  exact ⟨hcall.stackOk, rcAt_of_callHyps hcall, hfs, hfsw, hmap hivB, hivW, hmap hpiB, hpiW, hfsS,
    hivS, hpiS, hfsR⟩

/-- The entry state of a call, confined to the regions `transcript_new` may touch, is one. -/
private theorem newHyps_confine {iv publicInput : Digest256} {m : MachineData}
    (h : NewHyps iv publicInput m) : NewHyps iv publicInput (confine m (newRegions m)) where
  call := callHyps_confine h.call (by simp) (by simp)
  state := writableBuf_confine h.state (by simp)
  iv := readOnlyBuf_confine h.iv (length_digestBytes iv) (by simp)
  publicInput := readOnlyBuf_confine h.publicInput (length_digestBytes publicInput) (by simp)
  apartIv := h.apartIv
  apartPublicInput := h.apartPublicInput

/-- `transcript_new` returns from an entry state of a call with the state seeded. -/
private theorem new_runs {kNew kKeccakF kMemcpy : Nat} (hNew : Placed New.code kNew)
    (hKeccakF : Placed Common.KeccakF.code kKeccakF) (hMemcpy : Placed Common.Memcpy.code kMemcpy)
    {iv publicInput : Digest256} {m : MachineData} (h : NewHyps iv publicInput m) :
    NewRuns iv publicInput m :=
  returns_of_spec (new_spec hNew (Mem.Memcpy.memcpy_spec hMemcpy) (keccakF_spec hKeccakF))
    (newPre_of_hyps h) fun _ ⟨hbytes, hsame, hsaved⟩ =>
      ⟨⟨_, hbytes iv publicInput h.iv.1 h.publicInput.1,
        bytesAt_bytesOf fun i hi => hsaved.2.2 _ (h.state.1 i hi)⟩, hsame, hsaved⟩

end

/-- **`transcript_new` seeds the state**, from an entry state with every byte outside its regions
unmapped. -/
public theorem new_confined : NewConfined := by
  intro _ kNew kKeccakF kMemcpy hNew hKeccakF hMemcpy iv publicInput initState hyps
  exact ⟨unmapped_confine _ _, new_runs hNew hKeccakF hMemcpy (newHyps_confine hyps)⟩

/-- **`transcript_new` seeds the state**: `new_confined` on the whole memory, by the frame of a
restricted run. -/
public theorem new_correct : NewCorrect := by
  intro _ kNew kKeccakF kMemcpy hNew hKeccakF hMemcpy iv publicInput initState hyps
  exact returns_of_frame (fun _ _ hsub h => stateAt_mono hsub h)
    (new_confined hNew hKeccakF hMemcpy iv publicInput initState hyps).2

end NativeRustcProverArm.Transcript
