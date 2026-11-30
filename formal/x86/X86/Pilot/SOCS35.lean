module

public import X86.Pilot.SOCStepKit
public import X86.Code.F.Merkle_hash_to_scalars

/-!
# `stack_open::commit`: back from `commit_words` to `hash_to_scalars`' return (`S35`)

Walk `w35`: the stack arguments popped, the levels' count and the top level's length tested (both nonzero by
`PDAt`), `hash_to_scalars(frame 64, top level's node)`; its contract, then `A48`: the root's words at frame 64.
Region 1 of the walk is the top level's header from its pointer (`hdr`), inside the levels' block.
-/

namespace X86.Pilot.SOCS35

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Cfg
  X86.Code.F.Stack_open_commit
open X86.Pilot.StackOpenDefs (at')
open X86.Pilot.WhirCommit (Args Blk LevelAt)

@[expose] public section

/-- `hash_to_scalars`' label. -/
def hsL : Label := X86.Code.F.Merkle_hash_to_scalars.sym

section
variable [XHost] [AllocModel]

/-- The machine at `hash_to_scalars`' call. -/
structure C35 (m : MachineData) (st : MachineState) (d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 16
  rdi : reg d .rdi = B m + BitVec.ofNat 64 64
  rsi : reg d .rsi = word st.data.dmem (word st.data.dmem (at' (at' (B m) 96) 32) +
    BitVec.ofNat 64 (24 * (argsOf m).ld + 8))
  kr : ∀ r ∈ [Reg64.rbx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], reg d r = reg st.data r
  cf : CallFrame st.data (B m) (ws m) d
  fr : SameOutside st.data.dmem d.dmem (InRange (B m + BitVec.ofNat 64 16) 8)
  rbp : reg d .rbp = B m + BitVec.ofNat 64 64

theorem ld50 {K : Nat} {m : MachineData} (hpre : Pre K m) : (argsOf m).ld ≤ 50 := by
  have := hpre.lnrt; have := hpre.ln7; show lnOf m - 6 + rtOf m ≤ 50; omega

/-- **The walk to `hash_to_scalars`' call**: the traps refuted. -/
theorem walk35 {K k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre K m) {st : MachineState}
    (a35 : A35 K k m st) {R : MachineState → Prop}
    (cont : ∀ st1, C35 m st st1.data → st1.pc = Labels.label hsL ∧ retOf st1.data = Host.addrOf (k + 48) →
      Eventually stepX R st1) : Eventually stepX R st := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have bd := a35.bd
  obtain ⟨fM, fN, fG⟩ := frame_map hpre bd.cf
  obtain ⟨fM0, -, -⟩ := stackPart hpre (b := B m) (n := 232) (by omega) (by omega)
  have pd := bd.pd
  have hlt := pd.lcap
  have lvB := pd.lvB
  have lv := pd.lv (argsOf m).ld (Nat.le_refl _)
  have ld50 := ld50 hpre
  have lvN := lvB.nw
  unfold NoWrap at lvN
  have hdrN : (word st.data.dmem (at' (at' (B m) 96) 32) + BitVec.ofNat 64 (24 * (argsOf m).ld + 8)).toNat =
      (word st.data.dmem (at' (at' (B m) 96) 32)).toNat + (24 * (argsOf m).ld + 8) := toNat_add_ofNat _ _ (by omega)
  obtain ⟨hM, hN⟩ := part_ok lvB.map lvB.nw (Kept.refl _)
    (b := word st.data.dmem (at' (at' (B m) 96) 32) + BitVec.ofNat 64 (24 * (argsOf m).ld + 8)) (n := 16)
    (by rw [hdrN]; omega) (by rw [hdrN]; omega)
  have aFH : Apart (B m) 232
      (word st.data.dmem (at' (at' (B m) 96) 32) + BitVec.ofNat 64 (24 * (argsOf m).ld + 8)) 16 :=
    apart_new fM0 fN (by decide) (by decide) fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact lvB.fresh _ (by omega)
  let E := Env.ofMachine st.data [(B m, 232),
    (word st.data.dmem (at' (at' (B m) 96) 32) + BitVec.ofNat 64 (24 * (argsOf m).ld + 8), 16)] (fun _ => 0)
    (Host.addrOf (k + 48)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, ⟨hM, hN⟩, trivial⟩ (List.pairwise_pair.mpr aFH)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 8 := a35.rsp
  have hrbp : st.data.regs.get64 .rbp = B m + BitVec.ofNat 64 96 := a35.rbp
  have l128 : E.load 0 128 8 = word st.data.dmem (at' (at' (B m) 96) 32) := by
    rw [load_eq rfl fM (by decide)]; simp only [at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have l136 : E.load 0 136 8 = BitVec.ofNat 64 ((argsOf m).ld + 1) := by
    rw [load_eq rfl fM (by decide), ← pd.nlv]; simp only [at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have l10 : E.load 1 0 8 = word st.data.dmem (word st.data.dmem (at' (at' (B m) 96) 32) +
      BitVec.ofNat 64 (24 * (argsOf m).ld + 8)) := by
    rw [load_eq rfl hM (by decide), add_ofNat_zero]
  have l18 : E.load 1 8 8 = BitVec.ofNat 64 1 := by
    rw [load_eq rfl hM (by decide), BitVec.add_assoc, ← BitVec.ofNat_add, lv.len, Nat.sub_self, Nat.pow_zero]
  have hm : Match E SOCWalks.S35 st.data := by
    match_with using [SOCWalks.S35] [hrsp, hrbp] [hB, h0, h8]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, l128, l136]
    rw [Env.base_eq (b := word st.data.dmem (at' (at' (B m) 96) 32) +
      BitVec.ofNat 64 (24 * (argsOf m).ld + 8)) (n := 16) rfl,
      show (BitVec.ofInt 64 16 : BitVec 64) = BitVec.ofNat 64 16 by decide, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    have e : (BitVec.ofNat 64 ((argsOf m).ld + 1) + BitVec.ofNat 64 ((argsOf m).ld + 1) * 2#64) * 8#64 =
        BitVec.ofNat 64 (24 * (argsOf m).ld + 8 + 16) := by
      rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat, BitVec.ofNat_mul_ofNat]
      congr 1
      omega
    rw [e]
  have c0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 136 8) (.load 0 136 8)) (.lit 0)).eval E = false := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, l136,
      beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  have c1 : (SBool.cmp .eq .W64 (.load 1 8 8) (.lit 0)).eval E = false := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, l18]
    decide
  refine walk_then hp SOCWalks.w35 hwf (by walk_ret) a35.pc hm ⟨fun st' ⟨_, hc, _⟩ =>
    absurd (c0.symm.trans hc.1) (by decide), fun st' ⟨_, hc, _⟩ => absurd (c1.symm.trans hc.1) (by decide),
    fun st1 ⟨hm1, _, hpc1⟩ => cont st1 ?_ hpc1, trivial⟩

  ok_split SOCWalks.w35_2 with kp si di bp sp ra ww rg
  refine ⟨(reg_of hm1 sp).trans (eval_ptr rfl 16), (reg_of hm1 di).trans (eval_ptr rfl 64),
    (reg_of hm1 si).trans l10, fun r hr => reg_of hm1 (keeps_reg kp hr), ?_,
    hm1.sameOutside_range hwf ww (r := 0) (sz := 232) (lo := 16) (hi := 24) rfl (fN.mono (by decide)) (by decide),
    (reg_of hm1 bp).trans (eval_ptr rfl 64)⟩
  have hf1 := hm1.sameOutside_range hwf ww (r := 0) (sz := 232) (lo := 16) (hi := 24) rfl (fN.mono (by decide))
    (by decide)
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  exact (cf_start bd.cf).keep hf1 (fun p hp j hj h => by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨o1, o2⟩ : 176 ≤ p.1 ∧ p.1 ≤ 224 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [eB 16 (by decide)]; omega),
      eB 16 (by decide), toNat_add_ofNat _ _ (by omega), hB] at h
    omega) hm1.df (hm1.kept hwf)

/-- The top level's node: a fresh block of one node. -/
theorem top35 {K k : Nat} {m : MachineData} {st : MachineState} (a35 : A35 K k m st) :
    Blk m.dmem st.data.dmem (word st.data.dmem (word st.data.dmem (at' (at' (B m) 96) 32) +
      BitVec.ofNat 64 (24 * (argsOf m).ld + 8))) 32 := by
  have lb := (a35.bd.pd.lv (argsOf m).ld (Nat.le_refl _)).blk
  rwa [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at lb

/-- **`hash_to_scalars`' precondition at the call.** -/
theorem pre35 {K SX k : Nat} {m : MachineData} (hpre : Pre K m) (hK : SX + 1128 ≤ K) {st : MachineState}
    (a35 : A35 K k m st) {d : MachineData} (c : C35 m st d) : HashScalars.Pre d := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have bd := a35.bd
  have hk1 : Kept st.data.dmem d.dmem := c.cf.kept
  have hsp1 := c.rsp
  have hdi1 : d.regs.get64 .rdi = B m + BitVec.ofNat 64 64 := c.rdi
  have hsi1 : d.regs.get64 .rsi = word st.data.dmem (word st.data.dmem (at' (at' (B m) 96) 32) +
      BitVec.ofNat 64 (24 * (argsOf m).ld + 8)) := c.rsi
  have lb := top35 a35
  have lbN := lb.nw
  unfold NoWrap at lbN
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  obtain ⟨oM0, oN, -⟩ := stackPart hpre (b := B m + BitVec.ofNat 64 64) (n := 32) (by rw [eB 64 (by decide)]; omega)
    (by rw [eB 64 (by decide)]; omega)
  have hz : (rspOf d - BitVec.ofNat 64 64).toNat = (rspOf m).toNat - 224 - 48 := by
    rw [hsp1, toNat_below (by rw [eB 16 (by decide)]; omega), eB 16 (by decide)]; omega
  obtain ⟨zM0, zN, -⟩ := stackPart hpre (b := rspOf d - BitVec.ofNat 64 64) (n := 72) (by rw [hz]; omega)
    (by rw [hz]; omega)
  have zS : ∀ q, InRange (rspOf d - BitVec.ofNat 64 64) 72 q → InRange (Stack K m).1 (Stack K m).2 q :=
    fun q h => stack_in hpre (by rw [hz]; omega) (by rw [hz]; omega) h
  have oS : ∀ q, InRange (B m + BitVec.ofNat 64 64) 32 q → InRange (Stack K m).1 (Stack K m).2 q :=
    fun q h => stack_in hpre (by rw [eB 64 (by decide)]; omega) (by rw [eB 64 (by decide)]; omega) h
  have hP : HashScalars.Pre d := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try unfold HashScalars.outOf
    all_goals try unfold HashScalars.hashOf
    all_goals try unfold HashScalars.zoneOf
    all_goals try rw [hdi1]
    all_goals try rw [hsi1]
    · exact fun i hi => hk1 _ (stk_data hpre bd.cf (oS _ (StackOpenPs.inR hi)))
    · exact oN
    · exact lb.map.of_kept hk1
    · exact lb.nw
    · exact fun i hi => hk1 _ (stk_data hpre bd.cf (zS _ (StackOpenPs.inR hi)))
    · exact zN
    · rw [hsp1, eB 16 (by decide)]; omega
    · exact apart_new oM0 oN (by decide) (by decide) fun i hi => lb.fresh i hi
    · unfold Apart; rw [hz, eB 64 (by decide)]; omega
    · exact (apart_new zM0 zN (by decide) (by decide) fun i hi => lb.fresh i hi).symm

  exact hP

/-- **Back from `hash_to_scalars`**: `A48`. -/
theorem post35 {K SX k : Nat} {m : MachineData} (hpre : Pre K m) (hK : SX + 1128 ≤ K) {st : MachineState}
    (a35 : A35 K k m st) {st1 : MachineState} (c : C35 m st st1.data) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + 48)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hq : HashScalars.Post st1.data st2.data) (hcf2 : CallFrame st.data (B m) (ws m) st2.data)
    (hcs2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) : A48 K k m st2 := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have bd := a35.bd
  have hk1 : Kept st.data.dmem st1.data.dmem := c.cf.kept
  have hf1 := c.fr
  have hsp1 := c.rsp
  have hdi1 : st1.data.regs.get64 .rdi = B m + BitVec.ofNat 64 64 := c.rdi
  have hsi1 : st1.data.regs.get64 .rsi = word st.data.dmem (word st.data.dmem (at' (at' (B m) 96) 32) +
      BitVec.ofNat 64 (24 * (argsOf m).ld + 8)) := c.rsi
  have lb := top35 a35
  have lv := bd.pd.lv (argsOf m).ld (Nat.le_refl _)
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  have hz : (rspOf st1.data - BitVec.ofNat 64 64).toNat = (rspOf m).toNat - 224 - 48 := by
    rw [hsp1, toNat_below (by rw [eB 16 (by decide)]; omega), eB 16 (by decide)]; omega
  obtain ⟨hw, hfr, hsv⟩ := hq
  unfold HashScalars.outOf HashScalars.hashOf at hw
  unfold HashScalars.outOf HashScalars.zoneOf at hfr
  rw [hdi1] at hw hfr
  rw [hsi1] at hw
  have fX := hf1.trans hfr
  have hX : ∀ q, (InRange (B m + BitVec.ofNat 64 16) 8 q ∨ InRange (B m + BitVec.ofNat 64 64) 32 q ∨
      InRange (rspOf st1.data - BitVec.ofNat 64 64) 64 q) → InRange (Stack K m).1 (stack + 224 + K) q ∧
      ¬InRange (at' (B m) 32) 8 q ∧ ¬InRange (at' (B m) 96) 64 q := by
    have e32 := eB 32 (by decide)
    have e96 := eB 96 (by decide)
    intro q h
    rcases h with h | h | h
    · have e16 := eB 16 (by decide)
      rw [inRange_iff (by rw [e16]; omega), e16] at h
      refine ⟨stack_wr hpre (b := q) (n := 1) (by omega) (by omega) (inR0 (by decide)), ?_, ?_⟩ <;>
        rw [at', inRange_iff (by omega)] <;> omega
    · rw [inRange_iff (by rw [eB 64 (by decide)]; omega), eB 64 (by decide)] at h
      refine ⟨stack_wr hpre (b := q) (n := 1) (by omega) (by omega) (inR0 (by decide)), ?_, ?_⟩ <;>
        rw [at', inRange_iff (by omega)] <;> omega
    · rw [inRange_iff (by rw [hz]; omega), hz] at h
      refine ⟨stack_wr hpre (b := q) (n := 1) (by omega) (by omega) (inR0 (by decide)), ?_, ?_⟩ <;>
        rw [at', inRange_iff (by omega)] <;> omega
  have sw : ∀ {q}, InRange (Stack K m).1 (stack + 224 + K) q → InRange (Stack K m).1 (Stack K m).2 q := fun h => by
    unfold InRange at h ⊢; rw [hS2]; omega
  have hlv : ∀ q, live st2.data.dmem q = live st.data.dmem q :=
    live_eq fX fun i hi h => stk_notG hpre (sw (hX _ h).1) (StackOpenPs.inR hi)
  have hk2 : Kept st.data.dmem st2.data.dmem := fun q h => hsv.2.1 q (hk1 q h)
  have kr : ∀ r ∈ [Reg64.rbx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], calleeSaved r = true →
      reg st2.data r = reg st.data r := fun r hr hc => (hcs2 r hc).trans (c.kr r hr)
  have bd2 := Body.keep hpre bd (cf_back bd.cf hcf2) fX (fun q h => .inl (hX q h)) (fun q _ => hlv q) hk2
    (kr .r12 (by simp) rfl) (kr .r14 (by simp) rfl) (kr .r15 (by simp) rfl) (kr .rbx (by simp) rfl)
  obtain ⟨m16, n16, -⟩ := stackPart hpre (b := B m + BitVec.ofNat 64 16) (n := 8)
    (by rw [eB 16 (by decide)]; omega) (by rw [eB 16 (by decide)]; omega)
  have aHB : Apart (B m + BitVec.ofNat 64 16) 8 (word st.data.dmem (word st.data.dmem (at' (at' (B m) 96) 32) +
      BitVec.ofNat 64 (24 * (argsOf m).ld + 8))) 32 :=
    apart_new m16 n16 (by decide) (by decide) fun i hi => lb.fresh i hi
  refine ⟨hpc2, by rw [hsp2, hsp1, BitVec.add_assoc, BitVec.ofNat_add_ofNat], bd2,
    (kr .r13 (by simp) rfl).trans a35.r13, fun q hq => (fX q fun h => (hpre.psR q hq).2.1 (sw (hX q h).1)).trans
      (a35.psE q hq), fun t ht => ?_,
    SOCS0.Reg0.keep a35.r0 fX (fun q h => stk_data hpre bd.cf (sw (hX q h).1)) hk2 hlv,
    (hcs2 .rbp rfl).trans c.rbp⟩
  have e : at' (B m) (64 + 8 * t) = B m + BitVec.ofNat 64 64 + BitVec.ofNat 64 (8 * t) := by
    simp only [at', BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rw [e, hw t ht, hf1.word fun j hj h => not_inRange_of_apart aHB.symm lb.nw n16 (i := 8 * t + j) (by omega)
    (by rwa [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at h)]
  have hn := lv.nodes 0 (by rw [Nat.sub_self, Nat.pow_zero]; decide) t ht
  rw [show 32 * 0 + 8 * t = 8 * t by omega] at hn
  rw [hn]
  unfold rootM rootOf
  rw [getD_range_map _ ht]

/-- **Back from `commit_words` to `hash_to_scalars`' return.** -/
theorem s35 {K SX k : Nat} (hp : Placed code k) (hK : SX + 1128 ≤ K)
    (hhs : Spec (Labels.label hsL) HashScalars.Pre HashScalars.Post) : S35 K k := by
  intro m hpre st a35
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  refine walk35 hp hpre a35 fun st1 c hpc1 => ?_
  have hz : (rspOf st1.data - BitVec.ofNat 64 64).toNat = (rspOf m).toNat - 224 - 48 := by
    rw [c.rsp, toNat_below (by rw [eB 16 (by decide)]; omega), eB 16 (by decide)]; omega
  refine CallFrame.step (env := Env.ofMachine st1.data [] (fun _ => 0) 0) c.cf hpc1 hhs (pre35 hpre hK a35 c)
    (fun _ hq => ⟨hq.2.1, hq.2.2⟩) ?_ fun st2 hpc2 hsp2 hq hcf2 hcs2 =>
      .done _ (post35 hpre hK a35 c hpc2 hsp2 hq hcf2 hcs2)
  intro p hp j hj h
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨o1, o2⟩ : 176 ≤ p.1 ∧ p.1 ≤ 224 := by
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  unfold HashScalars.outOf HashScalars.zoneOf at h
  rw [show st1.data.regs.get64 .rdi = B m + BitVec.ofNat 64 64 from c.rdi, BitVec.add_assoc, ← BitVec.ofNat_add] at h
  rcases h with h | h
  · rw [inRange_iff (by rw [eB 64 (by decide)]; omega), eB 64 (by decide), toNat_add_ofNat _ _ (by omega), hB] at h
    omega
  · rw [inRange_iff (by rw [hz]; omega), hz, toNat_add_ofNat _ _ (by omega), hB] at h
    omega

end

end

end X86.Pilot.SOCS35
