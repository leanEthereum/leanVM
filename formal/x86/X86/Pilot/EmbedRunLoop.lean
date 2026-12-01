module

public import X86.Pilot.EmbedRunCalls

/-!
# `kernels::embed_run`'s loop: its environment, its head, a turn's output words

The loop's walks see the frame, the output, the pushes and the sixteen tables (`RC`). Its head (`TH`) keeps the
registers, the vector registers (zero, `NIBBLES`, `LOW_BYTES`, eight nibble tables), the transposed words and the
outputs of the turns before. A turn's output bytes, decided against `mNF` (`outOk`), give its words as `mapField` of
the positions' words (`out_words`).
-/

namespace X86.Pilot.EmbedRun

open X86.Sym X86.Code.F.Kernels_embed_run_82bfd8a1 X86.Pilot.VecBytes X86.Pilot.EmbedRunModel X86.Pilot.EmbedRunWalks

@[expose] public section

section
variable [XHostV]

/-- The loop's regions. -/
def RC (m : MachineData) : List (BitVec 64 × Nat) := [(Fb m, 1728), (outA m, 2048), (SA m, 48)] ++ tabR
abbrev EC (m d : MachineData) : Env := Env.ofMachine d (RC m)

/-- At turn `c`'s head. -/
structure TH (k : Nat) (m : MachineData) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 122)
  lt : c < 8
  rsp : rspOf st.data = Fb m + BitVec.ofNat 64 64
  r15 : st.data.regs.get64 .r15 = Fb m + BitVec.ofNat 64 192
  r12 : st.data.regs.get64 .r12 = Fb m + BitVec.ofNat 64 96
  r14 : st.data.regs.get64 .r14 = Fb m + BitVec.ofNat 64 160
  rbx : st.data.regs.get64 .rbx = outA m
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 32
  rax : st.data.regs.get64 .rax = Fb m + BitVec.ofNat 64 688
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 c
  r13 : st.data.regs.get64 .r13 = m.regs.get64 .r13
  vr : ∀ p ∈ vT, ∀ E : Env, st.data.zmms.get512 p.1 = p.2.eval E
  cf : CallFrame m (SA m) (ws m) st.data
  fr : SameOutside m.dmem st.data.dmem (Wr m)
  tr : ∀ n < 512, VecBytes.memByte st.data.dmem (Fb m + BitVec.ofNat 64 (1184 + n)) =
    VecBytes.memByte m.dmem (slice m + BitVec.ofNat 64 (srcB n - 672))
  done : ∀ q < c, ∀ f < 4, ∀ i < 8, word st.data.dmem (outA m + BitVec.ofNat 64 (64 * (4 * q + f) + 8 * i)) =
    mapField (posW m i q) f

theorem rc0 (m : MachineData) : (RC m)[0]? = some (Fb m, 1728) := rfl
theorem rc1 (m : MachineData) : (RC m)[1]? = some (outA m, 2048) := rfl
theorem rc2 (m : MachineData) : (RC m)[2]? = some (SA m, 48) := rfl

theorem rc_tab (m : MachineData) {i : Nat} (hi : i < 16) :
    (RC m)[3 + i]? = some (tabA i, (tabB.getD i []).length) := by
  rw [RC, List.getElem?_append_right (by simp), show 3 + i - [(Fb m, 1728), (outA m, 2048), (SA m, 48)].length = i by
    simp, tabR, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- The loop's environment is well formed. -/
theorem wf_EC {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (Wr m)) : (EC m d).WF := by
  obtain ⟨hsa, ht, hg, hfb, hr8⟩ := geo hpre
  have hl := hpre.kLo
  have hon := hpre.oNw
  have hok := hpre.ok
  unfold NoWrap at hon
  unfold Apart at hok
  obtain ⟨hmF, hnF⟩ := stk hpre hk (b := Fb m) (n := 1728) (by omega) (by omega)
  obtain ⟨hmS, hnS⟩ := stk hpre hk (b := SA m) (n := 48) (by omega) (by omega)
  have htk := (tabs_kept hpre hf).2
  have htab : ∀ e ∈ tabR, e ∈ allTabs := fun e he => List.mem_cons_of_mem _ he
  refine Env.wf_of ((allOf_iff _).mpr fun e he => ?_) (List.pairwise_append.mpr ⟨?_, hpre.tAp.of_cons, ?_⟩)
  · rcases List.mem_append.mp he with he | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨hmF, hnF⟩
      · exact ⟨hpre.oMap.of_kept hk, hpre.oNw⟩
      · exact ⟨hmS, hnS⟩
    · refine ⟨?_, hpre.tNw e (htab e he)⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
      exact Mapped.of_bytesAt (htk i (List.mem_range.mp hi))
  · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> (unfold Apart; dsimp only; omega)
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      unfold Apart
      dsimp only
      omega
  · intro x hx y hy
    obtain ⟨-, hyo, hyt⟩ := hpre.tOut y (htab y hy)
    unfold Apart at hyo hyt ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> dsimp only <;> omega

/-- **The loop's state, matched**: the registers `regs`, the regions, the tables' labels, the alignments and the
tables' bytes. -/
theorem match_base {m : MachineData} (hpre : Pre m) {d : MachineData} (hf : SameOutside m.dmem d.dmem (Wr m))
    {regs : List (Reg64 × Sym)} (hregs : AllOf (fun p => d.regs.get64 p.1 = p.2.eval (EC m d)) regs) :
    Match (EC m d) (baseC regs) d := by
  obtain ⟨hsa, ht, hg, hfb, hr8⟩ := geo hpre
  have htk := (tabs_kept hpre hf).2
  have e1 : tabR.map Prod.snd = (List.range 16).map fun i => (tabB.getD i []).length := by rw [tabR, List.map_map]; rfl
  have e2 : tabB.map List.length = (List.range 16).map fun i => (tabB.getD i []).length := by decide
  have h0 : Match (EC m d) (init sizesC regs labsC) d :=
    match_ofMachine (regionsOk_of _ _ (by rw [sizesC, RC, List.map_append, e1, e2]; rfl)) hregs
      ((allOf_iff _).mpr fun p hp => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
        exact Env.base_eq (rc_tab m (List.mem_range.mp hi))) trivial trivial
  have hal15 := hpre.al15
  have hal16 := hpre.al16
  have h1 := ((h0.withAlign (r := 0) (k := 5) (by align_omega)).withAlign (r := 17) (k := 5)
    (by rw [Env.base_eq (rc_tab m (i := 14) (by decide))]; exact hal15)).withAlign (r := 18) (k := 5)
    (by rw [Env.base_eq (rc_tab m (i := 15) (by decide))]; exact hal16)
  exact Match.withKnownTables h1 tabsL fun p hp => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hi' := List.mem_range.mp hi
    exact ⟨by rw [Env.base_eq (rc_tab m hi')]; exact htk i hi', tab_known i hi'⟩

/-- Turn `c`'s state, matched. -/
theorem match_T {k : Nat} {m : MachineData} (hpre : Pre m) {c : Nat} {st : MachineState} (hH : TH k m c st) :
    Match (EC m st.data) (STn c) st.data :=
  Match.withVRegs vT (match_base hpre hH.fr ⟨hH.rsp.trans (eval_ptr rfl 64).symm, hH.r15.trans (eval_ptr rfl 192).symm,
    hH.r12.trans (eval_ptr rfl 96).symm, hH.r14.trans (eval_ptr rfl 160).symm, hH.rbx.trans (ptr0 rfl).symm,
    hH.rbp.trans (eval_ptr rfl 32).symm, hH.rax.trans (eval_ptr rfl 688).symm, hH.rcx, trivial⟩)
    fun p hp => hH.vr p hp _

/-- The head's registers and vector registers, from a leaf. -/
theorem head_of {m d : MachineData} {S : SState} {d' : MachineData} (hm : Match (EC m d) S d') {c : Nat}
    (h : headOk S c = true) :
    rspOf d' = Fb m + BitVec.ofNat 64 64 ∧ d'.regs.get64 .r15 = Fb m + BitVec.ofNat 64 192 ∧
      d'.regs.get64 .r12 = Fb m + BitVec.ofNat 64 96 ∧ d'.regs.get64 .r14 = Fb m + BitVec.ofNat 64 160 ∧
      d'.regs.get64 .rbx = outA m ∧ d'.regs.get64 .rbp = SA m + BitVec.ofNat 64 32 ∧
      d'.regs.get64 .rax = Fb m + BitVec.ofNat 64 688 ∧ d'.regs.get64 .rcx = BitVec.ofNat 64 c ∧
      d'.regs.get64 .r13 = d.regs.get64 .r13 ∧ (∀ p ∈ vT, ∀ E : Env, d'.zmms.get512 p.1 = p.2.eval E) ∧
      S.regions = sizesC := by
  simp only [headOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hr, h13⟩, hv⟩, hs⟩ := h
  have g : ∀ p ∈ regsT c, d'.regs.get64 p.1 = p.2.eval (EC m d) := fun p hp =>
    hm.regs p.1 p.2 (beq_iff_eq.mp (List.all_eq_true.mp hr p hp))
  refine ⟨(g (.rsp, .ptr 0 64) (by simp [regsT, regsC])).trans (eval_ptr rfl 64),
    (g (.r15, .ptr 0 192) (by simp [regsT, regsC])).trans (eval_ptr rfl 192),
    (g (.r12, .ptr 0 96) (by simp [regsT, regsC])).trans (eval_ptr rfl 96),
    (g (.r14, .ptr 0 160) (by simp [regsT, regsC])).trans (eval_ptr rfl 160),
    (g (.rbx, .ptr 1 0) (by simp [regsT, regsC])).trans (ptr0 rfl),
    (g (.rbp, .ptr 2 32) (by simp [regsT, regsC])).trans (eval_ptr rfl 32),
    (g (.rax, .ptr 0 688) (by simp [regsT, regsC])).trans (eval_ptr rfl 688),
    g (.rcx, .lit c) (by simp [regsT, regsC]), hm.regs .r13 _ h13, fun p hp E => ?_, hs⟩
  have hp' := beq_iff_eq.mp (List.all_eq_true.mp hv p hp)
  obtain ⟨v, hv1, hv2⟩ := Option.bind_eq_some_iff.mp hp'
  rw [hm.vregs p.1 v hv1, (stripLow_eval _ 64 v p.2 hv2).1]
  exact vT_lit p hp _ _

end

/-! ## A turn's output words -/

theorem testBit_byte (n p : Nat) : n.testBit p = (n / 256 ^ (p / 8) % 256).testBit (p % 8) := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp only [Nat.mod_lt _ (show 0 < 8 by decide), decide_true, Bool.true_and]
  rw [show p % 8 + 8 * (p / 8) = p by omega]

section
variable [XHostV]

/-- **A turn's output words**, from its output bytes' bits and the transposed words. -/
theorem out_words {m : MachineData} (hpre : Pre m) {d : DataMem} {E : Env} (hb0 : E.base 0 = Fb m)
    (hmem : E.mem0 = d) (htr : ∀ n < 512, VecBytes.memByte d (Fb m + BitVec.ofNat 64 (1184 + n)) =
      VecBytes.memByte m.dmem (slice m + BitVec.ofNat 64 (srcB n - 672)))
    {d' : DataMem} (hmap : Mapped d' (outA m) 2048) {c : Nat} (hc : c < 8)
    (hbits : ∀ x < 256, ∀ t < 8, (VecBytes.memByte d' (outA m + BitVec.ofNat 64 (256 * c + x))).getLsbD t =
      (mNF c x t).eval E) :
    ∀ f < 4, ∀ i < 8, word d' (outA m + BitVec.ofNat 64 (64 * (4 * c + f) + 8 * i)) = mapField (posW m i c) f := by
  intro f hf i hi
  have hon := hpre.oNw
  have hbn := hpre.bNw
  unfold NoWrap at hon hbn
  apply BitVec.eq_of_getLsbD_eq
  intro p hp
  have hw : Mapped d' (outA m + BitVec.ofNat 64 (64 * (4 * c + f) + 8 * i)) 8 := hmap.shift (by omega)
  rw [word_bit hw hp, ← add_ofNat_add, show 64 * (4 * c + f) + 8 * i + p / 8 = 256 * c + (64 * f + 8 * i + p / 8) by
    omega, hbits _ (by omega) _ (Nat.mod_lt _ (by decide)), mNF_eval E (Nat.mod_lt _ (by decide)), hb0, hmem,
    ← BitVec.testBit_toNat, testBit_byte (mapField _ _).toNat p, mapField_byte _ _ (by omega)]
  have e1 : (64 * f + 8 * i + p / 8) % 8 = p / 8 := by omega
  have e2 : (64 * f + 8 * i + p / 8) % 64 / 8 = i := by omega
  have e3 : (64 * f + 8 * i + p / 8) / 64 = f := by omega
  rw [e1, e2, e3]
  have hpw : Mapped m.dmem (slice m + BitVec.ofNat 64 (64 * i + 8 * c)) 8 := hpre.bMap.shift (by omega)
  have hL : (VecBytes.memByte d (Fb m + BitVec.ofNat 64 (1184 + 64 * c + 8 * i + 2 * f))).toNat =
      lowB (posW m i c) f := by
    rw [show 1184 + 64 * c + 8 * i + 2 * f = 1184 + (64 * c + 8 * i + 2 * f) by omega, htr _ (by omega),
      show srcB (64 * c + 8 * i + 2 * f) - 672 = 64 * i + 8 * c + 2 * f by unfold srcB; omega,
      add_ofNat_add, memByte_word hpw rfl (by omega), lowB, show 8 * (2 * f) = 16 * f by omega, posW]
  have hH : (VecBytes.memByte d (Fb m + BitVec.ofNat 64 (1184 + 64 * c + 8 * i + 2 * f + 1))).toNat =
      highB (posW m i c) f := by
    rw [show 1184 + 64 * c + 8 * i + 2 * f + 1 = 1184 + (64 * c + 8 * i + 2 * f + 1) by omega, htr _ (by omega),
      show srcB (64 * c + 8 * i + 2 * f + 1) - 672 =
      64 * i + 8 * c + (2 * f + 1) by unfold srcB; omega, add_ofNat_add, memByte_word hpw rfl (by omega), highB,
      show 8 * (2 * f + 1) = 16 * f + 8 by omega, posW]
  rw [hL, hH]

end

end

end X86.Pilot.EmbedRun
