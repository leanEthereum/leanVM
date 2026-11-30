module

public import X86.Pilot.ConstraintsProveKit3
public import X86.Pilot.ConstraintsProveRoundHead
import all X86.Pilot.ConstraintsProveWalksD
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: a block's sums combined (`CombineOk`)

Walk `w366`: block `b`'s triple (region 1, 48 bytes at RCX) XORed into the six partial sums, copied to frame 336..416
and 520..568 (below the saves, missing the frame bytes the rounds read), RCX moved on by 48; to 366 while RCX misses
the buffer's end in RAX, else to 406. The buffer is kept, so its triples' XOR is the same (`trips_keep`).
-/

namespace X86.Pilot.ConstraintsProveCombine

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveWalksD X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveInit (addB at_at)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.StackOpenDefs (at' PsBytes)

@[expose] public section

/-- The walk's writes in region 0. -/
def limC : List (Nat × Nat × Nat) := [(0, 352, 448), (0, 552, 600)]

theorem limC_avoid : avoidP limC = true := by decide

theorem trips_succ (d : DataMem) (buf : BitVec 64) (b : Nat) :
    trips d buf (b + 1) = ((trips d buf b).1 ^^^ word128 d (at' buf (48 * b)),
      (trips d buf b).2.1 ^^^ word128 d (at' buf (48 * b + 16)),
      (trips d buf b).2.2 ^^^ word128 d (at' buf (48 * b + 32))) := by
  simp only [trips, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The triples' XOR, with the buffer kept. -/
theorem trips_keep {d d' : DataMem} {buf : BitVec 64} {n : Nat} (hnw : NoWrap buf (48 * n))
    (hk : KeepB d d' (buf, 48 * n)) (b : Nat) (hb : b ≤ n) : trips d' buf b = trips d buf b := by
  have w : ∀ o, o + 16 ≤ 48 * n → word128 d' (at' buf o) = word128 d (at' buf o) := fun o ho =>
    keepB_word128 (r := (buf, 48 * n)) hnw hk ho
  induction b with
  | zero => simp only [trips, List.range_zero, List.foldl_nil]
  | succ b ih =>
    rw [trips_succ, trips_succ, ih (by omega), w _ (by omega), w _ (by omega), w _ (by omega)]

/-- Two pointers into a block not ending past `2^64`, compared. -/
theorem eq_le {x y : Nat} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  by_cases hy' : y = 2 ^ 64
  · subst hy'
    rw [Nat.mod_self]
    by_cases hx' : x = 2 ^ 64
    · subst hx'; simp
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem lo_xw (a : V) (d : DataMem) (p : BitVec 64) :
    FieldPowers.lo (a ^^^ word128 d p) = word d p ^^^ FieldPowers.lo a := by
  simp only [FieldPowers.lo, BitVec.extractLsb'_xor, word128, BitVec.extractLsb'_append64_lo]
  exact BitVec.xor_comm _ _

theorem hi_xw (a : V) (d : DataMem) (p : BitVec 64) (o : Nat) :
    FieldPowers.hi (a ^^^ word128 d (at' p o)) = word d (at' p (o + 8)) ^^^ FieldPowers.hi a := by
  simp only [FieldPowers.hi, BitVec.extractLsb'_xor, word128, BitVec.extractLsb'_append64_hi]
  rw [show at' p o + BitVec.ofNat 64 8 = at' p (o + 8) from at_at p o 8]
  exact BitVec.xor_comm _ _

theorem at_nat (a : BitVec 64) (o : Nat) : at' a o = BitVec.ofNat 64 (a.toNat + o) := by
  apply BitVec.eq_of_toNat_eq
  simp only [at', BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]

theorem xorB (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by
  simp only [BinOp.apply, low_W64, ext_W64]

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **A block's sums combined** (366 to 366 or 406). -/
theorem combineOk {k : Nat} : CombineOk k K Kc D := by
  intro hp _ m hpre tp j s t buf b st h
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  have hbl := h.bl
  have hH := h.bufH
  have hbm : (buf, 48 * blocksOf (mOf m j)) ∈ (buf, 48 * blocksOf (mOf m j)) :: blks m st.data.dmem tp :=
    List.mem_cons_self
  have hmB := hH.map _ hbm
  have hPn := hmB.2
  unfold NoWrap at hPn
  have eB : (at' buf (48 * b)).toNat = buf.toNat + 48 * b := toNat_add_ofNat _ _ (by simp only at hPn; omega)
  obtain ⟨mB, nB⟩ := part_ok (b := at' buf (48 * b)) (n := 48) hmB.1 hmB.2 (Kept.refl _) (by simp only; omega)
    (by simp only at hPn ⊢; omega)
  have hS : Apart buf (48 * blocksOf (mOf m j)) (W K m) (stack + K + 8) :=
    blk_wr hH hbm (w := Stack K m) (by simp [wrL]) (by simp only; omega) (by show stack + K + 8 ≠ 0; omega)
  have aB : Apart (R0 m) 832 (at' buf (48 * b)) 48 := by
    unfold Apart at hS ⊢; rw [eB]; simp only at hPn; omega
  let E := Env.ofMachine st.data [(R0 m, 832), (at' buf (48 * b), 48)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨mB, nB⟩, trivial⟩
    (List.Pairwise.cons (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact aB)
      (List.pairwise_singleton _ _))
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_32 m).symm
  have hr8 : st.data.regs.get64 .r8 = R0 m + BitVec.ofNat 64 400 := h.r8.trans (r0_add m 368).symm
  have hm : Match E S366 st.data := by
    have h0 : Match E (init [832, 48] [(.r8, .ptr 0 400), (.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr8.trans (eval_ptr rfl 400).symm, hrsp.trans (eval_ptr rfl 32).symm,
        trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
    · rw [Env.base_eq (b := at' buf (48 * b)) (n := 48) rfl]
      exact h.rcx.trans (BitVec.add_zero _).symm
  have hr0 : [(R0 m, 832), (at' buf (48 * b), 48)][0]? = some (R0 m, 832) := rfl
  have ldB : ∀ o, o + 8 ≤ 48 → E.load 1 o 8 = word st.data.dmem (at' buf (48 * b + o)) := fun o ho =>
    (load_eq (m := st.data) (r := 1) (off := o) (vars := fun _ => 0) (ret := 0) rfl mB ho).trans
      (by rw [← at_at])
  ok_split w366_ok with kp rbxf rcxf rdxf rsif sp _r8f _r9f r13f r14f r15f _l1 _l2 _l3 _l4 _l5 _l6 _l7 _l8 _l9 _l10
    _l11 _l12 _l13 _l14 _l15 _l16 _l17 _l18 ww rg
  have hkp : ∀ q ∈ [Reg64.rax, .rdi, .rbp, .r10, .r11, .r12], ∀ d1, Match E w366.S0 d1 →
      d1.regs.get64 q = st.data.regs.get64 q := fun q hq d1 hm1 =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp q hq))
  have hacc := h.acc
  simp only [List.cons.injEq, and_true] at hacc
  obtain ⟨a14, abx, a15, a13, asi, adx⟩ := hacc
  have h8 : ∀ i, 8 < (fun _ : Nat => 2 ^ (nOf m - j)) i → 8 ∣ (fun _ : Nat => 2 ^ (nOf m - j)) i :=
    fun _ hr => pow_dvd8 hr
  -- What both leaves share.
  have common : ∀ d1 : MachineData, Match E w366.S0 d1 →
      (∀ pc, Body K m ⟨d1, pc⟩) ∧
      WordsAt d1.dmem (G m) (wsN m tp ++ wsR m (mOf m j) ++ eW 16 736 (accOf m j s t).1.1 ++
        eW 296 304 (accOf m j s t).1.2 ++ eW 40 32 (accOf m j s t).2.2 ++ eW 96 128 s.claim) ∧
      InRounds K m tp d1.dmem (tabsMsg m j s t) (fun i => if i ≤ t then mOf m j else nOf m - j)
        (fun _ => 2 ^ (nOf m - j)) s.eqr s.chi ∧
      Heap K m d1.dmem ((buf, 48 * blocksOf (mOf m j)) :: blks m d1.dmem tp) ∧
      (∀ c, c ≤ blocksOf (mOf m j) → trips d1.dmem buf c = trips st.data.dmem buf c) ∧
      psAt m d1.dmem = psAt m st.data.dmem ∧ WordsAt d1.dmem (G m) (wsM m tp j s t) ∧
      (word d1.dmem (fa m 80) = BitVec.allOnes 64 ↔ (s.tabs.getD t tab0).state = none) := by
    intro d1 hm1
    have hf1 : SameOutside st.data.dmem d1.dmem (Xof m limC) := frR hm1 hwf ww hr0 (by decide)
    have hX : ∀ q, Xof m limC q → Lo K m q ∧ ¬InP m q := fun q hq => lo_avoid hpre limC_avoid hq
    have hL : ∀ q, Xof m limC q → Lo K m q := fun q hq => (hX q hq).1
    have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
    have hsp1 : rspOf d1 = G m := (hm1.regs .rsp _ sp).trans ((eval_ptr hr0 32).trans (r0_32 m))
    have hrd := inRounds_walk hpre h.rd h8 limC_avoid hf1 hk1 hB.psSt
    have hfw : FrameKept m st.data.dmem d1.dmem := fun o ho => prot_word hpre hf1 (fun q h => (hX q h).2) ho
    have hT := blk_keep hpre h.rd.hp hf1 hL (r := (tp, 72 * nA m)) (by simp [blks])
    have hH1 := heap_lo hpre hH hf1 hL hk1 hB.psSt
    rw [← blks_keep h.rd.hp hT hfw] at hH1
    refine ⟨fun pc => body_lo hpre hB hf1 hL hk1 hm1.df hsp1 ((hkp .rbp (by simp) d1 hm1).trans hB.rbp),
      wordsAt_miss hpre h.ws hf1 (os := [160, 624, 24, 64, 88, 120, 192, 272, 632, 664, 672, 680, 16, 736, 296, 304,
        40, 32, 96, 128]) rfl (by decide), hrd, hH1,
      trips_keep hmB.2 (blk_keep hpre hH hf1 hL hbm), StackOpenPs.psOf_congr fun q hq => hf1 q fun hx =>
        hB.psSt q hq (hL q hx), wordsAt_miss hpre h.wm hf1 (os := [656, 288, 144, 136, 112, 104, 648]) rfl
        (by decide), ?_⟩
    rw [show word d1.dmem (fa m 80) = word st.data.dmem (fa m 80) from
      word_congr fun _ hi => hf1 _ (miss_word hpre (o := 80) (by decide) (by decide) hi)]
    exact h.first
  have hrcx : BinOp.apply .add .W64 (BitVec.ofNat 64 48) (reg st.data .rcx) = at' buf (48 * (b + 1)) := by
    rw [h.rcx, addB, at', at', BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (buf + BitVec.ofNat 64 ·) (by omega)
  have hcmp : CmpOp.apply .eq .W64 (at' buf (48 * (b + 1))) (reg st.data .rax) =
      decide (b + 1 = blocksOf (mOf m j)) := by
    rw [h.rax, at_nat, at_nat, eq_le (by omega) (by omega) (by simp only at hPn; omega)]
    simp only [Nat.add_left_cancel_iff, decide_eq_decide]
    omega
  have ent : ∀ d1 : MachineData, ∀ q o o', o' = 48 * b + o → o + 8 ≤ 48 →
      d1.regs.get64 q = (Sym.bin .xor .W64 (.load 1 o 8) (.reg q)).eval E →
      reg d1 q = word st.data.dmem (at' buf o') ^^^ reg st.data q := fun d1 q o o' ho ho8 hq => by
    subst ho
    refine hq.trans ?_
    show BinOp.apply .xor .W64 (E.load 1 o 8) (st.data.regs.get64 q) = _
    rw [xorB, ldB o ho8]
  have hacc1 : ∀ d1 : MachineData, Match E w366.S0 d1 →
      (∀ c, c ≤ blocksOf (mOf m j) → trips d1.dmem buf c = trips st.data.dmem buf c) →
      [reg d1 .r14, reg d1 .rbx, reg d1 .r15, reg d1 .r13, reg d1 .rsi, reg d1 .rdx] =
        [FieldPowers.lo (trips d1.dmem buf (b + 1)).1, FieldPowers.hi (trips d1.dmem buf (b + 1)).1,
          FieldPowers.lo (trips d1.dmem buf (b + 1)).2.1, FieldPowers.hi (trips d1.dmem buf (b + 1)).2.1,
          FieldPowers.lo (trips d1.dmem buf (b + 1)).2.2, FieldPowers.hi (trips d1.dmem buf (b + 1)).2.2] := by
    intro d1 hm1 htr
    rw [htr (b + 1) (by omega), trips_succ, lo_xw, hi_xw, lo_xw, hi_xw, lo_xw, hi_xw, ← a14, ← abx, ← a15, ← a13,
      ← asi, ← adx]
    simp only [List.cons.injEq, and_true]
    exact ⟨ent d1 .r14 0 _ (by omega) (by decide) (hm1.regs .r14 _ r14f),
      ent d1 .rbx 8 _ (by omega) (by decide) (hm1.regs .rbx _ rbxf),
      ent d1 .r15 16 _ (by omega) (by decide) (hm1.regs .r15 _ r15f),
      ent d1 .r13 24 _ (by omega) (by decide) (hm1.regs .r13 _ r13f),
      ent d1 .rsi 32 _ (by omega) (by decide) (hm1.regs .rsi _ rsif),
      ent d1 .rdx 40 _ (by omega) (by decide) (hm1.regs .rdx _ rdxf)⟩
  refine walk_then hp w366 hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · simp only [Stop.Ok] at hpc1
    obtain ⟨b1, ws1, rd1, hH1, htr, hps, wm1, fi1⟩ := common d1 hm1
    have hc : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 48) (reg st.data .rcx))
        (reg st.data .rax))) = true := hc1.1
    rw [hrcx, hcmp] at hc
    have h2 : b + 1 < blocksOf (mOf m j) := by simp at hc; omega
    refine .done _ (.inl ⟨hpc1, b1 pc1, h.lt, h.tl, h2, h.joins, (hm1.regs .rcx _ rcxf).trans hrcx,
      (hkp .rax (by simp) d1 hm1).trans h.rax, (hkp .rdi (by simp) d1 hm1).trans h.rdi,
      (hm1.regs .r8 _ _r8f).trans ((eval_ptr hr0 400).trans (r0_add m 368)),
      (hkp .r12 (by simp) d1 hm1).trans h.r12, hacc1 d1 hm1 htr, ?_, ws1, rd1, hH1, by rw [hps]; exact h.cont,
      wm1, fi1⟩)
    rw [htr _ (Nat.le_refl _)]
    exact h.sums
  · simp only [Stop.Ok] at hpc1
    obtain ⟨b1, ws1, rd1, hH1, htr, hps, wm1, fi1⟩ := common d1 hm1
    have hc : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 48) (reg st.data .rcx))
        (reg st.data .rax))) = false := hc1.1
    rw [hrcx, hcmp] at hc
    have h2 : b + 1 = blocksOf (mOf m j) := by simp at hc; omega
    have hac := hacc1 d1 hm1 htr
    rw [htr _ (by omega), h2, h.sums] at hac
    have hdi : reg d1 .rdi = buf := (hkp .rdi (by simp) d1 hm1).trans h.rdi
    refine .done _ (.inr ⟨hpc1, b1 pc1, h.lt, h.tl, h.joins, (hkp .r12 (by simp) d1 hm1).trans h.r12, hac, ws1,
      fun _ => by rw [hdi]; exact hH1, rd1, by rw [hps]; exact h.cont, wm1, fi1⟩)

end

end

end X86.Pilot.ConstraintsProveCombine
