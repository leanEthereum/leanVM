module

public import X86.Pilot.NC3Zero
public import X86.Pilot.Block

/-!
# `product::polynomial`'s pool task (`New_call_3`): the item's block

Back from `memset` (52): `block(i, n_tasks, blocks)` (`mstep`, to 58); back from `block`: the first task's head (67)
or the fold's end for an empty block (385) (`bstep`). A read-only word through the item (`rdI`), the sums through
writes missing them (`sums_keep`).
-/

namespace X86.Pilot.NC3Block

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero

@[expose] public section

variable [AllocModel] [XHost]

/-- **A read-only word**: a range data memory at the entry, apart from the stack, the slots and the registry, keeps
its words through the item. -/
theorem rdI {c : Cf} {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {st : MachineState}
    (hI : It c m i d0 st) {a : BitVec 64} {n : Nat} (hmA : Mapped m.dmem a n) (hna : NoWrap a n)
    (hk : Apart a n (T0 m) (KN + 8)) (ho : Apart a n (outS m) (oN m)) (hg : Apart base size a n) {o : Nat}
    (hon : o + 8 ≤ n) : word st.data.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := gp hpre
  have o0 := hpre.oNw
  have bw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at o0 hna bw
  unfold Apart KN at hk
  unfold Apart at ho hg
  unfold oN at ho o0
  have hle : 48 * (i - sOf m) ≤ 48 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by have := hI.lt; omega)
  have ha : ∀ j < 8, (a + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = a.toNat + o + j := fun j hj => by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  have hsome : ∀ j < 8, (m.dmem.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 j)).isSome := fun j hj => by
    rw [← add_ofNat_add]; exact hmA (o + j) (by omega)
  rw [show word st.data.dmem (a + BitVec.ofNat 64 o) = word d0 (a + BitVec.ofNat 64 o) from
    hI.fr.word fun j hj h => ?_]
  · refine hI.dn.frame.word fun j hj h => ?_
    rcases h with h | h | h | h
    · rw [inRange_iff (by omega), ha j hj] at h; omega
    · rw [inRange_iff (by unfold KN; omega_only [h5]), ha j hj] at h; unfold KN at h; omega
    · rw [inRange_iff bw, ha j hj] at h; omega
    · have := hsome j hj; rw [h] at this; exact absurd this (by decide)
  · rcases h with h | h | h
    · rw [inRange_iff (by unfold KN; omega_only [h5]), ha j hj] at h; unfold KN at h; omega
    · rw [inRange_iff bw, ha j hj] at h; omega
    · have := hI.k0 _ (hsome j hj); rw [h] at this; exact absurd this (by decide)

omit [XHost] in
/-- **The sums**, through writes in data memory of the item's head. -/
theorem sums_keep {c : Cf} {m : MachineData} {i n : Nat} {d0 d d' : DataMem} {sp : BitVec 64}
    (hS : Sums c m i n d0 d sp) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ p, X p → d0.get? p ≠ none)
    (hk : Kept d d') : Sums c m i n d0 d' sp :=
  ⟨nb_kept hS.nb hk, hS.al, fun w hw => (hf.word fun j hj h => hX _ h (by
    rw [← add_ofNat_add]; exact hS.nb.fresh (8 * w + j) (by omega))).trans (hS.acc w hw)⟩

/-- **Back from `memset`**: `block(i, n_tasks, blocks)`. -/
theorem mstep {k : Nat} (hp : Placed code k) (hbl : Spec (Labels.label blockL) Block.Pre Block.Post) {c : Cf}
    {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem} {sp : BitVec 64} (st : MachineState)
    (hA : A52 k c m i d0 sp st) : Eventually (stepX) (A58 k c m i d0 sp) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hA.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF0⟩ := mapF hpre hk
  obtain ⟨hmS, hnS0⟩ := mapSA hpre hk
  have hmN := hpre.nMap.of_kept hk
  have hmB := hpre.bMap.of_kept hk
  have hnF : (F m).toNat + 35584 ≤ 2 ^ 64 := hnF0
  have n0 := hpre.nNw
  have b0 := hpre.bNw
  have k0 := hpre.kNw
  have nK := hpre.nK
  have bK := hpre.bK
  have nb := hpre.nb
  unfold NoWrap at n0 b0 k0
  unfold Apart at nK bK nb
  unfold KN at k0 nK bK
  have hl128 : (Env.ofMachine st.data [(F m, 35584), (SA m, 56), (nP m, 8), (bP m, 8)] (fun _ => 0)
      (Host.addrOf (k + 58)).toBitVec).load 0 128 8 = nP m := by
    rw [load_eq (r := 0) rfl hmF (by decide)]; exact hI.fx.c128
  have hl120 : (Env.ofMachine st.data [(F m, 35584), (SA m, 56), (nP m, 8), (bP m, 8)] (fun _ => 0)
      (Host.addrOf (k + 58)).toBitVec).load 0 120 8 = bP m := by
    rw [load_eq (r := 0) rfl hmF (by decide)]; exact hI.fx.c120
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56), (nP m, 8), (bP m, 8)] (fun _ => 0)
    (Host.addrOf (k + 58)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hmF, hnF0⟩, ⟨hmS, hnS0⟩, ⟨hmN, hpre.nNw⟩, ⟨hmB, hpre.bNw⟩] [g1, g2, g3, g4, nK, bK, nb]
  have hm : Match E SM st.data := by match_auto using [SM, fr] [hI.rsp, hI.fx.rbp, hl128, hl120]
  ok_split wM_ok with hc hdi hsi hdx hkp hww hrg
  unfold kp at hkp
  walk_leaves hp wM hwf hA.pc hm [] as st1 hm1 hc1 hpc1
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hX1 : ∀ p, limF m [(0, 24, 32)] p → Lo m p ∧ Cs m p := fun p hp =>
    ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    (reg_of hm1 hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)
  have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 hkp hq
  have hF1 := fx_keep hpre hI.fx hI.k0 hf1 (fun p hp => .inl (hX1 p hp)) hrbp1 (hkp' .rbx (by simp))
    (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm1.df hk1
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 hsp).trans (eval_ptr rfl 24)
  have hnw := rdI hpre hI hpre.nMap hpre.nNw hpre.nK hpre.nO hpre.gN (o := 0) (by decide)
  have hbw := rdI hpre hI hpre.bMap hpre.bNw hpre.bK hpre.bO hpre.gB (o := 0) (by decide)
  rw [BitVec.add_zero] at hnw hbw
  have hrsi : st1.data.regs.get64 .rsi = nV m := by
    rw [reg_of hm1 hsi, show (Sym.load 2 0 8).eval E = E.load 2 0 8 from rfl, load_eq rfl hmN (by decide),
      BitVec.add_zero, hnw]; rfl
  have hrdx : st1.data.regs.get64 .rdx = bV m := by
    rw [reg_of hm1 hdx, show (Sym.load 3 0 8).eval E = E.load 3 0 8 from rfl, load_eq rfl hmB (by decide),
      BitVec.add_zero, hbw]; rfl
  have hrdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 i := by
    rw [reg_of hm1 hdi, show (Sym.load 0 72 8).eval E = E.load 0 72 8 from rfl, load_eq rfl hmF (by decide)]
    exact hI.w72
  have hP : Block.Pre st1.data := by
    refine ⟨by rw [hrdx]; exact hpre.bPos, ?_, ?_⟩
    · rw [hsp1]
      exact (mapped_sub hmF (by unfold NoWrap; exact hnF) (by rw [f_add hpre (by decide)]; omega_only [])
        (by rw [f_add hpre (by decide)]; omega_only [])).of_kept hk1
    · rw [NoWrap, hsp1, f_add hpre (by decide)]; omega_only [hnF]
  refine CallFrame.step (env := E) hF1.cf hpc1 hbl hP (X := fun _ => False)
    (fun d' hq => ⟨fun p _ => by rw [hq.2.2.1], hq.2.2.2⟩) (fun _ _ _ _ h => h)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx2, hd2, -⟩ := hq
  have hf2 : SameOutside st1.data.dmem st2.data.dmem (fun _ => False) := fun p _ => by rw [hd2]
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans (by rw [hd2]; exact Kept.refl _)
  have hf12 := hf1.trans hf2
  refine ⟨hpc2, it_keep hpre hI hf12 (fun q h => h.elim (fun h => .inl (hX1 q h)) False.elim)
      (fun q h _ => h.elim (fun h => limF_av (lo := 72) (hi := 80) (by decide) q h) False.elim)
      (by rw [rsp_back hsp1 hsp2]) (by rw [hcs2 .rbp rfl]; exact hrbp1)
      (by rw [hcs2 .rbx rfl]; exact hkp' .rbx (by simp)) (by rw [hcs2 .r13 rfl]; exact hkp' .r13 (by simp))
      (by rw [hcs2 .r14 rfl]; exact hkp' .r14 (by simp)) (hcf2.df.trans hI.fx.cf.df.symm) hk2,
    (fw_keep hpre hf12 (by decide) fun p hp => hp.elim (fun h => limF_av (lo := 80) (hi := 88) (by decide) p h)
      False.elim).trans hA.w80,
    sums_keep hA.sums hf12 (fun p hp => hp.elim (fun h => stk_some hpre hI.k0 (hX1 p h).1) False.elim) hk2,
    by rw [hax, hrsi, hrdi, hrdx]; rfl, by rw [hdx2, hrsi, hrdi, hrdx]; rfl⟩

/-- **Back from `block`**: the first task's head, or the fold's end for an empty block. -/
theorem bstep {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i : Nat} {d0 : DataMem}
    {sp : BitVec 64} (st : MachineState) (hA : A58 k c m i d0 sp st) :
    Eventually (stepX) (fun st' => T67 k c m i (loN m i) d0 sp 0 8 st' ∨ A385 k c m i d0 sp 0 8 st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hI := hA.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  let E := Env.ofMachine st.data [(F m, 35584), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SB st.data := by match_auto using [SB, fr] [hI.rsp, hI.fx.rbp]
  ok_split wB_ok with f0 r150 kp0 w560 w640 w1440 ww0 f1 r151 rcx1 kp1 w561 w641 w1441 ww1 rg0 rg1
  unfold kp at kp0 kp1
  have hrax := hA.rax
  have hrdx := hA.rdx
  have common : ∀ (st' : MachineState) {S : SState}, Match E S st'.data → frOk S = true →
      S.reg .r15 = some (.lit 0) →
      ([Reg64.rbx, .r12, .r13, .r14].all fun q => S.reg q == some (.reg q)) = true →
      writesWithin S [(0, 56, 72), (0, 144, 152)] = true → S.regions = [35584, 56] →
      loadSym S.mem 0 56 8 = .lit 8 → loadSym S.mem 0 64 8 = .lit 0 → loadSym S.mem 0 144 8 = .reg .rdx →
      It c m i d0 st' ∧ st'.data.regs.get64 .r15 = 0 ∧ fw m st'.data.dmem 56 = 8 ∧ fw m st'.data.dmem 64 = 0 ∧
        fw m st'.data.dmem 80 = sp ∧ fw m st'.data.dmem 144 = hiV m i ∧
        Sums c m i 0 d0 st'.data.dmem sp := by
    intro st' S hm' hf hr15 hkp hww hrg h56 h64 h144
    unfold frOk at hf
    ok_split hf with hsp hbp
    have hf1 := frW hm' hwf hww rfl (by decide)
    have hk1 : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hX1 : ∀ p, limF m [(0, 56, 72), (0, 144, 152)] p → Lo m p ∧ Cs m p := fun p hp =>
      ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) (by decide) p hp⟩
    have hkp' : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm' hkp hq
    have hW : ∀ o, o + 8 ≤ 35584 → fw m st'.data.dmem o = (loadSym S.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 35584) (by rw [hrg]; rfl) rfl ho
    refine ⟨it_keep hpre hI hf1 (fun q h => .inl (hX1 q h))
      (fun q h _ => limF_av (lo := 72) (hi := 80) (by decide) q h) ((reg_of hm' hsp).trans (eval_ptr rfl 32))
      ((reg_of hm' hbp).trans ((eval_ptr rfl 40).trans hI.fx.rbp.symm)) (hkp' .rbx (by simp))
      (hkp' .r13 (by simp)) (hkp' .r14 (by simp)) hm'.df hk1, reg_of hm' hr15,
      by rw [hW 56 (by decide), h56]; rfl, by rw [hW 64 (by decide), h64]; rfl,
      (fw_keep hpre hf1 (by decide) fun p hp => limF_av (lo := 80) (hi := 88) (by decide) p hp).trans hA.w80,
      by rw [hW 144 (by decide), h144]; exact hrdx,
      sums_keep hA.sums hf1 (fun p hp => stk_some hpre hI.k0 (hX1 p hp).1) hk1⟩
  walk_leaves hp wB hwf hA.pc hm []
  · -- An empty block.
    have hes : hiN m i ≤ loN m i := by unfold hiN loN; leaf_nat hc [hrax, hrdx]
    obtain ⟨hI', h15, h56, h64, h80, -, hS⟩ := common st' hm' f0 r150 kp0 ww0 rg0 w560
      w640 w1440
    refine .done _ (.inr ⟨hpc', hI', h15, h56, h64, h80, by rw [Nat.sub_eq_zero_of_le hes]; exact hS,
      .inl ⟨hes, rfl, rfl⟩⟩)
  · -- The first task.
    have hlt : loN m i < hiN m i := by unfold hiN loN; leaf_nat hc [hrax, hrdx]
    obtain ⟨hI', h15, h56, h64, h80, h144, hS⟩ := common st' hm' f1 r151 kp1 ww1 rg1 w561
      w641 w1441
    refine .done _ (.inl ⟨hpc', hI', Nat.le_refl _, hlt, ?_, h15, h56, h64, h80, h144,
      by rw [Nat.sub_self]; exact hS, .inl ⟨rfl, rfl⟩⟩)
    rw [reg_of hm' rcx1, show (Sym.reg .rax).eval E = st.data.regs.get64 .rax from rfl, hrax]
    exact toN _

end

end X86.Pilot.NC3Block
