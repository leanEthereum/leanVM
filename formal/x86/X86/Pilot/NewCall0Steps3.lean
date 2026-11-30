module

public import X86.Pilot.NewCall0Steps2
import all X86.Pilot.NewCall0Walks
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): the store

From a turn's store (1628), its words moved to output slot `i` (`wJ`), then the next head or the return (`jstep`), the
invariant by `NewCall0Steps2.inv_store`.
-/

namespace X86.Pilot.NewCall0Steps3

open X86.Sym X86.Cfg X86.Code.F.New_call X86.Pilot.NewCall0Walks X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1
open X86.Pilot.NewCall0Steps2 X86.Alloc X86.AllocModel

@[expose] public section

theorem ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- `out[i]`'s address, as the binary computes it. -/
theorem oA_val (x y : BitVec 64) :
    BinOp.apply .add .W64 x (BinOp.apply .shl .W64 (BinOp.apply .add .W64 y (BinOp.apply .mul .W64 y
      (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = x + BitVec.ofNat 64 (48 * y.toNat) := by
  have hs : shiftCount Width.W64 (BitVec.ofNat 64 4) = 4 := rfl
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Width.bits,
    Nat.shiftLeft_eq, hs, Nat.reducePow]
  omega

theorem inc_val (n : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]

variable [AllocModel] [XHost]

/-- **The store of `out[i]`**: the next head, or the return. -/
theorem jstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {RV : SlotV} {BL : SlotB} {i : Nat}
    {d0 : DataMem} (hlo : sOf m ≤ i) (hhi : i < eOf m) (hD0 : Done m RV BL d0 i)
    (hF0 : SameOutside m.dmem d0 (XT m i)) (hK0 : Kept m.dmem d0)
    (hL0 : ∀ q, (m.dmem.get? q).isSome → live d0 q = live m.dmem q) (st : MachineState)
    (hA : AtJ k m RV BL i d0 st) :
    Eventually (stepX) (fun st' => At42 k m RV BL (i + 1) st' ∨ Ret RV BL m st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6⟩ := geo hpre
  obtain ⟨o0, k0, b0, oK, oG⟩ := nums hpre
  have hK : KS = 65536 := rfl
  have eT := out_nat hpre hlo hhi
  have hr := (rspOf m).isLt
  have hkm := hA.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  have hmO : Mapped st.data.dmem (outE m i) 48 :=
    (mapped_sub hpre.oMap hpre.oNw (b := outE m i) (n' := 48) (by omega_only [eT])
      (by omega_only [eT, hlo, hhi])).of_kept hkm
  have hnO : NoWrap (outE m i) 48 := by unfold NoWrap; omega_only [o0, eT, hlo, hhi]
  have aRO : Apart (R m) 3392 (outE m i) 48 := by
    unfold Apart
    omega_only [oK, eT, g0, g2, g3, hK, hlo, hhi, g6]
  have aGO : Apart base size (outE m i) 48 := by
    unfold Apart
    omega_only [oG, eT, hlo, hhi]
  have hlvS : ∀ st1 : MachineState, SameOutside st.data.dmem st1.data.dmem (InRange (outE m i) 48) →
      ∀ q, (m.dmem.get? q).isSome → live st1.data.dmem q = live m.dmem q := fun st1 hf q hq => by
    rw [congrFun (AllocModel.live_congr fun _ hj => hf _ (not_inRange_of_apart aGO AllocModel.base_nw hnO hj)) q,
      hA.lv q (hK0 q hq), hL0 q hq]
  let E := Env.ofMachine st.data [(R m, 3392), (outE m i, 48)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmR, hnR⟩, ⟨hmO, hnO⟩, trivial⟩ (List.pairwise_pair.mpr aRO)
  have hld : ∀ o, o + 8 ≤ 3392 → E.load 0 o 8 = fwd m st.data.dmem o := fun o ho => load_eq (r := 0) rfl hmR ho
  have he64 : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hm : Match E SJ st.data := by
    have h0 : Match E (init [3392, 48] [(.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.r12.trans (eval_ptr rfl 1232).symm,
        hA.r13.trans (eval_ptr rfl 1247).symm, hA.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias
      ?_
    rw [Env.base_eq (b := outE m i) (n := 48) rfl]
    show BinOp.apply .add .W64 (E.load 0 1152 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (E.load 0 1176 8)
      (BinOp.apply .mul .W64 (E.load 0 1176 8) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = _
    rw [hld 1152 (by decide), hA.cst.c1152, hld 1176 (by decide), hA.c1176, oA_val,
      ofNat_toNat_lt (by omega_only [hhi, he64]), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  have l1176 : E.load 0 1176 8 = BitVec.ofNat 64 i := (hld 1176 (by decide)).trans hA.c1176
  have l1168 : E.load 0 1168 8 = BitVec.ofNat 64 (m.regs.get64 .rdx).toNat :=
    (hld 1168 (by decide)).trans (hA.cst.c1168.trans (toN _))
  have hhi' : i < (m.regs.get64 .rdx).toNat := hhi
  have hr64 : (m.regs.get64 .rdx).toNat < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  ok_split wJ_ok with skp ssi ssp s12 s13 s15 sm0 sm8 sm16 sm24 sm32 sm40 sww srg x1sp xm0 xm8 xm16 xm24 xm32 xm40
    x1ww x1rg
  have after : ∀ st1 : MachineState, Match E wJ.S0 st1.data ∨ Match E wJ.S1 st1.data →
      Done m RV BL st1.data.dmem (i + 1) ∧ SameOutside m.dmem st1.data.dmem (XT m (i + 1)) ∧
        SameOutside st.data.dmem st1.data.dmem (InRange (outE m i) 48) ∧ Kept st.data.dmem st1.data.dmem := by
    intro st1 hm1
    have hf : SameOutside st.data.dmem st1.data.dmem (InRange (outE m i) 48) := by
      rcases hm1 with hm1 | hm1
      · exact (hm1.sameOutside_range hwf sww (r := 1) (sz := 48) (lo := 0) (hi := 48) rfl hnO (by decide)).mono
          fun q h => by rwa [BitVec.add_zero] at h
      · exact (hm1.sameOutside_range hwf x1ww (r := 1) (sz := 48) (lo := 0) (hi := 48) rfl hnO (by decide)).mono
          fun q h => by rwa [BitVec.add_zero] at h
    have hk2 : Kept st.data.dmem st1.data.dmem := by
      rcases hm1 with hm1 | hm1
      · exact hm1.kept hwf
      · exact hm1.kept hwf
    -- The six words: the same writes in both leaves.
    have hw1 : ∀ o, o + 8 ≤ 48 → ∀ S : SState, Match E S st1.data → S.regions = [3392, 48] →
        word st1.data.dmem (outE m i + BitVec.ofNat 64 o) = (loadSym S.mem 1 o 8).eval E :=
      fun o ho S hmS hrg => hmS.word hwf (r := 1) (o := o) (sz := 48) (by rw [hrg]; rfl) rfl ho
    have hws : slotWs m st1.data.dmem i = resWs st.data := by
      simp only [slotWs, resWs, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        List.cons_append]
      rw [show 8 * 0 = 0 from rfl]
      rcases hm1 with hm1 | hm1
      · rw [hw1 0 (by decide) _ hm1 srg, hw1 (8 * 1) (by decide) _ hm1 srg, hw1 (8 * 2) (by decide) _ hm1 srg,
          hw1 (8 * 3) (by decide) _ hm1 srg, hw1 (8 * 4) (by decide) _ hm1 srg, hw1 (8 * 5) (by decide) _ hm1 srg,
          sm0, sm8, sm16, sm24, sm32, sm40]
        rfl
      · rw [hw1 0 (by decide) _ hm1 x1rg, hw1 (8 * 1) (by decide) _ hm1 x1rg, hw1 (8 * 2) (by decide) _ hm1 x1rg,
          hw1 (8 * 3) (by decide) _ hm1 x1rg, hw1 (8 * 4) (by decide) _ hm1 x1rg, hw1 (8 * 5) (by decide) _ hm1 x1rg,
          xm0, xm8, xm16, xm24, xm32, xm40]
        rfl
    obtain ⟨hD, hF⟩ := inv_store hpre hlo hhi hD0 hF0 hK0 hA.fr hA.kp hA.lv hA.val hA.blk hf hk2 hws
    exact ⟨hD, hF, hf, hk2⟩
  -- The frame's words: not the slot's.
  have fwK : ∀ (st1 : MachineState), SameOutside st.data.dmem st1.data.dmem (InRange (outE m i) 48) →
      ∀ o, o + 8 ≤ 3392 → fwd m st1.data.dmem o = fwd m st.data.dmem o := fun st1 hf o ho => by
    have e := r_off hpre (o := o) (by omega_only [ho])
    refine keepW hf (by rw [e]; omega_only [g0, g6, hr, ho]) fun p hp => ?_
    rw [inRange_iff hnO] at hp
    rw [e]
    unfold Apart at aRO
    omega_only [hp, aRO, ho]
  have svX : ∀ p ∈ svWs m, ∀ j < 8,
      ¬ InRange (outE m i) 48 (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
    intro p hp j hj h
    obtain ⟨e2, hp1⟩ := svWs_off hpre p hp j hj
    rw [inRange_iff hnO, e2] at h
    unfold Apart at aRO
    omega_only [h, aRO, hp1, hj]
  have hcf : ∀ (st1 : MachineState), Match E wJ.S0 st1.data →
      SameOutside st.data.dmem st1.data.dmem (InRange (outE m i) 48) → CallFrame m (SA m) (svWs m) st1.data :=
    fun st1 hm1 hf => hA.cf.keep hf svX hm1.df (hm1.kept hwf)
  refine walk_then hp wJ hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hne : (m.regs.get64 .rdx).toNat ≠ i + 1 := by leaf_only hc [l1176, l1168] [hhi', hr64]
    obtain ⟨hD, hF, hf, -⟩ := after st1 (.inl hm1)
    have hw := fwK st1 hf
    have hlt1 : i + 1 < eOf m := by
      show i + 1 < (m.regs.get64 .rdx).toNat
      omega_only [hhi', hne]
    refine ⟨⟨hpc1, by omega_only [hlo], hlt1, ?_, (reg_of hm1 s12).trans (eval_ptr rfl 1232),
      (reg_of hm1 s13).trans (eval_ptr rfl 1247), (reg_of hm1 s15).trans (eval_ptr rfl 592),
      (keep_reg hm1 skp .rbp (by simp)).trans hA.rbp, (reg_of hm1 ssp).trans (eval_ptr rfl 16), hcf st1 hm1 hf,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hF⟩, hD, hlvS st1 hf⟩
    · rw [reg_of hm1 ssi]
      show BinOp.apply .add .W64 (E.load 0 1176 8) (BitVec.ofNat 64 1) = _
      rw [l1176, inc_val]
    · exact (hw 832 (by decide)).trans hA.cst.c832
    · exact (hw 1072 (by decide)).trans hA.cst.c1072
    · exact (hw 1080 (by decide)).trans hA.cst.c1080
    · exact (hw 1088 (by decide)).trans hA.cst.c1088
    · exact (hw 1096 (by decide)).trans hA.cst.c1096
    · exact (hw 1104 (by decide)).trans hA.cst.c1104
    · exact (hw 1112 (by decide)).trans hA.cst.c1112
    · exact (hw 1120 (by decide)).trans hA.cst.c1120
    · exact (hw 1128 (by decide)).trans hA.cst.c1128
    · exact (hw 1136 (by decide)).trans hA.cst.c1136
    · exact (hw 1144 (by decide)).trans hA.cst.c1144
    · exact (hw 1152 (by decide)).trans hA.cst.c1152
    · exact (hw 1160 (by decide)).trans hA.cst.c1160
    · exact (hw 1168 (by decide)).trans hA.cst.c1168
  · have heq : (m.regs.get64 .rdx).toNat = i + 1 := by leaf_only hc [l1176, l1168] [hhi', hr64]
    have he : i + 1 = eOf m := heq.symm
    obtain ⟨hD, hF, hf, hk2⟩ := after st1 (.inr hm1)
    rw [he] at hD hF
    have hsv : ∀ o, o ≤ 48 → word st.data.dmem (R m + BitVec.ofNat 64 (3336 + o)) =
        word st.data.dmem (SA m + BitVec.ofNat 64 o) := fun o _ => by
      rw [← r_sa, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hcw := hA.cf.words
    refine ⟨exit_ret (r := 0) (sz := 3392) (o := 3384) rfl hmR (by decide)
      ((hsv 48 (by decide)).trans (hcw (48, word m.dmem (rspOf m)) (by simp [svWs]))) hpc1,
      exit_rsp hm1 rfl x1sp (r_ret8 m), hD, hF, hlvS st1 hf,
      exit_saved hm1 rfl hmR wJ_pops (fun p hp => ?_)
        (fun q hq hn => (hn (by cases q <;> simp_all [calleeSaved, pops])).elim), hkm.trans hk2,
      hm1.df.trans hA.cf.df⟩
    simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, (hsv 0 (by decide)).trans (hcw (0, m.regs.get64 .rbx) (by simp [svWs]))⟩
    · exact ⟨by decide, (hsv 8 (by decide)).trans (hcw (8, m.regs.get64 .r12) (by simp [svWs]))⟩
    · exact ⟨by decide, (hsv 16 (by decide)).trans (hcw (16, m.regs.get64 .r13) (by simp [svWs]))⟩
    · exact ⟨by decide, (hsv 24 (by decide)).trans (hcw (24, m.regs.get64 .r14) (by simp [svWs]))⟩
    · exact ⟨by decide, (hsv 32 (by decide)).trans (hcw (32, m.regs.get64 .r15) (by simp [svWs]))⟩
    · exact ⟨by decide, (hsv 40 (by decide)).trans (hcw (40, m.regs.get64 .rbp) (by simp [svWs]))⟩

end

end X86.Pilot.NewCall0Steps3
