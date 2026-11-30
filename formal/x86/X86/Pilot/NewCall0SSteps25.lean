module

public import X86.Pilot.NewCall0SSteps24
public import X86.Pilot.NewCall0XKit3
import all X86.Pilot.NewCall0W4
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): after a layer tree's node

`s1138`: the next height (1092), or after the layer's last the next layer (782: its signature at 80, the root as its
message at 784), or after the last layer the slot's result (`Ok` with the hints, 1628).
-/

namespace X86.Pilot.NewCall0SSteps25

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.ADCallees X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit3 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts
  X86.Pilot.NewCall0SComp X86.Pilot.NewCall0SLemmas X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit4
  X86.Pilot.NewCall0SKit7 X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0SSteps13

@[expose] public section

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **After a layer tree's node** (1138 to 1092, 782 or 1628). -/
theorem s1138 {k : Nat} (hp : Placed code k) : S1138 k := by
  intro m hpre hP i d0 ⟨l, z⟩ st hX
  dsimp only at hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  have hl3 : l < 3 := hX.tz.tk.lf.lt
  have hz1 : 1 ≤ z := hX.tz.lo
  have hzl : z ≤ hL l := hX.tz.hi
  have hz10 := hL_le l
  have hL8 : 8 ≤ hL l := by unfold hL; split <;> omega
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hkm 0
  have hm : Match E NewCall0W4.S1138 st.data := by
    have h0 : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have L : ∀ o, o + 8 ≤ 3392 → E.load 0 o 8 = word st.data.dmem (R m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmR ho
  have h80 : E.load 0 80 8 = BitVec.ofNat 64 128 := by
    rw [L 80 (by decide), show R m + BitVec.ofNat 64 80 = SP m + BitVec.ofNat 64 64 from (sp_r m 64).symm]
    exact hX.tz.tk.ws (64, _) List.mem_cons_self
  have h440 : E.load 0 440 8 = BitVec.ofNat 64 (4656 + 1028 * (l + 1)) := by
    rw [L 440 (by decide), show R m + BitVec.ofNat 64 440 = SP m + BitVec.ofNat 64 424 from (sp_r m 424).symm]
    exact hX.tz.tk.ws (424, _) (List.mem_cons_of_mem _ List.mem_cons_self)
  have h464 : E.load 0 464 8 = BitVec.ofNat 64 (l + 1) := by
    rw [L 464 (by decide), show R m + BitVec.ofNat 64 464 = SP m + BitVec.ofNat 64 448 from (sp_r m 448).symm]
    exact hX.tz.tk.kf.ws (448, _) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hsum : BinOp.apply .add .W64 (BinOp.apply .add .W64 (E.regs .r12) (E.regs .rbp)) (BitVec.ofNat 64 1) =
      BitVec.ofNat 64 (z + (2 ^ 64 - hL l) + 1) := by
    rw [show E.regs .r12 = BitVec.ofNat 64 z from hX.tz.r12,
      show E.regs .rbp = BitVec.ofNat 64 (2 ^ 64 - hL l) from hX.tz.tk.rbp]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
  ok_split NewCall0W4.w1138_ok with a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 c1 c2 c3 c4 c5 c6
    c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19
  walk_open hp NewCall0W4.w1138 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  all_goals simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, hsum, h80, h440, eqN, BitVec.toNat_ofNat,
    Nat.reducePow, Bool.not_eq_true', Bool.not_eq_false', decide_eq_false_iff_not, decide_eq_true_eq] at hc1
  · -- The next height.
    have hne : z ≠ hL l := by omega_only [hc1, hzl, hz1, hz10]
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a6
    have hsp : rspOf st1.data = SP m := (reg_of hm1 a3).trans (eval_ptr rfl 16)
    have ez : z + 1 - 1 = z := by omega
    refine .done _ (.inl ⟨hpc1, by rw [ez]; exact sh_dmem hX.sh he hm1.df hsp, ⟨⟨by rw [he]; exact hX.tz.tk.lf,
      by rw [he]; exact hX.tz.tk.kf, hX.tz.tk.cw, by rw [he]; exact hX.tz.tk.ws,
      (reg_all hm1 a1 (q := .r13) (by simp)).trans hX.tz.tk.r13,
      (reg_all hm1 a1 (q := .rbp) (by simp)).trans hX.tz.tk.rbp,
      (reg_all hm1 a1 (q := .r14) (by simp)).trans hX.tz.tk.r14,
      (reg_all hm1 a1 (q := .rbx) (by simp)).trans hX.tz.tk.rbx⟩, by omega, by omega, ?_, ?_⟩,
      by rw [ez, he]; exact hX.cur⟩)
    · rw [reg_of hm1 a4]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1) = _
      rw [hX.tz.r12, NewCall0XSteps5.add_lit]
    · rw [reg_of hm1 a5]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r15) = _
      rw [hX.tz.r15]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [pnA, pnA, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
  · -- The next layer.
    have hz : z = hL l := by omega_only [hc1, hzl, hz1, hz10]
    have hl2 : l < 2 := by omega_only [hc1, hl3]
    subst hz
    have hf : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 96, 104), (0, 800, 816)]) :=
      frR hm1 hwf b12 (r := 0) rfl (by decide)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 b5).trans (eval_ptr rfl 16)
    have hok := hX.tz.tk.lf.ok
    have hcw := hX.tz.tk.cw
    have W : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) =
        (loadSym NewCall0W4.w1138.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 3392) (by rw [b13]; rfl) rfl ho
    have hfz : SameOutside st.data.dmem st1.data.dmem (WZ m [(0, 96, 104), (0, 800, 816)]) :=
      hf.mono fun q hq => wz_of_wy (by decide) hq
    have hws : WordsAt st1.data.dmem (SP m) [(56, sT m i), (80, lyA (sT m i) (l + 1)),
        (248, BitVec.ofNat 64 (ixS m i)), (440, tO m i 4288)] := fun p hp => by
      have hw := hX.tz.tk.lf.ws
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> dsimp only
      · rw [word_wz hpre hfz (by decide)]
        exact hw (56, sT m i) List.mem_cons_self
      · rw [sp_r]
        show word st1.data.dmem (R m + BitVec.ofNat 64 96) = _
        rw [W 96 (by decide), b9]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 1028) (E.load 0 96 8) = _
        rw [L 96 (by decide), show R m + BitVec.ofNat 64 96 = SP m + BitVec.ofNat 64 80 from (sp_r m 80).symm,
          hw (80, lyA (sT m i) l) (List.mem_cons_of_mem _ List.mem_cons_self)]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [lyA, lyA, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 4720 + 1028 * l + 1028 = 4720 + 1028 * (l + 1) by omega_only []]
      · rw [word_wz hpre hfz (by decide)]
        exact hw (248, BitVec.ofNat 64 (ixS m i)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · rw [word_wz hpre hfz (by decide)]
        exact hw (440, tO m i 4288)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hsg : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 784) 16 = sgOf m i (l + 1) := by
      obtain ⟨hmR1, -⟩ := mapR hpre (hkm.trans (hm1.kept hwf))
      rw [sgOf_next hok hcw, ← hX.cur, bytes16 (by rw [sp_r]; exact mapped_shift hmR1 (by decide)),
        bytes16 (by rw [sp_r]; exact mapped_shift hmR (by decide)), sp_r, sp_r, BitVec.add_assoc, ← BitVec.ofNat_add,
        BitVec.add_assoc, ← BitVec.ofNat_add, W 800 (by decide), W 808 (by decide), b11, b10]
      show lo8 (E.load 0 160 8) ++ lo8 (E.load 0 168 8) = _
      rw [L 160 (by decide), L 168 (by decide)]
    refine .done _ (.inr (.inl ⟨hpc1, ?_, ⟨by omega, stL_next_ne hok hcw, hws, hsg⟩, ?_, ?_,
      reg_of hm1 b4, (reg_of hm1 b6).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm),
      (reg_all hm1 b1 (q := .rbx) (by simp)).trans hX.tz.tk.rbx⟩))
    · rw [hsOf_next hok hcw]
      exact sh_walk hpre hX.sh hm1 hwf b12 (by decide) hsp
    · rw [reg_of hm1 b3]
      exact h464
    · rw [reg_of hm1 b8]
      exact h440
  · -- An unexpected codeword sum: refuted.
    exact (hc1.1 trivial).elim
  · -- The result.
    have hz : z = hL l := by omega_only [hc1, hzl, hz1, hz10]
    have hl2 : l = 2 := by omega_only [hc1, hl3]
    subst hz hl2
    have hok := hX.tz.tk.lf.ok
    have hcw := hX.tz.tk.cw
    have hf3 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 96, 104), (0, 800, 816), (0, 1056, 1072)]) :=
      frR hm1 hwf d18 (r := 0) rfl (by decide)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 d6).trans (eval_ptr rfl 16)
    have hB := sb_walk hpre hX.sh.sb hm1 hwf d18 rfl (by decide) hsp
    have hH := hat_walk hpre hX.sh.sb hX.sh.h hf3 (by decide) (live_walk hpre hf3 (by decide))
    have kw : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (SP m + BitVec.ofNat 64 96 + BitVec.ofNat 64 o) =
        E.load 0 (112 + o) 8 := fun o ho => by
      rw [L (112 + o) (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, sp_r,
        show 16 + (96 + o) = 112 + o by omega]
      exact keepW hf3 (by rw [r_off hpre (by omega)]; omega) fun q ⟨p, hp, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rw [r_off hpre (by omega)]
        rcases hp with rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega
    have w0 : word st1.data.dmem (SP m + BitVec.ofNat 64 96) = st1.data.regs.get64 .r14 := by
      rw [reg_of hm1 d11]
      have h := kw 0 (by decide)
      rw [BitVec.add_zero] at h
      exact h
    have w8 : ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 96) = st1.data.regs.get64 .rax :=
      (kw 8 (by decide)).trans (reg_of hm1 d2).symm
    have w16 : word st1.data.dmem (SP m + BitVec.ofNat 64 96 + BitVec.ofNat 64 16) = st1.data.regs.get64 .rcx :=
      (kw 16 (by decide)).trans (reg_of hm1 d3).symm
    have hW := hintsW_of hH.1
    rw [w0, w8, w16] at hW
    have hlx := lsHs_some hok hcw
    refine .done _ (.inr (.inr ⟨hpc1, (reg_of hm1 d9).trans (eval_ptr rfl 1232),
      (reg_of hm1 d10).trans (eval_ptr rfl 1247), reg_of hm1 d5, hsp, hB.cf, hB.cst, hB.c1176, hB.fr, hB.kp, hB.lv,
      ?_, fun x hx => ?_⟩))
    · simp only [RVs, hlx]
      refine ⟨?_, hW⟩
      show [st1.data.regs.get64 .r15, st1.data.regs.get64 .r8, st1.data.regs.get64 .r9] = _
      rw [reg_of hm1 d12, reg_of hm1 d7, reg_of hm1 d8]
      rfl
    · simp only [BLs, hlx] at hx
      have hx' : x ∈ hBlksW st1.data.dmem (word st1.data.dmem (SP m + BitVec.ofNat 64 96))
          (ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 96)) (hsT m i 2 (hL 2)).length
          fun j => ((hsT m i 2 (hL 2)).getD j ([], [])).2.length := by
        rw [w0, w8]
        exact hx
      obtain ⟨hm', hne⟩ := blkW_sub hx'
      exact hH.2.2 x hm' hne
end

end X86.Pilot.NewCall0SSteps25
