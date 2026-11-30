module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35BodyPre2
public import X86.Cfg.SpecWFromElemF128
import all X86.Pilot.NC35BodyWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35BodyPre2`

`step32` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35BodyPre2

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The head through `from_elem`**: the range's numbers stored, `q` zeroed. -/
theorem step32W {k : Nat} (hp : Placed code k) (hfe : SpecWX Alloc.Reg (Labels.label feL) FromElemF128.Pre
    FromElemF128.Wt FeLv)
    {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat} (st : MachineState) (hH : AtH k m t st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => ∃ qc qp, A61 k m t st.data.dmem qc qp st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hk := hH.cf.kept
  have ht := hH.hi
  have hlo := hH.lo
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hm1, hn1⟩ := ro_map hP (o := .cNr) trivial hk
  obtain ⟨hm2, hn2⟩ := ro_map hP (o := .cPer) trivial hk
  obtain ⟨hm3, hn3⟩ := ro_map hP (o := .cNb) trivial hk
  obtain ⟨hm4, hn4⟩ := ro_map hP (o := .terms) trivial hk
  have hv : ∀ o, Ob.ok m o → ∀ j, j + 8 ≤ (oAt m o).2 → word st.data.dmem ((oAt m o).1 + BitVec.ofNat 64 j) =
      word m.dmem ((oAt m o).1 + BitVec.ofNat 64 j) := fun o ho j hj =>
    ro_word hpre hP ho hk ht hH.frame (fun _ _ => rfl) hj
  have z1 := (hP.ro .cNr trivial).2.2.1
  have z2 := (hP.ro .cPer trivial).2.2.1
  have z3 := (hP.ro .cNb trivial).2.2.1
  have z4 := (hP.ro .terms trivial).2.2.1
  have a12 := hP.ap .cNr .cPer trivial trivial (by decide)
  have a13 := hP.ap .cNr .cNb trivial trivial (by decide)
  have a14 := hP.ap .cNr .terms trivial trivial (by decide)
  have a23 := hP.ap .cPer .cNb trivial trivial (by decide)
  have a24 := hP.ap .cPer .terms trivial trivial (by decide)
  have a34 := hP.ap .cNb .terms trivial trivial (by decide)
  dsimp only [oAt] at z1 z2 z3 z4 a12 a13 a14 a23 a24 a34
  unfold Apart at z1 z2 z3 z4 a12 a13 a14 a23 a24 a34
  let E := Env.ofMachine st.data [(F m, 5920), (cw m 0, 8), (cw m 8, 8), (cw m 16, 8), (tmP m, 72)] (fun _ => 0)
    (Host.addrOf (k + 61)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hmF, hnF⟩, ⟨hm1, hn1⟩, ⟨hm2, hn2⟩, ⟨hm3, hn3⟩, ⟨hm4, hn4⟩]
      [z1, z2, z3, z4, a12, a13, a14, a23, a24, a34, f1, f2, g0, g1]
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hH.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E S32 st.data := by
    have hr8 : st.data.regs.get64 .r8 = tmP m := hH.r8
    match_with using [S32] [hrsp, hH.rax, hr8] [hal]
    · exact alias_ld (r0 := 0) (r := 2) rfl hmF (by decide) rfl
        (by rw [show F m + BitVec.ofNat 64 384 = G m + BitVec.ofNat 64 352 from f_g m 352]; exact hH.cst.c352)
    · exact alias_ld (r0 := 0) (r := 3) rfl hmF (by decide) rfl
        (by rw [show F m + BitVec.ofNat 64 376 = G m + BitVec.ofNat 64 344 from f_g m 344]; exact hH.cst.c344)
  have ld : ∀ {r : Nat} {b : BitVec 64} {n : Nat} (o : Ob), Ob.ok m o → (oAt m o).1 = b →
      [(F m, 5920), (cw m 0, 8), (cw m 8, 8), (cw m 16, 8), (tmP m, 72)][r]? = some (b, n) →
      ∀ j, j + 8 ≤ n → j + 8 ≤ (oAt m o).2 → Mapped st.data.dmem b n →
      E.load r j 8 = word m.dmem (b + BitVec.ofNat 64 j) := fun o ho hb hr j hj hj' hmb => by
    rw [load_eq hr hmb hj, ← hb, hv o ho j hj']
  have l1 : E.load 1 0 8 = nrW m := (ld (r := 1) .cNr trivial rfl rfl 0 (Nat.le_refl _) (Nat.le_refl _) hm1).trans
    (by rw [BitVec.add_zero]; rfl)
  have l2 : E.load 2 0 8 = perW m := (ld (r := 2) .cPer trivial rfl rfl 0 (Nat.le_refl _) (Nat.le_refl _) hm2).trans
    (by rw [BitVec.add_zero]; rfl)
  have l3 : E.load 3 0 8 = nbW m := (ld (r := 3) .cNb trivial rfl rfl 0 (Nat.le_refl _) (Nat.le_refl _) hm3).trans
    (by rw [BitVec.add_zero]; rfl)
  have l4 : E.load 4 40 8 = ew m (tmP m) 40 :=
    ld (r := 4) .terms trivial rfl rfl 40 (show 40 + 8 ≤ 72 by decide) (show 40 + 8 ≤ 72 by decide) hm4
  have hnr : nr m ≠ 0 := fun h => hP.nr0 (BitVec.eq_of_toNat_eq h)
  have hnr64 : nr m < 2 ^ 64 := (nrW m).isLt
  have l1' : E.load 1 0 8 = BitVec.ofNat 64 (nr m) := l1.trans (toN _)
  ok_split w32_ok with hdx hcx hdv
  walk_openWX hp w32 hwf (allWithin_box w32 w32_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hH.pc hm
      [l1', andZ] [hnr, hnr64] as st1 hm1' hc1 hpc1
  cases st1 with
  | mk d1 pc1 =>
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hdp : (divD .W64 .rcx :: b3.drop 4).IsInfixAt Host.prog (k + 39) :=
    List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W64 .rcx :: b3.drop 4).IsInfixAt b3 3 from ⟨[], rfl⟩)
      b3_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp hdv
  refine Eventually.bindWX (Eventually.toX (div_okW rfl hdp hwf hm1' hS' ?_ ?_
    (written_box (l32 ▸ w32_s1) (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)))) fun st2
        ⟨hm2', hpc2⟩ => ?_
  · rw [hm1'.getR hdx]; rfl
  · rw [get_low, reg_of hm1' hcx, low_W64]
    show (E.load 1 0 8).toNat ≠ 0
    rw [l1]
    exact hnr
  have hst : S40 = S' := by unfold S40; rw [l32, hS']; rfl
  have hm2 : Match E S40 st2.data := hst ▸ hm2'
  walk_openWX hp w40 hwf (allWithin_box w40 w40_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre))
      (hpc2.trans (by rw [Nat.add_assoc])) hm2 [] [] as st3 hm3 hc3 hpc3
  ok_split w40_ok with hdi hsi hsp3 hcs3 h96 h104 h112 h400 h368 hww hrg
  have ht64 : t < 2 ^ 64 := by have := hP.e62; omega_only [this, ht]
  have hb : E.regs .rbx = BitVec.ofNat 64 t := hH.rbx
  obtain ⟨vk, vs, ve, vl⟩ := range_vals ht64 hb l1 l2 l3 (hP.kp t hlo ht) (hP.ne t hlo ht)
  have hnq16 := hP.q16 t hlo ht
  have hnq64 : nq m t < 2 ^ 64 := by omega_only [hnq16]
  have vq : nqS.eval E = BitVec.ofNat 64 (nq m t) := by
    show BinOp.apply .mul .W64 (E.load 4 40 8) (lenS.eval E) = _
    rw [l4, vl, mulXN]
    rfl
  -- The walks' writes: the return address below the frame, frame words 64 to 88, 336, 368.
  have hf3 := frR hm3 hwf hww (r := 0) rfl (by decide)
  have hX3 : ∀ q : BitVec 64, (∃ p ∈ [(0, 24, 32), (0, 96, 120), (0, 368, 376), (0, 400, 408)],
      (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) →
      (F m).toNat + 24 ≤ q.toNat ∧ q.toNat < (F m).toNat + 408 := fun q h => inLim (by decide) h
  have hk3 : Kept st.data.dmem st3.data.dmem := hm3.kept hwf
  have hcf3 : CallFrame m (SA m) (svWs m) st3.data :=
    hH.cf.keep hf3 (sv_safe hpre (hk.trans hk3) fun q h => .inl (by have := hX3 q h; omega_only [this, f2]))
      hm3.df hk3
  have hsp3' : rspOf st3.data = F m + BitVec.ofNat 64 24 := (reg_of hm3 hsp3).trans (eval_ptr rfl 24)
  have hdi3 : st3.data.regs.get64 .rdi = G m + BitVec.ofNat 64 1112 :=
    (reg_of hm3 hdi).trans ((eval_ptr rfl 1144).trans (f_g m 1112))
  have hsi3 : st3.data.regs.get64 .rsi = BitVec.ofNat 64 (nq m t) := (reg_of hm3 hsi).trans vq
  have hnOf : FromElemF128.nOf st3.data = nq m t := by
    unfold FromElemF128.nOf reg; rw [hsi3]; exact lt64 hnq64
  have hdfz : st3.data.df = false := hm3.df.trans (hH.cf.df.trans hpre.df)
  have hPre := fe_pre hpre (hk.trans hk3) hsp3' (o := 1112) (by decide) hdi3 (by rw [hnOf]; exact hnq16) hdfz
  have hout : FromElemF128.outOf st3.data = G m + BitVec.ofNat 64 1112 := hdi3
  have hW : (FromElemF128.W st3.data).toNat + (stack + 296) = (F m).toNat + 24 := by
    unfold FromElemF128.W
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hsp3', f_add hpre (by decide)]
    omega_only [f1]
  have hG1112 : (G m + BitVec.ofNat 64 1112).toNat = (G m).toNat + 1112 := toNat_add_ofNat _ _ (by
    omega_only [g4, g0, g1, g5])
  -- The callee's bytes: `out`, the registry, its stack, bytes that were not data memory.
  have hXc : ∀ q, (InRange (FromElemF128.outOf st3.data) 24 q ∨ InRange base size q ∨
      InRange (FromElemF128.W st3.data) (stack + 296) q ∨ st3.data.dmem.get? q = none) →
      ((G m).toNat + 1112 ≤ q.toNat ∧ q.toNat < (G m).toNat + 1136) ∨ InRange base size q ∨
        ((Z m).toNat ≤ q.toNat ∧ q.toNat < (F m).toNat + 24) ∨ st3.data.dmem.get? q = none := by
    intro q h
    rcases h with h | h | h | h
    · rw [hout, inRange_iff (by omega_only [hG1112, g4, g0, g1, g5]), hG1112] at h
      exact .inl (by omega_only [h])
    · exact .inr (.inl h)
    · rw [inRange_iff (by omega_only [hW, f2, g0, g1, g5])] at h
      exact .inr (.inr (.inl (by omega_only [h, hW, f1])))
    · exact .inr (.inr (.inr h))
  refine CallFrame.stepWX hcf3 hpc3 hfe hPre (fun q h => (hXc q (h.elim .inl fun h => .inr (.inr h))).elim
      (fun h => covG hpre q (by omega_only [h]) (by omega_only [h])) fun h => h.elim wtBase fun h =>
        h.elim (fun h => wtZSA hpre ⟨h.1, by omega_only [h, f2]⟩) (wtNone (hk.trans hk3))) (X := fun q => InRange
            (FromElemF128.outOf st3.data) 24 q ∨
    InRange base size q ∨ InRange (FromElemF128.W st3.data) (stack + 296) q ∨ st3.data.dmem.get? q = none)
    (fun d' hq => ⟨hq.1.2.2.2.2.2.2.1, hq.1.2.2.2.2.2.2.2⟩)
    (sv_safe hpre (hk.trans hk3) fun q h => by
      rcases hXc q h with h | h | h | h
      · exact .inl (by omega_only [h, g4])
      · exact .inr (.inl h)
      · exact .inl (by omega_only [h, f2])
      · exact .inr (.inr h))
    fun st4 hpc4 hsp4 hq hcf4 hcs4 => .done _
      ⟨word st4.data.dmem (G m + BitVec.ofNat 64 1112), word st4.data.dmem (G m + BitVec.ofNat 64 1120), ?_⟩
  obtain ⟨⟨q1, q2, q3, q4, q5, -, q7, q8⟩, qlv⟩ := hq
  have hcap : FromElemF128.capO st3.data st4.data = (word st4.data.dmem (G m + BitVec.ofNat 64 1112)).toNat := by
    unfold FromElemF128.capO; rw [hout]; rfl
  have hptr : FromElemF128.ptrO st3.data st4.data = word st4.data.dmem (G m + BitVec.ofNat 64 1120) := by
    unfold FromElemF128.ptrO; rw [hout]
    show word st4.data.dmem (G m + BitVec.ofNat 64 1112 + BitVec.ofNat 64 8) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have none_back : ∀ q, st3.data.dmem.get? q = none → st.data.dmem.get? q = none := fun q h => by
    cases hq : st.data.dmem.get? q with
    | none => rfl
    | some v => have := hk3 q (by rw [hq]; rfl); rw [h] at this; exact absurd this (by decide)
  have kG := hpre.kG
  have hbw := AllocModel.base_nw
  unfold Apart at kG
  unfold NoWrap at hbw
  obtain ⟨hmG, hnG⟩ := mapG0 hpre (hk.trans hk3)
  -- The walks' and the callee's bytes against the frame's windows.
  have hXw : ∀ q : BitVec 64, (∃ p ∈ [(0, 24, 32), (0, 96, 120), (0, 368, 376), (0, 400, 408)],
      (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) →
      (∃ w ∈ [(64, 88), (336, 344), (368, 376)], (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
        q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := by
    intro q ⟨p, hp, a, b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact .inr (.inl (by omega_only [b, f0, g3]))
    · exact .inl ⟨(64, 88), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
    · exact .inl ⟨(336, 344), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
    · exact .inl ⟨(368, 376), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
  have hXc2 : ∀ q, (InRange (FromElemF128.outOf st3.data) 24 q ∨ InRange base size q ∨
      InRange (FromElemF128.W st3.data) (stack + 296) q ∨ st3.data.dmem.get? q = none) →
      (∃ w ∈ [(1112, 1136)], (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
        q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := by
    intro q h
    rcases hXc q h with h | h | h | h
    · exact .inl ⟨(1112, 1136), by simp, h.1, h.2⟩
    · rw [inRange_iff (by omega_only [hbw])] at h
      exact .inr (by omega_only [h, kG, g3, g4, g0, g1])
    · exact .inr (.inl (by omega_only [h, f0, g3]))
    · refine .inr (Decidable.byContradiction fun hn => ?_)
      have hs := hmG (q.toNat - (G m).toNat) (by omega_only [hn])
      rw [show G m + BitVec.ofNat 64 (q.toNat - (G m).toNat) = q from BitVec.eq_of_toNat_eq (by
        rw [toNat_add_ofNat _ _ (by omega_only [hn])]; omega_only [hn]), h] at hs
      exact absurd hs (by decide)
  have hw3 : ∀ o, o + 8 ≤ 5920 → word st3.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym w40.S0.mem 0 o 8).eval E := fun o ho => hm3.word hwf (r := 0) (sz := 5920) (by rw [hrg]; rfl) rfl ho
  have hT3 : WordsAt st3.data.dmem (G m) [(64, BitVec.ofNat 64 (bS m t)), (72, BitVec.ofNat 64 (bE m t)),
      (80, BitVec.ofNat 64 (bL m t)), (336, BitVec.ofNat 64 t), (368, BitVec.ofNat 64 (seqOf m t))] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · show word _ (G m + BitVec.ofNat 64 64) = _
      rw [← f_g m 64, hw3 _ (by decide), show 64 + 32 = 96 from rfl, h96]; exact vs
    · show word _ (G m + BitVec.ofNat 64 72) = _
      rw [← f_g m 72, hw3 _ (by decide), show 72 + 32 = 104 from rfl, h104]; exact ve
    · show word _ (G m + BitVec.ofNat 64 80) = _
      rw [← f_g m 80, hw3 _ (by decide), show 80 + 32 = 112 from rfl, h112]; exact vl
    · show word _ (G m + BitVec.ofNat 64 336) = _
      rw [← f_g m 336, hw3 _ (by decide), show 336 + 32 = 368 from rfl, h368]; exact hb
    · show word _ (G m + BitVec.ofNat 64 368) = _
      rw [← f_g m 368, hw3 _ (by decide), show 368 + 32 = 400 from rfl, h400]
      show BinOp.apply .udiv .W64 (E.regs .rbx) (E.load 1 0 8) = _
      rw [hb, l1, udivN ht64]
      rfl
  have hT4 := ws_keep hpre hT3 q7 [(1112, 1136)] hXc2 [64, 72, 80, 336, 368] rfl (by decide)
  refine ⟨hpc4, ⟨hlo, ht, hH.frame, hk, ?_, ?_, ?_, ?_, hcf4, ?_, ?_, hk3.trans q8.2.1, ?_⟩, ?_, ?_, ?_⟩
  · rw [rsp_back hsp3' hsp4]; exact f32 m
  · rw [hcs4 .rbp rfl, reg_cs hm3 hcs3 rfl]; exact hH.rbp
  · rw [hcs4 .r13 rfl, reg_cs hm3 hcs3 rfl]; exact hH.r13
  · rw [hcs4 .r15 rfl, reg_cs hm3 hcs3 rfl]; exact hH.r15
  · have co : (cstT m).map Prod.fst = [16, 48, 320, 328, 344, 352, 360] := rfl
    exact ws_cst (ws_keep hpre (ws_keep hpre (cst_ws hH.cst) hf3 _ hXw _ co (by decide)) q7 _ hXc2 _ co (by decide))
  · refine (hf3.trans q7).mono fun q h => ?_
    rcases h with h | h
    · exact w0_frame hpre (by have := hX3 q h; omega_only [this, f2])
    · rcases hXc q h with h | h | h | h
      · exact w0_frame hpre (by omega_only [h, f0, g4, g3])
      · exact .inr (.inl h)
      · exact .inl (by rw [inRange_iff (by omega_only [g5])]; omega_only [h, f2, g0, g1, f1])
      · exact .inr (.inr (none_back q h))
  · intro q hq
    have h3 : (st3.data.dmem.get? q).isSome := hk3 q hq
    refine (qlv q (fun hn e => ?_) h3).trans (MallocKit.live_eq hf3 (fun i hi h => ?_) q)
    · have hc0 : FromElemF128.capO st3.data st4.data ≠ 0 := by omega_only [q2, hn]
      have hF := (q4 hc0).2.1
      have := hF.2.1 0 (by omega_only [hc0])
      rw [BitVec.add_zero, ← e] at this
      rw [this] at h3
      exact absurd h3 (by decide)
    · have := hX3 _ h
      rw [toNat_add_ofNat _ _ (by omega_only [hbw, hi])] at this
      omega_only [this, kG, hi, f1, f2, g0, g1]
  · rw [hcs4 .r14 rfl, reg_cs hm3 hcs3 rfl]; exact hH.r14
  · refine WordsAt.append hT4 (fun p hp => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rfl
    · rfl
    · show word _ (G m + BitVec.ofNat 64 1128) = _
      rw [show G m + BitVec.ofNat 64 1128 = FromElemF128.outOf st3.data + BitVec.ofNat 64 16 by
        rw [hout, BitVec.add_assoc, ← BitVec.ofNat_add], q1]
      exact hsi3
  · refine ⟨by rw [← hcap, ← hnOf]; exact q2, by rw [← hcap]; exact q3, fun hqc => ?_, fun i hi => ?_⟩
    · have hc0 : FromElemF128.capO st3.data st4.data ≠ 0 := by
        rw [hcap]; intro h; exact hqc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      obtain ⟨hne, hF, hlv⟩ := q4 hc0
      rw [hptr] at hne
      rw [hptr, hcap] at hF hlv
      rw [Nat.mul_comm] at hF hlv
      exact ⟨hne, hF.1, hF.2.2.1, hF.2.2.2, fun i hi => none_back _ (hF.2.1 i hi), hlv⟩
    · obtain ⟨z0, z1⟩ := q5 (i / 2) (by rw [hnOf]; omega_only [hi])
      rw [hptr] at z0 z1
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · rw [show 8 * i = 16 * (i / 2) by omega_only [h]]; exact z0
      · rw [show 8 * i = 16 * (i / 2) + 8 by omega_only [h]]; exact z1

end

end X86.Pilot.NC35BodyPre2

end
