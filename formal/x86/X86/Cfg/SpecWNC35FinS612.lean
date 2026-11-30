module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35FinS612
import all X86.Pilot.NC35FinWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35FinS612`

`step612`, `s612` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35FinS612

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7 X86.Pilot.NC35FinDefs X86.Pilot.NC35FinKit X86.Pilot.NC35FinKit2
open X86.Pilot.NC35FinDiv X86.Pilot.NC35FinWalks
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **To the claims** (612 to 633 or 702). -/
theorem step612W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat}
    {d0 : DataMem} {A : Alc} {rc rp : BitVec 64} (st : MachineState) (hA : A612 k m t d0 A rc rp st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C633 k m t d0 A rc rp 0 st' ∨ C702 k m t d0 A rc rp st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hF := hA.fb
  have hB := hF.bd
  have hk0 := hB.k0
  have hk : Kept m.dmem st.data.dmem := hk0.trans hB.kp
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hm4, hn4⟩ := ro_map hP (o := .terms) trivial hk
  have z4 := (hP.ro .terms trivial).2.2.1
  dsimp only [oAt] at z4
  unfold Apart at z4
  let E := Env.ofMachine st.data [(F m, 5920), (tmP m, 72)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hmF, hnF⟩, ⟨hm4, hn4⟩] [z4, f1, f2, g0, g1]
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E SR st.data := by match_with using [SR] [hrsp, hA.rbx] [hal]
  have ld : ∀ o v, (o, v) ∈ tbl m t A ∨ (o, v) ∈ ftb m A rc rp → E.load 0 (o + 32) 8 = v := fun o v h => by
    have ho : o + 32 + 8 ≤ 5920 := by
      rcases h with h | h <;> simp only [tbl, ftb, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;>
        omega
    rw [load_eq (r := 0) rfl hmF ho, f_g m o]
    exact h.elim (hB.ws (o, v)) (hF.ws (o, v))
  have ro : ∀ j, j + 8 ≤ 72 → E.load 1 j 8 = ew m (tmP m) j := fun j hj => by
    rw [load_eq (r := 1) rfl hm4 hj]
    exact ro_word hpre hP (o := .terms) trivial hk0 hB.hi hB.h0 hB.fr (j := j) hj
  have hne := hP.ne t hB.lo hB.hi
  have hbe : bE m t < 2 ^ 64 := by have := (nbW m).isLt; unfold bE; omega_only [this]
  have l96 : E.load 0 96 8 = BitVec.ofNat 64 (bS m t) := ld 64 _ (.inl (by simp [tbl]))
  have l104 : E.load 0 104 8 = BitVec.ofNat 64 (bE m t) := ld 72 _ (.inl (by simp [tbl]))
  walk_openWX hp w612 hwf (allWithin_box w612 w612_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hA.pc
      hm [l96, l104] [hne, hbe] as st1 hm1 hc1 hpc1
  ok_split w612_ok with a1ax a1cx a1dx a1r9 a1r10 a1sp a1kp a1w448 a1ww a1rg
  ok_split w612_div with hrd hdv
  have hbL : bL m t ≠ 0 := by unfold bL; omega_only [hne]
  have hbL64 : bL m t < 2 ^ 64 := by unfold bL; omega_only [hbe]
  have l112 : E.load 0 112 8 = BitVec.ofNat 64 (bL m t) := ld 80 _ (.inl (by simp [tbl]))
  cases st1 with
  | mk d1 pc1 =>
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hdp : (divRM .W64 dvO :: b95.drop 6).IsInfixAt Host.prog (k + 621) :=
    List.IsInfixAt.trans (List.IsInfixAt.trans (show (divRM .W64 dvO :: b95.drop 6).IsInfixAt b95 5 from ⟨[], rfl⟩)
      b95_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp hdv
  refine Eventually.bindWX (Eventually.toX (div_okRMW rfl hdp hwf hm1 hS' hrd ?_ ?_
    (written_box a1ww (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)))) fun st2 ⟨hm2', hpc2⟩ => ?_
  · rw [hm1.getR a1dx]; rfl
  · show (low .W64 (E.load 0 112 8)).toNat ≠ 0
    rw [l112, low_W64, lt64 hbL64]; exact hbL
  have hst : S622 = S' := by unfold S622; rw [l612, hS']; rfl
  have hm2 : Match E S622 st2.data := hst ▸ hm2'
  have hnq : nq m t < 2 ^ 64 := by have := hP.q16 t hB.lo hB.hi; omega_only [this]
  have l120 : E.load 0 120 8 = BitVec.ofNat 64 (nq m t) := ld 88 _ (.inl (by simp [tbl]))
  have l40 : E.load 1 40 8 = BitVec.ofNat 64 (paN m) := (ro 40 (by decide)).trans (toN _)
  have hpn : pnS.eval E = BitVec.ofNat 64 (paN m) := by
    have hq : qS.eval E = BitVec.ofNat 64 (paN m) := by
      show BinOp.apply .udiv .W64 (E.load 0 120 8) (E.load 0 112 8) = _
      rw [l120, l112, udivN hnq, lt64 hbL64]
      unfold nq
      rw [Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hbL)]
    show (if (SBool.cmp .ult .W64 qS (.load 1 40 8)).eval E then qS.eval E else E.load 1 40 8) = _
    rw [hq, l40, ite_self]
  have hcond : (SBool.cmp .eq .W64 (.bin .and .W64 pnS pnS) (.lit 0)).eval E = decide (paN m = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (pnS.eval E) (pnS.eval E)) (BitVec.ofNat 64 0) = _
    rw [hpn, andZ]
    have hpl : paN m < 2 ^ 64 := (ew m (tmP m) 40).isLt
    simp only [CmpOp.apply, low_W64]
    by_cases h : paN m = 0
    · simp [h]
    · have hne0 : BitVec.ofNat 64 (paN m) ≠ 0 := fun e => by
        have := congrArg BitVec.toNat e
        rw [lt64 hpl] at this
        exact h this
      simp only [h, decide_false]
      exact decide_eq_false hne0
  ok_split w622_ok with b0r8 b0sp b0kp b0rg b0w448 b0w544 b0ww b1ax b1r8 b1r9 b1r10 b1sp b1kp b1rg b1w448 b1w544
    b1w256 b1w160 b1ww
  have kG := hpre.kG
  have hbw := AllocModel.base_nw
  unfold Apart at kG
  unfold NoWrap at hbw
  -- The walks' writes: frame 128, 224, 416, 512.
  have hXw : ∀ q : BitVec 64, (∃ p ∈ [(0, 160, 168), (0, 256, 264), (0, 448, 456), (0, 544, 552)],
      (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) →
      StkW m [(128, 136), (224, 232), (416, 424), (512, 520)] q := by
    intro q ⟨p, hp, a, b⟩
    have hin := inLim (lo := 160) (hi := 552) (by decide) ⟨p, hp, a, b⟩
    refine ⟨⟨by omega_only [hin, f1], by omega_only [hin, f2]⟩, .inl ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨(128, 136), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
    · exact ⟨(224, 232), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
    · exact ⟨(416, 424), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
    · exact ⟨(512, 520), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
  have hfb : ∀ (S : SState) (st' : MachineState) (lim : List (Nat × Nat × Nat)), Match E S st'.data →
      writesWithin S lim = true → lim.all (fun p => p.1 == 0) = true →
      (∀ p ∈ lim, p ∈ [(0, 160, 168), (0, 256, 264), (0, 448, 456), (0, 544, 552)]) →
      S.reg .rsp = some (.ptr 0 32) → kps S [.rbx, .rbp, .r12, .r13, .r14, .r15] = true →
      FB m t d0 A rc rp st' ∧ RowAt m st'.data.dmem rp (fun _ => 0) := by
    intro S st' lim hm' hww hl hsub hsp hkp
    have hf' := frR hm' hwf hww (r := 0) rfl hl
    have hX' : ∀ q, (∃ p ∈ lim, (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) →
        StkW m [(128, 136), (224, 232), (416, 424), (512, 520)] q := fun q ⟨p, hp, h⟩ => hXw q ⟨p, hsub p hp, h⟩
    have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hlv' : ∀ q, live st'.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf' fun i hi h => by
      have := (hX' _ h).1
      rw [toNat_add_ofNat _ _ (by omega_only [hbw, hi])] at this
      omega_only [this, kG, hi, g0, g1]
    refine ⟨fb_gen hpre hF hf' (fun q h => .inl (hX' q h)) (by decide) hk' (fun q _ => hlv' q) hm'.df
      ((reg_of hm' hsp).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((reg_all hm' hkp (q := .rbp) (by simp)).trans hB.rbp) ((reg_all hm' hkp (q := .r15) (by simp)).trans hB.r15),
      row_gen hpre hk0 hf' (fun q h => .inl (hX' q h).1) hF.rcap hF.rb hA.row⟩
  walk_openWX hp w622 hwf (allWithin_box w622 w622_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre))
      (hpc2.trans (by rw [Nat.add_assoc])) hm2 [] [] as st3 hm3 hc3 hpc3
  · -- No pattern: the claims' end.
    have h0 : paN m = 0 := by
      have h : (SBool.cmp .eq .W64 (.bin .and .W64 pnS pnS) (.lit 0)).eval E = true := hc3.1
      rw [hcond] at h; exact of_decide_eq_true h
    obtain ⟨hF3, hr3⟩ := hfb _ _ _ hm3 b0ww (by decide) (by decide) b0sp b0kp
    refine .done _ (.inr ⟨hpc3, hF3, (reg_of hm3 b0r8).trans hA.rbx, ?_⟩)
    rw [rowClaims_eq, h0, rowP_zero]
    exact hr3
  · -- The first pattern.
    have h0 : paN m ≠ 0 := by
      have h : (SBool.cmp .eq .W64 (.bin .and .W64 pnS pnS) (.lit 0)).eval E = false := hc3.1
      rw [hcond] at h; exact of_decide_eq_false h
    obtain ⟨hF3, hr3⟩ := hfb _ _ _ hm3 b1ww (by decide) (by decide) b1sp b1kp
    have hw3 : ∀ o, o + 8 ≤ 5920 → word st3.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym w622.S1.mem 0 o 8).eval E := fun o ho => hm3.word hwf (r := 0) (sz := 5920) (by rw [b1rg]; rfl) rfl ho
    refine .done _ (.inl ⟨hpc3, hF3, Nat.pos_of_ne_zero h0, (reg_of hm3 b1ax).trans rfl,
      (reg_of hm3 b1r8).trans hA.rbx, (reg_of hm3 b1r9).trans l104, (reg_of hm3 b1r10).trans l96, ?_, hr3⟩)
    intro p hp
    simp only [tbC, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show word _ (G m + BitVec.ofNat 64 224) = _
      rw [← f_g m 224, hw3 _ (by decide), show 224 + 32 = 256 from rfl, b1w256]
      exact ld 200 rp (.inr (by simp [ftb]))
    · show word _ (G m + BitVec.ofNat 64 128) = _
      rw [← f_g m 128, hw3 _ (by decide), show 128 + 32 = 160 from rfl, b1w160]
      exact ld 208 (nTW m) (.inr (by simp [ftb]))
    · show word _ (G m + BitVec.ofNat 64 416) = _
      rw [← f_g m 416, hw3 _ (by decide), show 416 + 32 = 448 from rfl, b1w448]
      exact ro 32 (by decide)
    · show word _ (G m + BitVec.ofNat 64 512) = _
      rw [← f_g m 512, hw3 _ (by decide), show 512 + 32 = 544 from rfl, b1w544]
      exact hpn

/-- **`S612`**. -/
theorem s612W {k : Nat} (hp : Placed code k) : S612W k := fun _ hpre hP _ _ _ _ _ st h => step612W hp hpre hP st h

end

end X86.Pilot.NC35FinS612

end
