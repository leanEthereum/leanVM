module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35FinS702
import all X86.Pilot.NC35FinWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35FinS702`

`step702`, `s702` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35FinS702

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1 X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35BodyPre3 X86.Pilot.NC35BodyPre7 X86.Pilot.NC35FinDefs X86.Pilot.NC35FinKit X86.Pilot.NC35FinKit2
open X86.Pilot.NC35FinWalks
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **To the rings** (702 to 724 or 835). -/
theorem step702W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t : Nat}
    {d0 : DataMem} {A : Alc} {rc rp : BitVec 64} (st : MachineState) (hA : C702 k m t d0 A rc rp st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C724 k m t d0 A rc rp 0 st' ∨ C835 k m t d0 A rc rp st') st := by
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
  have ld : ∀ o v, (o, v) ∈ tbl m t A ∨ (o, v) ∈ ftb m A rc rp ∨ (o, v) ∈ NC35BodyPre1.cstT m →
      E.load 0 (o + 32) 8 = v := fun o v h => by
    have ho : o + 32 + 8 ≤ 5920 := by
      rcases h with h | h | h <;>
        simp only [tbl, ftb, NC35BodyPre1.cstT, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;>
        omega
    rw [load_eq (r := 0) rfl hmF ho, f_g m o]
    rcases h with h | h | h
    · exact hB.ws (o, v) h
    · exact hF.ws (o, v) h
    · exact cst_ws hB.cst (o, v) h
  have hm : Match E NC35FinWalks.S702 st.data := by
    match_with using [NC35FinWalks.S702] [hrsp, hA.r8] [hal]
    exact (show E.load 0 48 8 = cw m 24 from ld 16 _ (.inr (.inr (by simp [NC35BodyPre1.cstT])))).trans (by simp; rfl)
  have ro : ∀ j, j + 8 ≤ 72 → E.load 1 j 8 = ew m (tmP m) j := fun j hj => by
    rw [load_eq (r := 1) rfl hm4 hj]
    exact ro_word hpre hP (o := .terms) trivial hk0 hB.hi hB.h0 hB.fr (j := j) hj
  have hrc : rcS.eval E = ew m (tmP m) 64 := by
    show (if (SBool.cmp .ult .W64 (.load 1 64 8) (.load 0 64 8)).eval E then E.load 1 64 8 else E.load 0 64 8) = _
    have l64 : E.load 0 64 8 = ew m (tmP m) 64 := ld 32 _ (.inl (by simp [tbl]))
    rw [ro 64 (by decide), l64, ite_self]
  have hcond : (SBool.cmp .eq .W64 (.bin .and .W64 rcS rcS) (.lit 0)).eval E = decide (rgN m = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (rcS.eval E) (rcS.eval E)) (BitVec.ofNat 64 0) = _
    rw [hrc, andZ]
    simp only [CmpOp.apply, low_W64]
    by_cases h : rgN m = 0
    · have e : ew m (tmP m) 64 = 0 := BitVec.eq_of_toNat_eq (h.trans rfl)
      simp [h, e]
    · have hne0 : ew m (tmP m) 64 ≠ 0 := fun e => h (by rw [show rgN m = (ew m (tmP m) 64).toNat from rfl, e]; rfl)
      simp only [h, decide_false]
      exact decide_eq_false hne0
  ok_split w702_ok with a0cx a0di a0sp a013 a0kp a0mem a0rg a1ax a1cx a1di a1sp a113 a1kp a1rg a1w64 a1w160 a1w256
    a1w288 a1w448 a1ww
  have hdi : ∀ {S : SState} {st' : MachineState}, Match E S st'.data → S.reg .rdi = some (.load 0 56 8) →
      st'.data.regs.get64 .rdi = A.rp := fun hm' h =>
    (reg_of hm' h).trans (show E.load 0 56 8 = A.rp from ld 24 _ (.inl (by simp [tbl])))
  have h13 : ∀ {S : SState} {st' : MachineState}, Match E S st'.data → S.reg .r13 = some (.ptr 0 4800) →
      st'.data.regs.get64 .r13 = G m + BitVec.ofNat 64 4768 := fun hm' h =>
    (reg_of hm' h).trans ((eval_ptr rfl 4800).trans (f_g m 4768))
  walk_openWX hp w702 hwf (allWithin_box w702 w702_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hA.pc
      hm [] [] as st1 hm1 hc1 hpc1
  · -- No ring: the row's end.
    have h0 : rgN m = 0 := by
      have h : (SBool.cmp .eq .W64 (.bin .and .W64 rcS rcS) (.lit 0)).eval E = true := hc1.1
      rw [hcond] at h; exact of_decide_eq_true h
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a0mem
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 a0sp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hF1 : FB m t d0 A rc rp st1 := fb_gen hpre hF (X := fun _ => False) (lim := [])
      (fun p _ => by rw [hd]) (fun _ h => h.elim) (by decide) (fun q h => by rw [hd]; exact h)
      (fun q _ => by rw [hd]) hm1.df hsp1
      ((reg_all hm1 a0kp (q := .rbp) (by simp)).trans hB.rbp) ((reg_all hm1 a0kp (q := .r15) (by simp)).trans hB.r15)
    refine .done _ (.inr ⟨hpc1, hF1, ?_, hdi hm1 a0di⟩)
    rw [hd]
    have e : V35 m t = rowClaims m t (fS m t).q := by
      funext i; show rowRings m (fS m t).run (rowClaims m t (fS m t).q) i = _
      rw [rowRings_eq, h0]; rfl
    rw [e]; exact hA.row
  · -- The first ring.
    have h0 : rgN m ≠ 0 := by
      have h : (SBool.cmp .eq .W64 (.bin .and .W64 rcS rcS) (.lit 0)).eval E = false := hc1.1
      rw [hcond] at h; exact of_decide_eq_false h
    have hf1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hX1 : ∀ q : BitVec 64, (∃ p ∈ [(0, 64, 72), (0, 160, 168), (0, 256, 264), (0, 288, 296), (0, 448, 456)],
        (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) →
        StkW m [(32, 40), (128, 136), (224, 232), (256, 264), (416, 424)] q := by
      intro q ⟨p, hp, a, b⟩
      have hin := inLim (lo := 64) (hi := 456) (by decide) ⟨p, hp, a, b⟩
      refine ⟨⟨by omega_only [hin, f1], by omega_only [hin, f2]⟩, .inl ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact ⟨(32, 40), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
      · exact ⟨(128, 136), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
      · exact ⟨(224, 232), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
      · exact ⟨(256, 264), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
      · exact ⟨(416, 424), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
    have kG := hpre.kG
    have hbw := AllocModel.base_nw
    unfold Apart at kG
    unfold NoWrap at hbw
    have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf1 fun i hi h => by
      have := (hX1 _ h).1
      rw [toNat_add_ofNat _ _ (by omega_only [hbw, hi])] at this
      omega_only [this, kG, hi, g0, g1]
    have hw1 : ∀ o, o + 8 ≤ 5920 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym w702.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 5920) (by rw [a1rg]; rfl) rfl ho
    have hwX : ∀ q : BitVec 64, (∃ p ∈ [(0, 64, 72), (0, 160, 168), (0, 256, 264), (0, 288, 296), (0, 448, 456)],
        (F m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F m).toNat + p.2.2) →
        (∃ w ∈ [(32, 40), (128, 136), (224, 232), (256, 264), (416, 424)], (G m).toNat + w.1 ≤ q.toNat ∧
          q.toNat < (G m).toNat + w.2) ∨ q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat :=
      fun q h => (hX1 q h).2
    have hws : WordsAt st1.data.dmem (G m) (tbl m t A) := by
      have e : tbl m t A = (tbl m t A).take 1 ++ [(32, ew m (tmP m) 64)] ++ (tbl m t A).drop 2 := rfl
      rw [e]
      refine WordsAt.append (WordsAt.append (ws_keep hpre (WordsAt.sub hB.ws fun p hp => List.mem_of_mem_take hp) hf1
        _ hwX [24] rfl (by decide)) ?_) (ws_keep hpre (WordsAt.sub hB.ws fun p hp => List.mem_of_mem_drop hp) hf1 _
        hwX [56, 64, 72, 80, 88, 312, 336, 368, 1112, 1120, 1128, 1136, 1144, 1152, 1160, 1168, 1176] rfl
        (by decide))
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      show word _ (G m + BitVec.ofNat 64 32) = _
      rw [← f_g m 32, hw1 _ (by decide), show 32 + 32 = 64 from rfl, a1w64]
      exact hrc
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 a1sp).trans ((eval_ptr rfl 32).trans (f32 m))
    have hF1 : FB m t d0 A rc rp st1 := fb_genW hpre hF hf1 (fun q h => .inl (hX1 q h)) hws (by decide) (by decide)
      hk1 (fun q _ => hlv1 q) hm1.df hsp1 ((reg_all hm1 a1kp (q := .rbp) (by simp)).trans hB.rbp)
      ((reg_all hm1 a1kp (q := .r15) (by simp)).trans hB.r15)
    have hnT : (nTW m <<< (4 : Nat)) = BitVec.ofNat 64 (16 * nT m) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      unfold nT; rw [Nat.mul_comm]
    refine .done _ (.inl ⟨hpc1, hF1, Nat.pos_of_ne_zero h0, (reg_of hm1 a1ax).trans rfl, hdi hm1 a1di,
      h13 hm1 a113, ?_, row_gen hpre hk0 hf1 (fun q h => .inl (hX1 q h).1) hF.rcap hF.rb hA.row⟩)
    intro p hp
    simp only [tbR, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show word _ (G m + BitVec.ofNat 64 224) = _
      rw [← f_g m 224, hw1 _ (by decide), show 224 + 32 = 256 from rfl, a1w256]
      exact ld 208 (nTW m) (.inr (.inl (by simp [ftb])))
    · show word _ (G m + BitVec.ofNat 64 256) = _
      rw [← f_g m 256, hw1 _ (by decide), show 256 + 32 = 288 from rfl, a1w288]
      show BinOp.apply .add .W64 (E.load 0 232 8) (BinOp.apply .shl .W64 (E.load 0 240 8) (BitVec.ofNat 64 4)) = _
      rw [show E.load 0 232 8 = rp from ld 200 rp (.inr (.inl (by simp [ftb]))),
        show E.load 0 240 8 = nTW m from ld 208 (nTW m) (.inr (.inl (by simp [ftb])))]
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
      rw [hnT]
    · show word _ (G m + BitVec.ofNat 64 416) = _
      rw [← f_g m 416, hw1 _ (by decide), show 416 + 32 = 448 from rfl, a1w448]
      exact ld 200 rp (.inr (.inl (by simp [ftb])))
    · show word _ (G m + BitVec.ofNat 64 128) = _
      rw [← f_g m 128, hw1 _ (by decide), show 128 + 32 = 160 from rfl, a1w160]
      exact ro 56 (by decide)

/-- **`S702`**. -/
theorem s702W {k : Nat} (hp : Placed code k) : S702W k := fun _ hpre hP _ _ _ _ _ st h => step702W hp hpre hP st h

end

end X86.Pilot.NC35FinS702

end
