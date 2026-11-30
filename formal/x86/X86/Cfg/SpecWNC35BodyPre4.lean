module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre2
import all X86.Pilot.NC35BodyWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35BodyPre4`

`step61` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35BodyPre4

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The rings' allocation.** -/
theorem step61W {k : Nat} (hp : Placed code k)
    (hpm : SpecWX Alloc.Reg (Labels.label "posix_memalign") PosixMemalignPre Alloc.PmWin RustAllocNN.PmOk) {m :
        MachineData} (hpre : Pre m)
    (hP : BP m) {t : Nat} {d0 : DataMem} {qc qp : BitVec 64} (st : MachineState) (hA : A61 k m t d0 qc qp st) :
    Eventually (wstepX Alloc.Reg (Wt m))
      (fun st' => (∃ rp, A73 k m t d0 qc qp rp st') ∨ C104 k m t d0 ⟨qc, qp, 32⟩ st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hF := hA.fx
  have hk := hF.k0.trans hF.kp
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hm4, hn4⟩ := ro_map hP (o := .terms) trivial hk
  have z4 := (hP.ro .terms trivial).2.2.1
  dsimp only [oAt] at z4
  unfold Apart at z4
  let E := Env.ofMachine st.data [(F m, 5920), (tmP m, 72)] (fun _ => 0) (Host.addrOf (k + 73)).toBitVec
  have hwf : E.WF := by env_with [⟨hmF, hnF⟩, ⟨hm4, hn4⟩] [z4, f1, f2, g0, g1]
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hF.rsp, f32]
  have hr14 : st.data.regs.get64 .r14 = F m + BitVec.ofNat 64 1728 := hA.r14.trans (f_g m 1696).symm
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E S61 st.data := by
    match_with using [S61] [hrsp, hr14] [hal]
    · exact alias_ld (r0 := 0) (r := 1) rfl hmF (by decide) rfl
        (by rw [show F m + BitVec.ofNat 64 48 = G m + BitVec.ofNat 64 16 from f_g m 16]; exact hF.cst.c16)
  have l64 : E.load 1 64 8 = ew m (tmP m) 64 := by
    rw [load_eq (r := 1) rfl hm4 (show 64 + 8 ≤ 72 by decide)]
    exact ro_word hpre hP (o := .terms) trivial hF.k0 hF.hi hF.h0 hF.fr (j := 64) (show 64 + 8 ≤ 72 by decide)
  have hrg64 : rgN m < 2 ^ 64 := (ew m (tmP m) 64).isLt
  have l64' : E.load 1 64 8 = BitVec.ofNat 64 (rgN m) := l64.trans (toN _)
  have hb63 := hP.rg63
  ok_split w61_ok with a1bx a1cx a1sp a1kp a1w0 a1w1 a1w2 a1ww a1rg a3di a3si a3dx a3sp a3bx a3kp a3r14 a3ww a3rg
  walk_openWX hp w61 hwf (allWithin_box w61 w61_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hA.pc hm
      [l64', andZ] [hb63, hrg64] as st1 hm1 hc1 hpc1
  · -- No rings: the runs' pointer dangling at 32.
    have h0 : rgN m = 0 := by leaf_only hc1 [l64', andZ] [hb63, hrg64]
    have hf1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
    have hin : ∀ q : BitVec 64, (∃ p ∈ [(0, 1728, 1752)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (F m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat := fun q h => by
      have := inLim (lo := 1728) (hi := 1752) (by decide) h; omega_only [this, f2]
    have hw : ∀ q : BitVec 64, (∃ p ∈ [(0, 1728, 1752)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) →
        (∃ w ∈ [(1696, 1720)], (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
          q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := fun q h => by
      have := inLim (lo := 1728) (hi := 1752) (by decide) h
      exact .inl ⟨(1696, 1720), by simp, by omega_only [this, f0, g3], by omega_only [this, f0, g3]⟩
    have hk1 := hm1.kept hwf
    have hF1 := fx_walk hpre hF hf1 hin _ hw (by decide) hk1 hm1.df ((reg_of hm1 a1sp).trans
      ((eval_ptr rfl 32).trans (f32 m))) ((reg_all hm1 a1kp (q := .rbp) (.head _)).trans hF.rbp)
      ((reg_all hm1 a1kp (q := .r13) (.tail _ (.tail _ (.head _)))).trans hF.r13)
      ((reg_all hm1 a1kp (q := .r15) (.tail _ (.tail _ (.tail _ (.head _))))).trans hF.r15)
    have hq1 := qh_walk hpre hF hA.qh hf1 hin hk1
    have hw1 : ∀ o, o + 8 ≤ 5920 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym w61.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 5920) (by rw [a1rg]; rfl) rfl ho
    have hrg0 : (0 : BitVec 64) = ew m (tmP m) 64 := by
      rw [toN (ew m (tmP m) 64)]; exact congrArg (BitVec.ofNat 64) h0.symm
    refine .done _ (.inr ⟨hpc1, hF1, WordsAt.append (ws_keep hpre hA.ws hf1 _ hw [64, 72, 80, 336, 368, 1112, 1120,
      1128] rfl (by decide)) fun p hp => ?_, hq1, (reg_of hm1 a1bx).trans hrg0, ?_,
      ⟨hq1.qcap, hq1.q63, hq1.qb, fun h => absurd h0 h, show (32 : BitVec 64).toNat % 32 = 0 by decide,
        fun _ h => absurd h0 h, fun _ => rfl⟩,
      fun r hr => absurd (h0 ▸ hr) (Nat.not_lt_zero _)⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · show word _ (G m + BitVec.ofNat 64 1696) = _
        rw [← f_g m 1696, hw1 _ (by decide), show 1696 + 32 = 1728 from rfl, a1w0]; exact hrg0
      · show word _ (G m + BitVec.ofNat 64 1704) = _
        rw [← f_g m 1704, hw1 _ (by decide), show 1704 + 32 = 1736 from rfl, a1w1]; rfl
      · show word _ (G m + BitVec.ofNat 64 1712) = _
        rw [← f_g m 1712, hw1 _ (by decide), show 1712 + 32 = 1744 from rfl, a1w2]; rfl
    · rw [reg_of hm1 a1cx]
      show E.load 0 48 8 = _
      rw [load_eq (r := 0) rfl hmF (by decide), show F m + BitVec.ofNat 64 48 = G m + BitVec.ofNat 64 16 from f_g m 16]
      exact hF.cst.c16
  · -- `posix_memalign`.
    have hr0 : rgN m ≠ 0 := by leaf_only hc1 [l64', andZ] [hb63, hrg64]
    have hf1 := frR hm1 hwf a3ww (r := 0) rfl (by decide)
    have hin : ∀ q : BitVec 64, (∃ p ∈ [(0, 24, 32), (0, 1728, 1736)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (F m).toNat + 24 ≤ q.toNat ∧ q.toNat < (F m).toNat + 1736 :=
      fun q h => inLim (by decide) h
    have hk1 := hm1.kept hwf
    have hin' : ∀ q : BitVec 64, (∃ p ∈ [(0, 24, 32), (0, 1728, 1736)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (F m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat := fun q h => by
      have := hin q h; exact ⟨by omega_only [this], by omega_only [this, f2]⟩
    have hq1 := qh_walk hpre hF hA.qh hf1 hin' hk1
    have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := (reg_of hm1 a3sp).trans (eval_ptr rfl 24)
    have hdi1 : st1.data.regs.get64 .rdi = G m + BitVec.ofNat 64 1696 :=
      (reg_of hm1 a3di).trans ((eval_ptr rfl 1728).trans (f_g m 1696))
    have hsi1 : st1.data.regs.get64 .rsi = BitVec.ofNat 64 32 := reg_of hm1 a3si
    have hn64 : 3136 * rgN m < 2 ^ 64 := by omega_only [hb63]
    have hdx1 : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (3136 * rgN m) := by
      rw [reg_of hm1 a3dx]
      show BinOp.apply .mul .W64 (E.load 1 64 8) (BitVec.ofNat 64 3136) = _
      rw [l64', mulN, Nat.mul_comm]
    have hdf1 : st1.data.df = false := hm1.df.trans (hF.cf.df.trans hpre.df)
    have hwin : (win st1.data).toNat + stack = (F m).toNat + 24 := by
      have hFl := (F m).isLt
      have hs : stack % 2 ^ 64 = stack := Nat.mod_eq_of_lt (by omega_only [f1, hFl])
      unfold win; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hs, hsp1, f_add hpre (by decide)]
      have hSl := (SA m).isLt
      omega_only [f1, f2, hSl]
    have kG := hpre.kG
    unfold Apart at kG
    have hk01 := hk.trans hk1
    have hG1696 : (G m + BitVec.ofNat 64 1696).toNat = (G m).toNat + 1696 := toNat_add_ofNat _ _ (by
      omega_only [g4, g0, g1, g5])
    have hmw : Mapped st1.data.dmem (win st1.data) (stack + 8) :=
      (mapped_sub hpre.kMap hpre.kNw (by omega_only [hwin, f1]) (by omega_only [hwin, f1, f2, g0, g1])).of_kept hk01
    have hmp : Mapped st1.data.dmem (G m + BitVec.ofNat 64 1696) 8 :=
      (mapped_sub hpre.kMap hpre.kNw (by rw [hG1696]; omega_only [g3]) (by rw [hG1696]; omega_only [g4, g0, g1]))
        |>.of_kept hk01
    have hPre : PosixMemalignPre st1.data :=
      ⟨⟨by rw [hsp1, f_add hpre (by decide)]; omega_only [f1], hmw,
        by unfold NoWrap; omega_only [hwin, f1, f2, g0, g1, g5],
        by unfold Apart; omega_only [hwin, kG, f1, f2, g0, g1], hdf1⟩,
        by show Mapped _ (st1.data.regs.get64 .rdi) 8; rw [hdi1]; exact hmp,
        by show NoWrap (st1.data.regs.get64 .rdi) 8; rw [hdi1]; unfold NoWrap; omega_only [hG1696, g4, g0, g1, g5],
        by show Apart (st1.data.regs.get64 .rdi) 8 _ _; rw [hdi1]; unfold Apart; omega_only [hG1696, hwin, f0, g3],
        by show Apart (st1.data.regs.get64 .rdi) 8 _ _; rw [hdi1]; unfold Apart
           omega_only [hG1696, kG, g3, g4, g0, g1]⟩
    -- The callee's bytes: frame word 1696, the new block (not data memory before), the registry, its stack.
    let X : BitVec 64 → Prop := fun q => InRange (G m + BitVec.ofNat 64 1696) 8 q ∨ st1.data.dmem.get? q = none ∨
      InRange base size q ∨ InRange (win st1.data) stack q
    have hQ : ∀ d', RustAllocNN.PmOk st1.data d' → SameOutside st1.data.dmem d'.dmem X ∧ Saved st1.data d' := by
      rintro d' ⟨⟨h1, -, hsv⟩, hax⟩
      obtain ⟨-, hFr, -, -, hAF⟩ := h1 hax
      refine ⟨hAF.mono fun q h => ?_, hsv⟩
      rcases h with (h | h) | h | h
      · exact .inl (by rw [← hdi1]; exact h)
      · obtain ⟨i, hi, rfl⟩ := in_off h
        exact .inr (.inl (hFr.2.1 i hi))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    have hXn : ∀ q, X q → ((G m).toNat + 1696 ≤ q.toNat ∧ q.toNat < (G m).toNat + 1704) ∨
        st1.data.dmem.get? q = none ∨ InRange base size q ∨
          ((Z m).toNat ≤ q.toNat ∧ q.toNat < (F m).toNat + 24) := by
      intro q h
      rcases h with h | h | h | h
      · rw [inRange_iff (by omega_only [hG1696, g4, g0, g1, g5]), hG1696] at h; exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · rw [inRange_iff (by omega_only [hwin, f2, g0, g1, g5])] at h
        exact .inr (.inr (.inr (by omega_only [h, hwin, f1])))
    have hcf1 := hF.cf.keep hf1 (sv_safe hpre hk01 fun q h => .inl (by have := hin q h; omega_only [this, f2]))
      hm1.df hk1
    refine CallFrame.stepWX hcf1 hpc1 hpm hPre (fun q h => (hXn q (h.elim (fun h => .inr (.inr (.inr h))) fun h => .inl
        (by rw [← hdi1]; exact h))).elim
        (fun h => covG hpre q (by omega_only [h]) (by omega_only [h])) fun h => h.elim (wtNone hk01) fun h =>
          h.elim wtBase fun h => wtZSA hpre ⟨h.1, by omega_only [h, f2]⟩) (X := X) hQ (sv_safe hpre hk01 fun q h => by
        rcases hXn q h with h | h | h | h
        · exact .inl (by omega_only [h, g4])
        · exact .inr (.inr h)
        · exact .inr (.inl h)
        · exact .inl (by omega_only [h, f2])) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ (.inl ⟨word st2.data.dmem
          (G m + BitVec.ofNat 64 1696), ?_⟩)
    have hS2 := (hQ _ hq).1
    obtain ⟨⟨h1, -, hsv⟩, hax⟩ := hq
    obtain ⟨hne, hFr, hal, hAdds, -⟩ := h1 hax
    simp only [reg] at hne hFr hal hAdds
    rw [hdi1] at hne hFr hal hAdds
    rw [hdx1, lt64 hn64] at hFr hAdds
    rw [hsi1] at hal
    have hk0 := hF.kp.trans hk1
    have none_back : ∀ q, st1.data.dmem.get? q = none → d0.get? q = none := fun q h => by
      cases hq : d0.get? q with
      | none => rfl
      | some v => have := hk0 q (by rw [hq]; rfl); rw [h] at this; exact absurd this (by decide)
    have hw1 : ∀ q : BitVec 64, (∃ p ∈ [(0, 24, 32), (0, 1728, 1736)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) →
        (∃ w ∈ [(1696, 1704)], (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
          q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := by
      intro q ⟨p, hp, a, b⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact .inr (.inl (by omega_only [b, f0, g3]))
      · exact .inl ⟨(1696, 1704), by simp, by omega_only [a, f0, g3], by omega_only [b, f0, g3]⟩
    have hw2 : ∀ q, X q →
        (∃ w ∈ [(1696, 1704)], (G m).toNat + w.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + w.2) ∨
        q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := by
      intro q h
      rcases hXn q h with h | h | h | h
      · exact .inl ⟨(1696, 1704), by simp, h.1, h.2⟩
      · exact .inr (out_frame hpre hk01 (.inl h))
      · exact .inr (out_frame hpre hk01 (.inr h))
      · exact .inr (.inl (by omega_only [h, f0, g3]))
    have p16 : ∀ {x : BitVec 64}, x ≠ 0 → 0 < 16 * x.toNat := fun {x} hx => by
      have : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq h)
      omega_only [this]
    have co : (cstT m).map Prod.fst = [16, 48, 320, 328, 344, 352, 360] := rfl
    have hfresh : ∀ q, (st1.data.dmem.get? q).isSome → q ≠ word st2.data.dmem (G m + BitVec.ofNat 64 1696) :=
      fun q hq e => by
        have := hFr.2.1 0 (by omega_only [hr0])
        rw [BitVec.add_zero, ← e] at this
        rw [this] at hq
        exact absurd hq (by decide)
    have hlv2 : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q :=
      fun q hq => hAdds.2 q (hfresh q hq)
    have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf1 (fun i _ h =>
      stk_reg hpre (hin' _ h) (in_at AllocModel.base_nw (by assumption)))
    have hXq : ∀ {p : BitVec 64} {n : Nat}, NB d0 st1.data.dmem p n → ∀ q, X q → ¬InRange p n q := by
      intro p n hb q h
      refine nb_out hpre hF.k0 hb ?_
      rcases hXn q h with h | h | h | h
      · exact .inl (by rw [inRange_iff (by omega_only [g5])]; omega_only [h, g4, g0, g1, f1, f0, g3])
      · exact .inr (.inr h)
      · exact .inr (.inl h)
      · exact .inl (by rw [inRange_iff (by omega_only [g5])]; omega_only [h, f2, g0, g1, f1])
    refine ⟨hpc2, fx_of hF ((rsp_back hsp1 hsp2).trans (f32 m))
      ((hcs2 .rbp rfl).trans ((reg_all hm1 a3kp (q := .rbp) (.head _)).trans hF.rbp))
      ((hcs2 .r13 rfl).trans ((reg_all hm1 a3kp (q := .r13) (.tail _ (.tail _ (.head _)))).trans hF.r13))
      ((hcs2 .r15 rfl).trans ((reg_all hm1 a3kp (q := .r15) (.tail _ (.tail _ (.tail _ (.head _))))).trans hF.r15))
      hcf2 (ws_cst (ws_keep hpre (ws_keep hpre (cst_ws hF.cst) hf1 _ hw1 _ co (by decide)) hS2 _ hw2 _ co
        (by decide))) (hf1.trans hS2) (fun q h => ?_) (hk1.trans hsv.2.1)
      (fun q hq => (hlv2 q (hk0 q hq)).trans (hlv1 q)),
      WordsAt.append (ws_keep hpre (ws_keep hpre hA.ws hf1 _ hw1 [64, 72, 80, 336, 368, 1112, 1120, 1128] rfl
        (by decide)) hS2 _ hw2 [64, 72, 80, 336, 368, 1112, 1120, 1128] rfl (by decide))
        (fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; rfl),
      ⟨hq1.qcap, hq1.q63, fun hqc => nb_keep (hq1.qb hqc) hsv.2.1 (hlv2 _ (by
        have h := (hq1.qb hqc).map 0 (by have := p16 hqc; omega_only [this]); rwa [BitVec.add_zero] at h)),
        fun i hi => ?_⟩,
      (hcs2 .rbx rfl).trans ((reg_of hm1 a3bx).trans l64), hax, hr0, hne,
      ⟨hne, hFr.1, hFr.2.2.1, hFr.2.2.2, fun i hi => none_back _ (hFr.2.1 i hi), hAdds.1⟩,
      hal (by decide) (by decide), fun hqc => apart_fresh (hq1.qb hqc).map (hq1.qb hqc).nw (by
        have := p16 hqc; omega_only [this]) hFr.2.1 hFr.1 (by omega_only [hr0])⟩
    · rcases h with h | h
      · exact w0_frame hpre (by have := hin q h; omega_only [this, f2])
      · rcases hXn q h with h | h | h | h
        · exact w0_frame hpre (by omega_only [h, f0, g4, g3])
        · exact .inr (.inr (none_back q h))
        · exact .inr (.inl h)
        · exact .inl (by rw [inRange_iff (by omega_only [g5])]; omega_only [h, f2, g0, g1, f1])
    · by_cases h0 : qc = 0
      · have hz : qc.toNat = 0 := by rw [h0]; rfl
        have := hq1.qcap
        exfalso
        omega_only [hi, this, hz]
      · rw [nb_word (hq1.qb h0) hS2 (hXq (hq1.qb h0)) (by have := hq1.qcap; omega_only [this, hi])]
        exact hq1.qz i hi

end

end X86.Pilot.NC35BodyPre4

end
