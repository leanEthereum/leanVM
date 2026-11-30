module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnRing0
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
import all X86.Pilot.NC35TurnWalks

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnRing0`

`ringInOk` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnRing0

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre2
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnWalks
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **Into the rings' loop.** -/
theorem ringInOkW {k : Nat} (hp : Placed code k) : RingInOkW k := by
  intro m hpre hP t h d0 A st hA
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hD := hA.fd
  have hB := hD.tk.bd
  have hk := hB.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hm4, hn4⟩ := ro_map hP (o := .terms) trivial hk
  have z4 := (hP.ro .terms trivial).2.2.1
  dsimp only [oAt] at z4
  unfold Apart at z4
  let E := Env.ofMachine st.data [(F m, 5920), (tmP m, 72)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hmF, hnF⟩, ⟨hm4, hn4⟩] [z4, f1, f2, g0, g1]
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E S457 st.data := by
    match_with using [S457] [hrsp] [hal]
    · exact alias_ld (r0 := 0) (r := 1) rfl hmF (by decide) rfl
        (by rw [show F m + BitVec.ofNat 64 48 = G m + BitVec.ofNat 64 16 from f_g m 16]; exact hB.cst.c16)
  have hld : ∀ o, o + 8 ≤ 5888 → E.load 0 (o + 32) 8 = fwd m st.data.dmem o := fun o ho => by
    unfold fwd; rw [load_eq (r := 0) rfl hmF (by omega_only [ho]), f_g]
  have l064 : E.load 0 64 8 = ew m (tmP m) 64 := (hld 32 (by decide)).trans (hB.ws _ (.tail _ (.head _)))
  have l056 : E.load 0 56 8 = A.rp := (hld 24 (by decide)).trans (hB.ws _ (.head _))
  have l164 : E.load 1 64 8 = ew m (tmP m) 64 := by
    rw [load_eq (r := 1) rfl hm4 (show 64 + 8 ≤ 72 by decide)]
    exact ro_w hpre hP (o := .terms) trivial hB (j := 64) (show 64 + 8 ≤ 72 by decide)
  have l156 : E.load 1 56 8 = rgP m := by
    rw [load_eq (r := 1) rfl hm4 (show 56 + 8 ≤ 72 by decide)]
    exact ro_w hpre hP (o := .terms) trivial hB (j := 56) (show 56 + 8 ≤ 72 by decide)
  have hrg64 : rgN m < 2 ^ 64 := (ew m (tmP m) 64).isLt
  have n064 : E.load 0 64 8 = BitVec.ofNat 64 (rgN m) := l064.trans (toN _)
  have n164 : E.load 1 64 8 = BitVec.ofNat 64 (rgN m) := l164.trans (toN _)
  have hr8 : r8S.eval E = ew m (tmP m) 64 := by
    simp only [r8S, Sym.eval, SBool.eval, l064, l164, ite_self]
  ok_split w457_ok with adi asi asp akp aww bdi bsi bbx b8 b9 bsp bkp bvk b128 b160 bww brg
  walk_openWX hp w457 hwf (allWithin_box w457 w457_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hA.pc
      hm [n064, n164, ite_self, andZ] [hrg64] as st1 hm1 hc1 hpc1
  · have h0 : rgN m = 0 := by leaf_only hc1 [n064, n164, ite_self, andZ] [hrg64]
    have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
    have hX : ∀ q : BitVec 64, (∃ p ∈ ([] : List (Nat × Nat × Nat)), (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → False := fun q ⟨p, hp, _⟩ => absurd hp (List.not_mem_nil)
    have hk1 := hm1.kept hwf
    refine .done _ (.inr ⟨hpc1, fd_stk hpre hD hf1 (fun q h => (hX q h).elim) [] (fun q h => (hX q h).elim)
      (by decide +kernel) (by decide +kernel) hk1 hm1.df ((reg_of hm1 asp).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((reg_all hm1 akp (q := .rbp) (.head _)).trans hB.rbp)
      ((reg_all hm1 akp (q := .r15) (.tail _ (.tail _ (.head _)))).trans hB.r15)
      ((reg_all hm1 akp (q := .r12) (.tail _ (.head _))).trans hD.tk.r12),
      (reg_of hm1 adi).trans l056, (reg_of hm1 asi).trans l064, ?_⟩)
    rw [h0]
    exact ps_stk hpre hB.k0 hB.heap hf1 (fun q h => (hX q h).elim) hA.ps
  · have hlt : 0 < rgN m := by leaf_only hc1 [n064, n164, ite_self, andZ] [hrg64]
    have hf1 := frR hm1 hwf bww (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hin : ∀ q : BitVec 64, (∃ p ∈ [(0, 128, 136), (0, 160, 168)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (F m).toNat + 128 ≤ q.toNat ∧ q.toNat < (F m).toNat + 168 :=
      fun q h => inLim (by decide) h
    have hX : ∀ q : BitVec 64, (∃ p ∈ [(0, 128, 136), (0, 160, 168)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat := fun q h => by
      have := hin q h; omega_only [this, f1, f2]
    have hw : ∀ q : BitVec 64, (∃ p ∈ [(0, 128, 136), (0, 160, 168)], (F m).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (F m).toNat + p.2.2) → (∃ w ∈ [(96, 136)], (G m).toNat + w.1 ≤ q.toNat ∧
        q.toNat < (G m).toNat + w.2) ∨ q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := fun q h => by
      have := hin q h
      exact .inl ⟨(96, 136), .head _, by omega_only [this, f0, g3], by omega_only [this, f0, g3]⟩
    have hwd : ∀ o, o + 8 ≤ 5920 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym w457.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 5920) (by rw [brg]; rfl) rfl ho
    have hv : ∀ r ∈ [RegMm.mm4, .mm5, .mm6, .mm7], st1.data.zmms.get512 r = st.data.zmms.get512 r :=
      fun r hr => hm1.vregs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp bvk r hr))
    refine .done _ (.inl ⟨hpc1, fd_stk hpre hD hf1 hX [(96, 136)] hw (by decide +kernel) (by decide +kernel) hk1
      hm1.df ((reg_of hm1 bsp).trans ((eval_ptr rfl 32).trans (f32 m)))
      ((reg_all hm1 bkp (q := .rbp) (.head _)).trans hB.rbp)
      ((reg_all hm1 bkp (q := .r15) (.tail _ (.tail _ (.tail _ (.head _))))).trans hB.r15)
      ((reg_all hm1 bkp (q := .r12) (.tail _ (.tail _ (.head _)))).trans hD.tk.r12),
      vk_keep hA.vk hv (reg_all hm1 bkp (q := .r11) (.tail _ (.head _))), hlt, ?_, (reg_of hm1 b8).trans hr8,
      (reg_of hm1 b9).trans l156, (reg_of hm1 bdi).trans l056, (reg_of hm1 bsi).trans l064, ?_, ?_, ?_,
      ps_stk hpre hB.k0 hB.heap hf1 hX hA.ps⟩)
    · rw [reg_of hm1 bbx]; rfl
    · show word _ (G m + BitVec.ofNat 64 96) = _
      rw [← f_g m 96, hwd _ (by decide), show 96 + 32 = 128 from rfl, b128]
      exact hr8
    · show word _ (G m + BitVec.ofNat 64 128) = _
      rw [← f_g m 128, hwd _ (by decide), show 128 + 32 = 160 from rfl, b160]
      exact l156
    · rw [fwd_win hpre hf1 hw (lo := 176) (hi := 184) (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact .inl (by decide)) (by decide)
        (Nat.le_refl _) (Nat.le_refl _)]
      exact hA.w176

end

end X86.Pilot.NC35TurnRing0

end
