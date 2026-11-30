module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Cfg.SpecWNC35Walks
public import X86.Cfg.SpecWNC35Div
public import X86.Pilot.NC35TurnPatT0
public import X86.Cfg.SpecWNC35BodyPre2
public import X86.Cfg.SpecWNC35BodyPre4
public import X86.Cfg.SpecWNC35BodyPre5
public import X86.Cfg.SpecWNC35BodyPre6
public import X86.Cfg.SpecWNC35BodyPre8
public import X86.Cfg.SpecWNC35BodyPre9
public import X86.Cfg.SpecWNC35BodyTask
import all X86.Pilot.NC35TurnWalks
import all X86.Pilot.NC35TurnPatTW

/-!
# `Terms::project`'s pool task, every step's writes confined: `NC35TurnPatT0`

`step284` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35TurnPatT0

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit
open X86.Pilot.NC35TurnKit2 X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnConst X86.Pilot.NC35TurnPatTM
open X86.Pilot.NC35TurnPatTC X86.Pilot.NC35TurnPatTW
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **From the patterns' loop head** to the first claim scan at claim 0. -/
theorem step284W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hP : BP m) {t h : Nat}
    {d0 : DataMem} {A : Alc} {p : Nat} (st : MachineState) (hL : L284 k m t h d0 A p st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => st'.pc = Host.addrOf (k + 297) ∧ Sc m t h d0 A p 0 st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hD := hL.fd
  have hB := hD.tk.bd
  have hk := hB.cf.kept
  have hlt := hL.lt
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmP, hnP⟩ := ro_map hP (o := .pats) trivial hk
  obtain ⟨hm5, hn5⟩ := ro_map hP (o := .terms) trivial hk
  have zP := (hP.ro .pats trivial (by simp only [oAt]; omega_only [hlt])).2.2.1
  have z5 := (hP.ro .terms trivial).2.2.1
  have aP5 := hP.ap .pats .terms trivial trivial (by decide) (by simp only [oAt]; omega_only [hlt])
  dsimp only [oAt] at zP z5 aP5 hmP hnP hm5 hn5
  unfold Apart at zP z5 aP5
  have ep := pat_nat hP hlt
  have hnP' := hnP
  unfold NoWrap at hnP'
  have h1p : 1048 * p + 1048 ≤ 1048 * paN m := by omega_only [hlt]
  have mP : Mapped st.data.dmem (pat m p) 24 := mapped_sub hmP hnP (by omega_only [ep]) (by omega_only [ep, h1p])
  have nP : NoWrap (pat m p) 24 := by unfold NoWrap; omega_only [ep, h1p, hnP']
  let E := Env.ofMachine st.data [(F m, 5920), (pat m p, 24), (tmP m, 72)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ⟨⟨hmF, hnF⟩, ⟨mP, nP⟩, ⟨hm5, hn5⟩, trivial⟩
      (.cons ?_ (.cons ?_ (.cons (fun _ h => absurd h List.not_mem_nil) .nil)))
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · unfold Apart; omega_only [zP, ep, h1p, f1, f2, g0, g1]
      · unfold Apart; omega_only [z5, f1, f2, g0, g1]
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl
      unfold Apart; omega_only [aP5, ep, h1p]
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hB.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hrbx := hL.rbx
  have hm : Match E S284 st.data := by
    match_with using [S284] [hrsp] [hal]
    all_goals first
      | exact alias_ld (r0 := 0) (r := 2) rfl hmF (by decide) rfl
          (by rw [show F m + BitVec.ofNat 64 48 = G m + BitVec.ofNat 64 16 from f_g m 16]; exact hB.cst.c16)
      | (show st.data.regs.get64 .rbx = _
         rw [hrbx, Env.base_eq rfl, BitVec.ofInt_ofNat, BitVec.add_zero])
  have hpw : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = ew m (pat m p) o := fun o ho => by
    rw [load_eq (r := 1) rfl mP ho]
    have := ro_w hpre hP (o := .pats) trivial hB (j := 1048 * p + o) (by dsimp only [oAt]; omega_only [h1p, ho])
    dsimp only [oAt] at this
    unfold ew pat
    rw [add_off]
    exact this
  have htw : ∀ o, o + 8 ≤ 72 → E.load 2 o 8 = ew m (tmP m) o := fun o ho => by
    rw [load_eq (r := 2) rfl hm5 ho]
    exact ro_w hpre hP (o := .terms) trivial hB (j := o) ho
  have hpc64 : pcN m p < 2 ^ 64 := (ew m (pat m p) 16).isLt
  ok_split w284_ok with arax arcx ardx arsi ardi ar9 ar13 arbx arsp akp avk a440 aww arg
  walk_openWX hp w284 hwf (allWithin_box w284 w284_w (r := 0) (lo := 0) (hi := 5920) rfl (by decide) (covF hpre)) hL.pc
      hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hsp1 : st1.data.regs.get64 .rsp = G m := (reg_of hm1 arsp).trans ((eval_ptr rfl 32).trans (f32 m))
  have hf1 := frR hm1 hwf aww (r := 0) rfl (by decide)
  have hin : ∀ q : BitVec 64, (∃ p ∈ [(0, 440, 448)], (F m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F m).toNat + p.2.2) → (F m).toNat + 440 ≤ q.toNat ∧ q.toNat < (F m).toNat + 448 :=
    fun q h => inLim (by decide) h
  have hX : ∀ q : BitVec 64, (∃ p ∈ [(0, 440, 448)], (F m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F m).toNat + p.2.2) → (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat := fun q h => by
    have := hin q h; omega_only [this, f1, f2]
  have hw : ∀ q : BitVec 64, (∃ p ∈ [(0, 440, 448)], (F m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (F m).toNat + p.2.2) → (∃ w ∈ [(408, 416)], (G m).toNat + w.1 ≤ q.toNat ∧
      q.toNat < (G m).toNat + w.2) ∨ q.toNat < (G m).toNat ∨ (G m).toNat + 5888 ≤ q.toNat := fun q h => by
    have := hin q h
    exact .inl ⟨(408, 416), .head _, by omega_only [this, f0, g3], by omega_only [this, f0, g3]⟩
  have hwin' : ∀ lo hi, hi ≤ 408 → ∀ w ∈ [((408 : Nat), (416 : Nat))], w.2 ≤ lo ∨ hi ≤ w.1 := fun lo hi hh w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact .inr hh
  have hcf1 := hB.cf.keep hf1 (sv_safe hpre hk fun q h => .inl (hX q h).2) hm1.df hk1
  have hkr : ∀ q ∈ [Reg64.rbp, .r10, .r11, .r12, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_all hm1 akp hq
  have hwd : ∀ o, o + 8 ≤ 5920 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym w284.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 5920) (by rw [arg]; rfl) rfl ho
  have hvk : ∀ r ∈ [RegMm.mm4, .mm5, .mm6, .mm7], st1.data.zmms.get512 r = st.data.zmms.get512 r := fun r hr =>
    hm1.vregs r (.reg r) (beq_iff_eq.mp (List.all_eq_true.mp avk r hr))
  refine .done _ ⟨hpc1, ⟨⟨fdb_gen hpre (FdB.of hD) hf1 (gx_stk hX hw) (by decide +kernel) (by decide +kernel) hk1
    hcf1 hsp1 ((hkr .rbp (.head _)).trans hB.rbp) ((hkr .r15 (by simp)).trans hB.r15), hlt,
    (fwd_win hpre hf1 hw (hwin' 384 392 (by decide)) (by decide) (Nat.le_refl _) (Nat.le_refl _)).trans hL.w384,
    (fwd_win hpre hf1 hw (hwin' 392 400 (by decide)) (by decide) (Nat.le_refl _) (Nat.le_refl _)).trans hL.w392,
    (fwd_win hpre hf1 hw (hwin' 376 384 (by decide)) (by decide) (Nat.le_refl _) (Nat.le_refl _)).trans hL.w376,
    (fwd_win hpre hf1 hw (hwin' 176 184 (by decide)) (by decide) (Nat.le_refl _) (Nat.le_refl _)).trans hL.w176,
    ?_, ps_stk hpre hB.k0 hB.heap hf1 hX hL.ps⟩,
    vk_keep hL.vk hvk (hkr .r11 (by simp)), (hkr .r12 (by simp)).trans hD.tk.r12, (hkr .r14 (by simp)).trans hL.r14,
    (hkr .r10 (by simp)).trans hL.r10, ?_, (reg_of hm1 ar13).trans hrbx, (reg_of hm1 arax).trans (hpw 8 (by decide)),
    ?_, (reg_of hm1 ardx).trans (htw 8 (by decide)), (reg_of hm1 arsi).trans (htw 16 (by decide)),
    (reg_of hm1 ardi).trans rfl, (reg_of hm1 ar9).trans hL.rax, Nat.zero_le _,
    fun i hi => absurd hi (Nat.not_lt_zero _)⟩⟩
  · show word _ (G m + BitVec.ofNat 64 408) = _
    rw [← f_g m 408, hwd _ (by decide), show 408 + 32 = 440 from rfl, a440]
    show BinOp.apply .add .W64 (E.regs .rax) (BitVec.ofNat 64 1) = _
    rw [show E.regs .rax = _ from hL.rax, inc_eval]
  · rw [reg_of hm1 arbx]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 1048) (E.regs .rbx) = _
    rw [show E.regs .rbx = _ from hrbx, pat_succ]
  · rw [reg_of hm1 arcx]
    show BinOp.apply .shl .W64 (E.load 1 16 8) (BitVec.ofNat 64 3) = _
    rw [hpw 16 (by decide), shl3]
    rfl

end

end X86.Pilot.NC35TurnPatT0

end
