module

public import X86.Pilot.NC35BodyPre4
import all X86.Pilot.NC35BodyWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): the runs' initialization loop's head

`A73` to the loop's head (91, `L91 0`): `posix_memalign`'s result checked, the runs' `Vec` (frame 1696) stored.
`L91 r`: runs `r' < r` initialized, R14 run `r`, R12 the runs left.
-/

namespace X86.Pilot.NC35BodyPre5

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_35 X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3

@[expose] public section

variable [AllocModel] [Host]

/-- **The initialization loop's head** (91) at run `r`. -/
structure L91 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (A : Alc) (r : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 91)
  fx : Fx m t d0 st
  ws : WordsAt st.data.dmem (G m) (T104 m t A)
  qh : QH m t d0 st.data.dmem A.qc A.qp
  rbx : st.data.regs.get64 .rbx = ew m (tmP m) 64
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (rgN m - r)
  r14 : st.data.regs.get64 .r14 = runA A r
  lt : r < rgN m
  heap : Heap m t d0 st.data.dmem A
  init : RunsInit st.data.dmem A.rp r

omit [AllocModel] [Host] in
theorem eax0 {x : BitVec 64} (h : x.toNat % 2 ^ 32 = 0) :
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) 0 = true := by
  have h32 : low .W32 x = 0 := BitVec.eq_of_toNat_eq (by rw [low, BitVec.toNat_setWidth]; exact h)
  simp only [CmpOp.apply, BinOp.apply, h32, BitVec.and_self]
  rfl

/-- **`posix_memalign`'s result checked**: to the loop's head at run 0. -/
theorem step73 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem}
    {qc qp rp : BitVec 64} (st : MachineState) (hA : A73 k m t d0 qc qp rp st) :
    Eventually (step1 Host.exe) (L91 k m t d0 ⟨qc, qp, rp⟩ 0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hF := hA.fx
  have hk := hF.k0.trans hF.kp
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  let E := Env.ofMachine st.data [(F m, 5920)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = F m + BitVec.ofNat 64 32 := by rw [rsp_fold, hF.rsp, f32]
  have hal : (F m).toNat % 2 ^ 5 = 0 := by omega_only [f0, g2, g3]
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  have l1728 : E.load 0 1728 8 = rp := by
    rw [load_eq (r := 0) rfl hmF (by decide), show F m + BitVec.ofNat 64 1728 = G m + BitVec.ofNat 64 1696 from
      f_g m 1696]
    exact hA.ws (1696, rp) (List.mem_append_right _ (List.mem_singleton_self _))
  have hrp' : E.load 0 1728 8 = BitVec.ofNat 64 rp.toNat := l1728.trans (toN _)
  have hrp0 : rp.toNat ≠ 0 := fun h => hA.rp0 (BitVec.eq_of_toNat_eq h)
  have hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (rgN m) := hA.rbx.trans (toN _)
  have hrg0 := hA.rg0
  have hrg64 : rgN m < 2 ^ 64 := (ew m (tmP m) 64).isLt
  have hrpl := rp.isLt
  walk_open hp w73 hwf hA.pc hm [hrp', hbx, andZ] [hrp0, hrg0, hrg64, hrpl] as st1 hm1 hc1 hpc1
  · have h := hc1.1
    change (!(CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (st.data.regs.get64 .rax) (st.data.regs.get64 .rax))
      0)) = true at h
    rw [eax0 hA.rax] at h
    exact absurd h (by simp)
  · ok_split w73_ok with a3cx a3r12 a3r14 a3sp a3kp a3w0 a3w1 a3w2 a3ww a3rg
    have hf1 := frR hm1 hwf a3ww (r := 0) rfl (by decide)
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
    have hlv : ∀ p, live st1.data.dmem p = live st.data.dmem p :=
      MallocKit.live_eq hf1 (fun i _ h => stk_reg hpre (hin _ h) (in_at AllocModel.base_nw (by assumption)))
    have hF1 := fx_walk hpre hF hf1 hin _ hw (by decide) hk1 hm1.df ((reg_of hm1 a3sp).trans
      ((eval_ptr rfl 32).trans (f32 m))) ((reg_all hm1 a3kp (q := .rbp) (.tail _ (.head _))).trans hF.rbp)
      ((reg_all hm1 a3kp (q := .r13) (.tail _ (.tail _ (.head _)))).trans hF.r13)
      ((reg_all hm1 a3kp (q := .r15) (.tail _ (.tail _ (.tail _ (.head _))))).trans hF.r15)
    have hq1 := qh_walk hpre hF hA.qh hf1 hin hk1
    have hw1 : ∀ o, o + 8 ≤ 5920 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym w73.S3.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 5920) (by rw [a3rg]; rfl) rfl ho
    have hbx1 : st1.data.regs.get64 .rbx = ew m (tmP m) 64 :=
      (reg_all hm1 a3kp (q := .rbx) (.head _)).trans hA.rbx
    refine .done _ ⟨hpc1, hF1, WordsAt.append (ws_keep hpre
      (WordsAt.sub hA.ws fun p hp => List.mem_append_left _ hp) hf1 _
      hw [64, 72, 80, 336, 368, 1112, 1120, 1128] rfl (by decide)) fun p hp => ?_, hq1, hbx1,
      (reg_of hm1 a3r12).trans (hA.rbx.trans (toN _)), ?_, Nat.pos_of_ne_zero hrg0,
      ⟨hq1.qcap, hq1.q63, hq1.qb, fun _ => nb_keep hA.rb hk1 (hlv _), hA.ral, fun h _ => hA.qr h,
        fun h => absurd h hrg0⟩,
      fun r hr => absurd hr (Nat.not_lt_zero _)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · show word _ (G m + BitVec.ofNat 64 1696) = _
        rw [← f_g m 1696, hw1 _ (by decide), show 1696 + 32 = 1728 from rfl, a3w0]; exact hA.rbx
      · show word _ (G m + BitVec.ofNat 64 1704) = _
        rw [← f_g m 1704, hw1 _ (by decide), show 1704 + 32 = 1736 from rfl, a3w1]; exact l1728
      · show word _ (G m + BitVec.ofNat 64 1712) = _
        rw [← f_g m 1712, hw1 _ (by decide), show 1712 + 32 = 1744 from rfl, a3w2]; rfl
    · rw [reg_of hm1 a3r14]
      show E.load 0 1728 8 = rp + BitVec.ofNat 64 (3136 * 0)
      rw [l1728, Nat.mul_zero, BitVec.add_zero]

end

end X86.Pilot.NC35BodyPre5
