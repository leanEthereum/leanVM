module

public import X86.Pilot.StackOpenHead47Kit2
public import X86.Pilot.StackOpenWalksI

/-!
# `stack_open::open`'s head: the claims' block opened (`h47a`)

Walk `StackOpenWalksI.wA`: the null block refuted; the `Vec`'s header at frame 1264 (capacity `n + 1`, the block, length
0); RDI zero; with point claims to the collect's head (`At56 0`), without to cut 62.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksI X86.Code.F.Stack_open_open

@[expose] public section

section
variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
theorem headWs_le (m : MachineData) : ∀ p ∈ headWs m, p.1 + 8 ≤ 1088 := by
  intro p hp
  simp only [headWs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The point claims' count is below 512. -/
theorem clN_lt {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) : clN m + 1 ≤ 512 := by
  have := hpre.ck.max
  simp only [claimsOf, List.length_append, List.length_map, List.length_range, List.length_singleton] at this
  omega

omit [XHost] [AllocModel] in
theorem r8_eq (m : MachineData) : reg m .r8 = BitVec.ofNat 64 (clN m) := by
  simp only [clN, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The claims' block opened.** -/
theorem h47a {C : Callees} {K k : Nat} (hp : Placed code k) : H47a C K k := by
  intro m hpre st a
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPart hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := a.kp
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := clN_lt hpre
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hr12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 1296 := a.r12.trans (aG hpre 1264)
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := a.bd.rsp.trans (bG hpre)
  have h14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (clN m) := a.r14.trans (r8_eq m)
  have hm : Match E SA47 st.data := by match_with using [SA47] [hr12, hrsp] [hG, hal, h0, h8, hGa]
  have hc := a.cont
  rw [psOf_congr a.psb] at hc
  walk_keep hp wA hwf a.pc hm as st1 hm1 hc1 hpc1
  · exfalso
    cnd hc1
    exact a.blk.nz (BitVec.eq_of_toNat_eq hc1)
  all_goals
    cnd hc1
    ok_split wA_ok with kp0 cx0 di0 sp0 r120 l1312 l1304 l1296 ww0 rg0
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (SR m 1264 1288) :=
      (hm1.sameOutside_range hwf ww0 (r := 0) (sz := 5456) (lo := 1296) (hi := 1320) rfl (gN.mono (by decide))
        (by decide)).mono fun q h => inR_sr hpre h (by decide) (by decide) (by decide)
    have hsp1 : rspOf st1.data = B m := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp0]
      exact (eval_ptr rfl 32).trans (bG hpre).symm
    obtain ⟨hbd, hkp1, hps1, hl1⟩ := body_blk hpre a.bd a.kp a.blk (Y := SR m 1264 1288)
      (fun q h => sr_stk hpre (by decide) h) (hf1.mono fun q h => .inl h) hk1 hsp1 hm1.df (sr_sv hpre (by decide))
    have kw : ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 1264 ∨ 1288 ≤ o) →
        word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o h1 h2 =>
      word_sr hpre (Z := fun _ => False) hf1 (fun q h => .inl h) (fun _ h => h.elim) h1 h2
    have hcfg : CfgF m st1.data.dmem := CfgF.keepX a.cfg hf1 hk1 hl1
      (fun q h => cfgMiss_stk hpre a.cfg (sr_stk hpre (by decide) h)) (by
        intro o ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact kw _ (by decide) (by decide))
    have hrax : reg st1.data .rax = reg st.data .rax := reg_all hm1 kp0 (q := .rax) (by simp)
    have hcb : ClBlk m st1.data.dmem (reg st1.data .rax) 0 := by
      rw [hrax]
      refine ⟨blk_keep a.blk hk1 (hl1 _), fun i hi => absurd hi (Nat.not_lt_zero _), a.cm.congr fun o ho => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl <;> exact kw _ (by decide) (by decide)
    have hw : word st1.data.dmem (at' (B m) 1264) = BitVec.ofNat 64 (clN m + 1) := by
      have e := hm1.word hwf (r := 0) (sz := 5456) (o := 1296) (by rw [rg0]; rfl) rfl (by decide)
      rw [aG hpre]
      refine e.trans ?_
      rw [l1296]
      simp only [Sym.eval]
      rw [show E.regs .r14 = BitVec.ofNat 64 (clN m) from h14, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        addN]
    have hws : WordsAt st1.data.dmem (B m) (headWs m) := a.ws.keep hf1 fun p hp i hi =>
      sr_off hpre (by have := headWs_le m p hp; omega) hi (.inl (by have := headWs_le m p hp; omega))
    have hri : Alloc.RegInv st1.data.dmem := Reg0Alloc.regInv_same a.ri hl1 hk1
    have hpsb : ∀ q, PsBytes m.dmem (psP m) q → st1.data.dmem.get? q = m.dmem.get? q :=
      fun q hq => (hps1 q hq).trans (a.psb q hq)
    have hc1' : Cont (whole C m) (psOf m.dmem (psP m)) (whole C m) (psOf st1.data.dmem (psP m)) := by
      rw [psOf_congr hpsb]; exact hc
  · -- no point claims
    have hn : clN m = 0 := by
      have := hc1.1
      rw [show E.regs .r14 = BitVec.ofNat 64 (clN m) from h14, BitVec.toNat_ofNat] at this
      omega_only [this, hcl]
    refine .done _ (.inr ⟨hpc1, hbd, hcfg, ?_, (reg_all hm1 kp0 (q := .r14) (by simp)).trans a.r14,
      (reg_all hm1 kp0 (q := .rbx) (by simp)).trans a.rbx, by rw [hn]; exact hcb, hw, hws, hpsb, hkp1, hri,
      hc1'⟩)
    exact (reg_of hm1 di0).trans (by rw [hn]; rfl)
  · -- the collect
    have hn : 0 < clN m := by
      have := hc1.1
      rw [show E.regs .r14 = BitVec.ofNat 64 (clN m) from h14, BitVec.toNat_ofNat] at this
      omega_only [this, hcl]
    refine .done _ (.inl ⟨hpc1, hbd, hcfg, hn, (reg_of hm1 di0).trans rfl, ?_,
      (reg_all hm1 kp0 (q := .r14) (by simp)).trans a.r14, (reg_all hm1 kp0 (q := .rbx) (by simp)).trans a.rbx,
      (reg_of hm1 r120).trans ((eval_ptr rfl 1296).trans (aG hpre 1264).symm), hcb, hw, hws, hpsb, hkp1,
      hri, hc1'⟩)
    refine (reg_all hm1 kp0 (q := .r15) (by simp)).trans (a.r15.trans ?_)
    show reg m .rcx = reg m .rcx + BitVec.ofNat 64 (32 * 0)
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

end

end

end X86.Pilot.StackOpenHead
