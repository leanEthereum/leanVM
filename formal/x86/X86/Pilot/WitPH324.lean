module

public import X86.Pilot.WitPH265
public import X86.Pilot.WitPHWalks324

/-!
# `Witness::prove`'s head: the slices freed (walk `w324`, `free`, cut 324 to 328)

Walk `w324` (the skip to `dot` needs no chunk, refuted), `free(slices)` by `hfCall`, cut 328 (`h328_of`): the
words, the word weights, the claim and their blocks kept.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt PsBytes)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Cut 328 from `free(slices)`.** -/
theorem h328_of {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 st2 : MachineState} (a : H324 C R K k m seg rl st) (h : CS m 8 st st1)
    (hf : SameOutside st1.data.dmem st2.data.dmem (FX (reg st.data .r13) ((cnt m).toNat * 16) st1.data))
    (hko : ∀ q, ¬InRange (reg st.data .r13) ((cnt m).toNat * 16) q → (st1.data.dmem.get? q).isSome →
      (st2.data.dmem.get? q).isSome)
    (hlvO : ∀ q, q ≠ reg st.data .r13 → live st2.data.dmem q = live st1.data.dmem q)
    (bd2 : Body K m st2) (sep2 : ∃ dg, Sep K m dg st2.data.dmem)
    (hps : ∀ q, PsBytes st.data.dmem (psP m) q → st2.data.dmem.get? q = st.data.dmem.get? q)
    (hpc2 : st2.pc = Host.addrOf (k + 328))
    (hr : ∀ r ∈ [Reg64.rbx, .rbp, .r15], st2.data.regs.get64 r = st.data.regs.get64 r) :
    H328 C R K k m seg rl st2 := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have bd := a.hk.bd
  have sl := a.sl
  have hc := ecnt (cn_le hpre).2
  have hcp := cn_pos m
  have hn : 0 < (cnt m).toNat * 16 := by rw [hc]; omega
  obtain ⟨obA, obP, ob1⟩ := a.ob.head
  have kb : ∀ x ∈ keep96, 32 ≤ x ∧ x + 8 ≤ 87936 := by decide
  have kw : ∀ x ∈ keep96, word st2.data.dmem (G m + BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 x) :=
    fun x hx => hfWord hK hpre bd h sl.fr hf (by have := kb x hx; omega) (kb x hx).2
  have kf : ∀ x, 32 + x + 8 ≤ 87936 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x hx =>
    hfFw hK hpre bd h sl.fr hf (by omega) hx
  have hi : ∀ x, 32 ≤ x → x + 8 ≤ 87936 →
      word st2.data.dmem (G m + BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 x) := fun x h1 h2 =>
    hfWord hK hpre bd h sl.fr hf (by omega) h2
  -- the cut's other blocks apart from the slices'
  have aR : ∀ r ∈ ob328 m st.data.dmem, r.2 ≠ 0 → Apart r.1 r.2 (reg st.data .r13) ((cnt m).toNat * 16) :=
    fun r hr' hr0 => (obA r (List.mem_append_left _ hr') (by omega) hr0).symm
  have aO : ∀ o ∈ old m st.data.dmem, o.2 ≠ 0 → Apart o.1 o.2 (reg st.data .r13) ((cnt m).toNat * 16) :=
    fun o ho ho0 => (obA o (List.mem_append_right _ ho) (by omega) ho0).symm
  -- the claim
  obtain ⟨cp, cw, cmu⟩ := a.kp.kp.claim
  have cp' : OwnV m st.data.dmem (at' (B m) 1440) _ := cp
  have cw' : OwnV m st.data.dmem (at' (at' (B m) 1440) 24) _ := cw
  have e1464 : at' (at' (B m) 1440) 24 = G m + BitVec.ofNat 64 1496 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have e1488 : at' (at' (B m) 1440) 48 = G m + BitVec.ofNat 64 1520 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [aG] at cp'
  rw [e1464] at cw'
  have own : ∀ v xs, 32 ≤ v → v + 24 ≤ 87936 → vb st.data.dmem (G m + BitVec.ofNat 64 v) ∈ ob328 m st.data.dmem →
      OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs → OwnV m st2.data.dmem (G m + BitVec.ofNat 64 v) xs :=
    fun v xs h1 h2 hv hO => hfOwn hK hpre h hn sl.nw hf hlvO hO
      (fun x hx => hi _ (by omega) (by rcases hx with rfl | rfl | rfl <;> omega))
      fun hc0 => aR _ hv (by simp only [vb]; omega)
  -- the word weights' block
  have wws := a.kp.wws
  have wA : (fw m st.data.dmem 416).toNat * 16 ≠ 0 → Apart (fw m st.data.dmem 128)
      ((fw m st.data.dmem 416).toNat * 16) (reg st.data .r13) ((cnt m).toNat * 16) :=
    aR (fw m st.data.dmem 128, (fw m st.data.dmem 416).toNat * 16) (by simp [ob328])
  refine ⟨hpc2, hkFree hK hpre a.hk h hn sl.nw hf hlvO bd2 sep2 hps kw aO (hr .rbp (by simp)),
    hfTr hK hpre h hn obP hps hko hlvO a.tr, ⟨⟨(kf 544 (by decide)).trans a.kp.kp.o544,
    (kf 536 (by decide)).trans a.kp.kp.t536, ?_, ?_, ?_⟩, ?_, (kf 120 (by decide)).trans a.kp.n120,
    (hr .rbx (by simp)).trans a.kp.rbx⟩, ?_, (hr .r15 (by simp)).trans a.r15, ?_⟩
  · show OwnV m st2.data.dmem (at' (B m) 1440) _
    rw [aG]; exact own _ _ (by decide) (by decide) (by simp [ob328, aG]) cp'
  · show OwnV m st2.data.dmem (at' (at' (B m) 1440) 24) _
    rw [e1464]; exact own _ _ (by decide) (by decide) (by simp [ob328, aG]) cw'
  · rw [← cmu]
    show esAt st2.data.dmem (at' (at' (B m) 1440) 48) 16 = esAt st.data.dmem (at' (at' (B m) 1440) 48) 16
    rw [e1488]
    refine StackOpenHead.esAt_congr fun x hx => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hi _ (by omega) (by omega)
  · rw [kf 416 (by decide), kf 128 (by decide), kf 424 (by decide)]
    refine ownS_keep wws (fun i hi' => ?_) fun h0' => ?_
    · have hc0 : (fw m st.data.dmem 416).toNat ≠ 0 := by omega
      obtain ⟨-, -, wM, wN, wG⟩ := wws.1.own hc0
      exact hfSame hK hpre h hf (wM i hi') (not_inRange_of_apart (wA (by omega)) wN sl.nw hi')
        (fresh_stk hK hpre (wws.2 hc0 i hi')) (not_inRange_of_apart wG wN base_nw hi')
    · obtain ⟨-, -, -, wN, -⟩ := wws.1.own h0'
      have hne : fw m st.data.dmem 128 ≠ reg st.data .r13 := fun he => by
        have := wA (by omega); rw [he] at this; unfold Apart at this; omega
      rw [hlvO _ hne, hcWalkLive hK hpre h]
  · show OwnV m st2.data.dmem (at' (B m) 8224) _
    have wd : OwnV m st.data.dmem (at' (B m) 8224) _ := a.words
    rw [aG] at wd ⊢
    exact own _ _ (by decide) (by decide) (by simp [ob328, aG]) wd
  · unfold ob328
    rw [old_eq fun o ho => kf o (by rcases ho with rfl | rfl | rfl | rfl <;> decide),
      vb_fw (kf 8224 (by decide)) (kf 8232 (by decide)), vb_fw (kf 1440 (by decide)) (kf 1448 (by decide)),
      vb_fw (kf 1464 (by decide)) (kf 1472 (by decide)), kf 128 (by decide), kf 416 (by decide)]
    exact ob1.keep hps

/-- **The slices freed** (324 to 328). -/
theorem s324 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K)
    (hfree : Spec (Labels.label "free") FreePre FreePost) : HStep C R K (H324 C R K k) (H328 C R K k) := by
  intro m hpre seg rl st a
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.hk.bd
  have sl := a.sl
  have hc := ecnt (cn_le hpre).2
  have hcp := cn_pos m
  obtain ⟨-, obP, -⟩ := a.ob.head
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 328)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hr15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 8256 := a.r15.trans (aG m 8224)
  have hm : Match E S324c st.data := by match_with using [S324c] [hrsp, hr15] [hg, h0, h8, a1, a2, hga]
  have hr12 : E.regs .r12 = cnt m := a.r12
  have hc0 : cnt m ≠ 0#64 := fun he => by
    have := congrArg BitVec.toNat he
    rw [hc] at this
    simp at this
    omega
  have hand : BinOp.apply .and .W64 (cnt m) (cnt m) = cnt m := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  walk_keep hp w324c hwf a.pc hm as st1 hm1 hc1 hpc1
  · exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hr12] at hc1
    rw [hand] at hc1
    exact hc0 hc1
  ok_split w324c_ok with kp di sp r15 l24 ww rg
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 8) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 32) rfl (gN.mono (by decide))
      (by decide)
  have h : CS m 8 st st1 :=
    ⟨(reg_of hm1 sp).trans (eval_ptr rfl 24), hm1.kept hwf, hf1, hm1.df, by decide, by decide⟩
  have hr : ∀ r ∈ [Reg64.rbx, .rbp], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr => reg_all hm1 kp (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp)
  refine hfCall hK hfree hpre bd a.hk.sep h (by rw [hc]; omega) (reg_of hm1 di) sl.ne sl.lv sl.map sl.nw sl.g sl.fr
    obP hpc1 fun st2 hpc2 hsp2 hf hko hlvO hcs2 bd2 sep2 hps => .done _ ?_
  refine h328_of hK hpre a h hf hko hlvO bd2 sep2 hps hpc2 fun r hr' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl
  · exact (hcs2 .rbx rfl).trans (hr .rbx (by simp))
  · exact (hcs2 .rbp rfl).trans (hr .rbp (by simp))
  · exact (hcs2 .r15 rfl).trans ((reg_of hm1 r15).trans (eval_ptr rfl 8256 |>.trans hr15.symm))

end

end

end X86.Pilot.WitPHead
