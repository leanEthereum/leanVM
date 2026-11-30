module

public import X86.Pilot.WitPH250

/-!
# `Witness::prove`'s head: `slot_weights` freed (walk `w259`, `free`, cut 259 to 265)

Walk `w259` (the stop at 266 needs `slot_weights`' capacity zero, refuted), `free(slot_weights)` by `hfCall`, cut
265 (`h265_of`): the word weights by their block (frame 128) and count, the blocks the cut owns.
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

/-- **Cut 265 from `free(slot_weights)`.** -/
theorem h265_of {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {p : BitVec 64} {st st1 st2 : MachineState} (a : M259 C R K k m seg rl p st)
    (h : CS m 8 st st1) {c : Nat} (hcap : capAt st.data.dmem (ab m 8224) = c) (hc : 64 * cn m ≤ c)
    (sb : NB m st.data.dmem (fw m st.data.dmem 8232) (c * 16))
    (pA : Apart p (cn m * 16) (fw m st.data.dmem 8232) (c * 16))
    (hP : NPs m st.data.dmem (fw m st.data.dmem 8232) (c * 16))
    (hf : SameOutside st1.data.dmem st2.data.dmem (FX (fw m st.data.dmem 8232) (c * 16) st1.data))
    (hko : ∀ q, ¬InRange (fw m st.data.dmem 8232) (c * 16) q → (st1.data.dmem.get? q).isSome →
      (st2.data.dmem.get? q).isSome)
    (hlvO : ∀ q, q ≠ fw m st.data.dmem 8232 → live st2.data.dmem q = live st1.data.dmem q)
    (bd2 : Body K m st2) (sep2 : ∃ dg, Sep K m dg st2.data.dmem)
    (hps : ∀ q, PsBytes st.data.dmem (psP m) q → st2.data.dmem.get? q = st.data.dmem.get? q)
    (hpc2 : st2.pc = Host.addrOf (k + 265))
    (hr : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14], st2.data.regs.get64 r = st.data.regs.get64 r)
    (r12 : st2.data.regs.get64 .r12 = BitVec.ofNat 64 (cn m)) : H265 C R K k m seg rl st2 := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have ck := a.ck
  have bd := ck.hk.bd
  have blk := ck.blk
  have hcp := cn_pos m
  obtain ⟨-, hcl⟩ := cn_le hpre
  have hn : 0 < c * 16 := by omega
  obtain ⟨obS, obO, obP⟩ := ck.ob
  have ePtr : ptrAt st.data.dmem (ab m 8224) = fw m st.data.dmem 8232 := by unfold fw ptrAt ab; rw [at_8]
  have eV : vb st.data.dmem (ab m 8224) = (fw m st.data.dmem 8232, c * 16) := by
    unfold vb; rw [ePtr, hcap]
  have kb : ∀ x ∈ keep96, 32 ≤ x ∧ x + 8 ≤ 87936 := by decide
  have kw : ∀ x ∈ keep96, word st2.data.dmem (G m + BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 x) :=
    fun x hx => hfWord hK hpre bd h sb.fr hf (by have := kb x hx; omega) (kb x hx).2
  have kf : ∀ x, 32 + x + 8 ≤ 87936 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x hx =>
    hfFw hK hpre bd h sb.fr hf (by omega) hx
  have hi : ∀ x, 32 ≤ x → x + 8 ≤ 87936 →
      word st2.data.dmem (G m + BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 x) := fun x h1 h2 =>
    hfWord hK hpre bd h sb.fr hf (by omega) h2
  -- the cut's other blocks apart from `slot_weights`'
  have aS : ∀ r ∈ [vb st.data.dmem (ab m 1440), vb st.data.dmem (ab m 1464)], r.2 ≠ 0 →
      Apart r.1 r.2 (fw m st.data.dmem 8232) (c * 16) := by
    intro r hr hr0
    have := (List.pairwise_cons.mp (List.pairwise_cons.mp obS).2).1 r hr (by rw [eV]; simp only; omega) hr0
    rw [eV] at this
    exact this.symm
  have aO : ∀ o ∈ old m st.data.dmem, o.2 ≠ 0 → Apart o.1 o.2 (fw m st.data.dmem 8232) (c * 16) := by
    intro o ho ho0
    have := obO (vb st.data.dmem (ab m 8224)) (by simp) o ho (by rw [eV]; simp only; omega) ho0
    rw [eV] at this
    exact this.symm
  -- the claim
  obtain ⟨cp, cw, cmu⟩ := ck.kp.claim
  have cp' : OwnV m st.data.dmem (at' (B m) 1440) _ := cp
  have cw' : OwnV m st.data.dmem (at' (at' (B m) 1440) 24) _ := cw
  have e1464 : at' (at' (B m) 1440) 24 = G m + BitVec.ofNat 64 1496 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have e1488 : at' (at' (B m) 1440) 48 = G m + BitVec.ofNat 64 1520 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [aG] at cp'
  rw [e1464] at cw'
  have own : ∀ v xs, 32 ≤ v → v + 24 ≤ 87936 →
      vb st.data.dmem (G m + BitVec.ofNat 64 v) ∈ [vb st.data.dmem (ab m 1440), vb st.data.dmem (ab m 1464)] →
      OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs → OwnV m st2.data.dmem (G m + BitVec.ofNat 64 v) xs :=
    fun v xs h1 h2 hv hO => hfOwn hK hpre h hn sb.nw hf hlvO hO
      (fun x hx => hi _ (by omega) (by rcases hx with rfl | rfl | rfl <;> omega))
      fun hc0 => aS _ hv (by simp only [vb]; omega)
  -- the word weights' block
  have pne : p ≠ fw m st.data.dmem 8232 := fun he => by
    have := pA; rw [he] at this; unfold Apart at this; omega
  have bS : ∀ i < cn m * 16, st2.data.dmem.get? (p + BitVec.ofNat 64 i) = st.data.dmem.get? (p + BitVec.ofNat 64 i) :=
    fun i hi' => hfSame hK hpre h hf (blk.map i hi') (not_inRange_of_apart pA blk.nw sb.nw hi')
      (fresh_stk hK hpre (blk.fr i hi')) (not_inRange_of_apart blk.g blk.nw base_nw hi')
  have w128 : fw m st2.data.dmem 128 = p := (kf 128 (by decide)).trans a.w128
  have ecn : (cnt m).toNat = cn m := by
    unfold cnt cn; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold cn at hcl; omega)]
  refine ⟨hpc2, hkFree hK hpre ck.hk h hn sb.nw hf hlvO bd2 sep2 hps kw aO (hr .rbp (by simp)),
    hfTr hK hpre h hn hP hps hko hlvO ck.tr, ⟨(kf 544 (by decide)).trans ck.kp.o544,
    (kf 536 (by decide)).trans ck.kp.t536, ?_, ?_, ?_⟩, (hr .rbx (by simp)).trans ck.rbx,
    (hr .r14 (by simp)).trans ck.r14, r12, (hr .r13 (by simp)).trans ck.r13, ?_, ?_⟩
  · show OwnV m st2.data.dmem (at' (B m) 1440) _
    rw [aG]; exact own _ _ (by decide) (by decide) (by simp [aG]) cp'
  · show OwnV m st2.data.dmem (at' (at' (B m) 1440) 24) _
    rw [e1464]; exact own _ _ (by decide) (by decide) (by simp [aG]) cw'
  · rw [← cmu]
    show esAt st2.data.dmem (at' (at' (B m) 1440) 48) 16 = esAt st.data.dmem (at' (at' (B m) 1440) 48) 16
    rw [e1488]
    refine StackOpenHead.esAt_congr fun x hx => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hi _ (by omega) (by omega)
  · rw [w128]
    refine ⟨⟨Nat.le_refl _, by rw [ecn]; omega, fun _ => ?_, ?_⟩, fun _ => by rw [ecn]; exact blk.fr⟩
    · rw [ecn]
      refine ⟨blk.ne, ?_, fun i hi' => by rw [bS i hi']; exact blk.map i hi', blk.nw, blk.g⟩
      rw [hlvO _ pne, hcWalkLive hK hpre h]; exact blk.lv
    · rw [ecn]
      have eq := blkSame (n := cn m) fun i hi => bS i (by omega)
      apply List.ext_getElem (by
        simp only [esAt, List.length_map, List.length_range]; exact (wwL_length m seg rl).symm)
      intro i h1 h2
      simp only [esAt, List.getElem_map, List.getElem_range]
      rw [eq i (by simp [esAt] at h1; omega), a.wr i (by simp [esAt] at h1; omega)]
      unfold wwL
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  · rw [old_eq fun o ho => kf o (by rcases ho with rfl | rfl | rfl | rfl <;> decide),
      vb_fw (kf 1440 (by decide)) (kf 1448 (by decide)), vb_fw (kf 1464 (by decide)) (kf 1472 (by decide)), w128,
      ecn]
    exact (OwnB.sub ⟨obS, obO, obP⟩ ((List.sublist_cons_self _ _).cons_cons _)).keep hps

/-- **`slot_weights` freed** (259 to 265). -/
theorem s259 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K)
    (hfree : Spec (Labels.label "free") FreePre FreePost) {m : MachineData} (hpre : Pre C R K m) {seg rl : List V}
    {p : BitVec 64} {st : MachineState} (a : M259 C R K k m seg rl p st) :
    Eventually stepX (H265 C R K k m seg rl) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have ck := a.ck
  have bd := ck.hk.bd
  have hcp := cn_pos m
  obtain ⟨c, hcap, hc, sb, pA, hP⟩ := ckSw ck
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 265)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hm : Match E S259 st.data := by match_with using [S259] [hrsp] [hg, h0, h8, a1, a2, hga]
  have hld : ∀ o, o + 8 ≤ 87936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl gM ho
  have hcw : E.load 0 8256 8 ≠ 0#64 := fun he => by
    rw [hld 8256 (by decide)] at he
    have : capAt st.data.dmem (ab m 8224) = 0 := by
      unfold capAt ab; rw [aG]; show (word st.data.dmem (G m + BitVec.ofNat 64 8256)).toNat = 0; rw [he]; rfl
    omega
  walk_keep hp w259 hwf a.pc hm as st1 hm1 hc1 hpc1
  · exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hcw] at hc1
  ok_split w259_ok with kp di sp r12 l24 ww rg
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 8) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 32) rfl (gN.mono (by decide))
      (by decide)
  have h : CS m 8 st st1 :=
    ⟨(reg_of hm1 sp).trans (eval_ptr rfl 24), hm1.kept hwf, hf1, hm1.df, by decide, by decide⟩
  have hdi : reg st1.data .rdi = fw m st.data.dmem 8232 := (reg_of hm1 di).trans ck.r15
  have hr : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr => reg_all hm1 kp (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp)
  refine hfCall hK hfree hpre bd ck.hk.sep h (by omega) hdi sb.ne sb.lv sb.map sb.nw sb.g sb.fr hP hpc1
    fun st2 hpc2 hsp2 hf hko hlvO hcs2 bd2 sep2 hps => .done _ ?_
  refine h265_of hK hpre a h hcap hc sb pA hP hf hko hlvO bd2 sep2 hps hpc2
    (fun r hr' => (hcs2 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl <;> rfl)).trans (hr r hr')) ?_
  rw [hcs2 .r12 rfl]
  exact (reg_of hm1 r12).trans a.rdx

end

end

end X86.Pilot.WitPHead
