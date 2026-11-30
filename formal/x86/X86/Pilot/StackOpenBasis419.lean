module

public import X86.Pilot.StackOpenBasis415
public import X86.Pilot.StackOpenBasis419Kit
public import X86.Pilot.StackOpenBasis385

/-!
# `stack_open::open`'s basis: the new claims' block holds `c` (`h419a`, 419 to 423)

Walk `w419c` (the block at RAX, region 1): the null panic refuted (`NewP.nz`), the block's word `c`, R15 the block.
The block is none at the base and outside the terms' blocks: `terms_keepY`, `Fix353.moveF`, `NewP.keep`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksN X86.Pilot.StackOpenWalksK X86.Code.F.Stack_open_open
  X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis309

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Cut 423**: the block at R15 holding `c`; R12 `c + 1`, R13 `1048 L`, R14 `L`. -/
structure At423 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 423)
  f : Fix353 C K m lam phi c st
  terms : TermsAt st.data.dmem (at' (B m) 304) (tAt m c 0)
  rbx : reg st.data .rbx = BitVec.ofNat 64 c
  rbp : reg st.data .rbp = slotP m st.data.dmem (c + 1)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (c + 1)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (1048 * patL m c)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (patL m c)
  pi : esAt st.data.dmem (at' (B m) 1264) 64 = piOf m c
  ne : ∀ j' < patL m c, patPi m c j' ≠ piOf m c
  cw : word st.data.dmem (reg st.data .r15) = BitVec.ofNat 64 c
  np : ∃ sb, BaseB C K m lam phi sb st ∧ NewP m sb.data.dmem st.data.dmem (at' (B m) 304) (reg st.data .r15)

omit [XHost] in
/-- **The new block through a change** keeping the patterns' header and block, the registry and data memory. -/
theorem NewP.keep {m : MachineData} {d0 d d' : DataMem} {a P : BitVec 64} (h : NewP m d0 d a P)
    (hv : VecAt d (at' a 24) 1048) (h24 : ∀ q, InRange (at' a 24) 24 q → d'.get? q = d.get? q)
    (hb : ∀ q, InBlk d (at' a 24) 1048 q → d'.get? q = d.get? q) (hl : ∀ q, live d' q = live d q)
    (hk : Kept d d') : NewP m d0 d' a P := by
  obtain ⟨hw, hp, hlen⟩ := hdr3 h24
  have hbl : InBlk d' (at' a 24) 1048 = InBlk d (at' a 24) 1048 := by unfold InBlk capAt; rw [hp, hw]
  have hpv : ∀ p, patV d' a p = patV d a p := fun p => by unfold patV; rw [hp]
  refine ⟨h.nz, by rw [hl]; exact h.lv, h.mp.of_kept hk, h.nw, h.ag, h.eN, h.sN, fun q hq => by
    rw [hbl]; exact h.pP q hq, fun p hpl q hq hx => ?_⟩
  rw [hlen] at hpl
  have hpB : ∀ q, InRange (patV d a p) 24 q → d'.get? q = d.get? q := fun q' hq' => hb q' (inR_shift (o := 1048 * p)
    (by unfold patV at hq'; exact hq') (by
      have := Nat.mul_le_mul_left 1048 (show p + 1 ≤ capAt d (at' a 24) by have := hv.le; omega); omega))
  obtain ⟨hw0, hp0, -⟩ := hdr3 hpB
  refine h.pC p hpl q hq ?_
  unfold InBlk capAt at hx ⊢
  rw [hpv, hp0, hw0] at hx
  exact hx

/-- **The block's word `c`**, to cut 423. -/
theorem h419a {C : Callees} {K k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre C K m) {lam : V}
    {phi : List V} {c : Nat} {st : MachineState} (a : At419 C K k m lam phi c st) :
    Eventually stepX (At423 C K k m lam phi c) st := by
  have fx := a.f.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  obtain ⟨sb, hb, np⟩ := a.np
  have ho := a.f.own
  have hpf := hb.pf
  have pN := np.nw
  unfold NoWrap at pN
  have aG1 := apart_G hpre (a := reg st.data .rax) (n := 8) (by decide) fun q h hs => by
    have h1 := stack_mE hpre hs
    rw [np.eN q h] at h1
    exact absurd h1 (by decide)
  unfold Apart at aG1
  let E := Env.ofMachine st.data [(G m, 5456), (reg st.data .rax, 8)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨gM.of_kept hk, gN⟩, ⟨np.mp, np.nw⟩] [hG, h0, h8, aG1]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have e1 : E.base 1 = reg st.data .rax := Env.base_eq rfl
  have hm : Match E S419 st.data := by
    match_with using [S419] [hrsp] [hG, hal, h0, h8, hGa]
  walk_keep hp w419c hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  · exfalso
    exact np.nz (BitVec.eq_of_toNat_eq hc1)
  ok_split w419c_ok with kp r15 sp m10 ww rg
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hY : SameOutside st.data.dmem st1.data.dmem (InRange (reg st.data .rax) 8) :=
    (hm1.sameOutside_within hwf ww).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      simp only [E, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact (inRange_iff (by omega)).mpr ⟨by simpa using h1, by simpa using h2⟩
  have hFr : ∀ q, ((mE m).dmem.get? q).isSome → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hs =>
    hY q fun hy => by rw [np.eN q hy] at hs; exact absurd hs (by decide)
  have kF : ∀ o, o + 8 ≤ 5424 → word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) :=
    fun o h => word_congr fun i hi => hFr _ (inStk_mE hpre (stkR hpre (o := o) (n := 8) h (inR hi)))
  have kR : ∀ o n, o + n ≤ 5424 → ∀ q, InRange (at' (B m) o) n q →
      st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun o n hn q hq => hFr q (inStk_mE hpre (stkR hpre hn hq))
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    GrowKit.live_of_same hY fun i hi hy => notIn_of_apart np.ag np.nw base_nw hy (inRange_add base_nw hi)
  have hcf1 : CallFrame (mE m) (B m) (svWs m) st1.data := fx.bd.cf.keep hY (fun p hp i hi hy => by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    have h1 : p.1 + 8 ≤ 5424 := by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have := inStk_mE hpre (stkR hpre (o := p.1) (n := 8) h1 (inR hi))
    rw [np.eN _ hy] at this
    exact absurd this (by decide)) hm1.df hk1
  have hsp1 : rspOf st1.data = B m := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp]
    exact (eval_ptr rfl 32).trans (bG hpre).symm
  have hA : ∀ q, InRange (at' (B m) 304) 80 q → st1.data.dmem.get? q = st.data.dmem.get? q := kR 304 80 (by decide)
  obtain ⟨hT, hO, hPF⟩ := terms_keepY a.terms ho hpf (hb.clOld hpre) rfl hY
    (fun q hy => ⟨.inl (np.sN q hy), np.pP q hy, fun p hp => np.pC p hp q hy⟩) hA hk1 hl1
  have h24 : ∀ q, InRange (at' (at' (B m) 304) 24) 24 q → st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hA q (inR_shift (o := 24) hq (by decide))
  have hpB : ∀ q, InBlk st.data.dmem (at' (at' (B m) 304) 24) 1048 q →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq => hY q fun hy => np.pP q hy hq
  have kb : ∀ q, InRange (at' (B m) 1128) 24 q ∨ InRange (at' (B m) 304) 24 q ∨ InRange (at' (B m) 352) 24 q →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    rcases hq with hq | hq | hq
    · exact kR 1128 24 (by decide) q hq
    · exact kR 304 24 (by decide) q hq
    · exact kR 352 24 (by decide) q hq
  have hri := Reg0Alloc.regInv_same fx.bd.ri hl1 hk1
  have hf' : SameOutside st.data.dmem st1.data.dmem fun q => WrC K m st.data.dmem q ∨ sb.data.dmem.get? q = none :=
    hY.mono fun q hy => .inr (np.sN q hy)
  have f1 := Fix353.moveF hpre a.f hb hf' (fun q _ h => hk1 q h) (fun q _ => hl1 q) hsp1 hcf1 hri
    (fun o ho' => kF o (by have := keepB_le ho'; omega)) (kF 8 (by decide)) (kF 136 (by decide))
    (kF 624 (by decide)) kb hO hPF
  have s1 := hb.since.step hf' (fun q _ h => hk1 q h) (fun q _ => hl1 q)
    (fun o ho' _ _ => kF o (by have := keepB_le ho'; omega)) (kF 136 (by decide)) (kF 624 (by decide)) kb
  have er15 : reg st1.data .r15 = reg st.data .rax := by
    show st1.data.regs.get64 .r15 = _
    rw [reg_of hm1 r15]; rfl
  refine .done _ ⟨hpc1, f1, hT, ?_, ?_, ?_, ?_, ?_, ?_, a.ne, ?_, ⟨sb, ⟨hb.fx, hb.own, s1, hPF⟩, ?_⟩⟩
  · exact (reg_all hm1 kp (q := .rbx) (by simp)).trans a.rbx
  · refine (reg_all hm1 kp (q := .rbp) (by simp)).trans (a.rbp.trans ?_)
    unfold slotP; rw [kF 296 (by decide)]
  · exact (reg_all hm1 kp (q := .r12) (by simp)).trans a.r12
  · exact (reg_all hm1 kp (q := .r13) (by simp)).trans a.r13
  · exact (reg_all hm1 kp (q := .r14) (by simp)).trans a.r14
  · rw [← a.pi]
    refine esAt_congr fun o ho' => ?_
    rw [atAdd]
    exact word_congr fun i hi => kR (1264 + o) 8 (by omega) _ (inR hi)
  · rw [er15]
    have := hm1.word hwf (r := 1) (sz := 8) (by rw [rg]; rfl) rfl (o := 0) (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, m10] at this
    rw [this]; exact a.rbx
  · rw [er15]
    exact np.keep ho.pats.vec h24 hpB hl1 hk1

end

end

end X86.Pilot.StackOpenBasis
