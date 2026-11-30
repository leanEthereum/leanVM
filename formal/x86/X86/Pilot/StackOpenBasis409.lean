module

public import X86.Pilot.StackOpenBasis400Push
public import X86.Pilot.StackOpenBasis385
public import X86.Pilot.StackOpenWalksM
public import X86.Pilot.StackOpenBasis309Dat

/-!
# `stack_open::open`'s basis: the push's store (`h409`, 409 to 442)

Cut `At409 c j`: pattern `j` matched claim `c`'s `pi`, its claims' header at R15 with room, R14 its length. Walk
`w409`: `c` stored at the slot, the length plus one. The two written words are in the patterns' block and pattern `j`'s
claims' block (`pat_push`); `Fix353` from the base (`Fix353.moveF`); the model by `addPattern_hit` (`tAt_hit`).
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksM X86.Code.F.Stack_open_open X86.Pilot.StackOpenHead
  X86.Pilot.StackOpenBasis309

@[expose] public section

/-- **A match in the model**: claim `c` pushed on pattern `j`. -/
theorem tAt_hit [XHost] {m : MachineData} {c j : Nat} (hj : j < patL m c) (ne : ∀ j' < j, patPi m c j' ≠ piOf m c)
    (hit : patPi m c j = piOf m c) : tAt m (c + 1) 0 = pushCl (tAt m c 0) j c := by
  simp only [tAt, termsAt, pushCl]
  rw [patsTo_succ, show eqPart _ _ 0 6 = piOf m c from rfl, addPattern_hit hj ne hit]

section
variable [XHost] [AllocModel]

/-- **Cut 409**: pattern `j` is claim `c`'s, its claims' header at R15 with room, R14 its length. -/
structure At409 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c j : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 409)
  f : Fix353 C K m lam phi c st
  terms : TermsAt st.data.dmem (at' (B m) 304) (tAt m c 0)
  rbx : reg st.data .rbx = BitVec.ofNat 64 c
  rbp : reg st.data .rbp = slotP m st.data.dmem (c + 1)
  r12 : reg st.data .r12 = word st.data.dmem (at' (B m) 336)
  rdi : reg st.data .rdi = BitVec.ofNat 64 (c + 1)
  r15 : reg st.data .r15 = patV st.data.dmem (at' (B m) 304) j
  r14 : reg st.data .r14 = BitVec.ofNat 64 (lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
  jl : j < patL m c
  ne : ∀ j' < j, patPi m c j' ≠ piOf m c
  hit : patPi m c j = piOf m c
  room : lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) <
    capAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j)

/-- **The push's store**, to cut 442. -/
theorem h409 {C : Callees} {K k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre C K m) {lam : V}
    {phi : List V} {c j : Nat} {st : MachineState} (a : At409 C K k m lam phi c j st) :
    Eventually stepX (At442 C K k m lam phi c) st := by
  have fx := a.f.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  have hcl := nt_le hpre
  have hc := a.f.lt
  have hLc := patsTo_len_le (claimsOf m) c
  have hjL := a.jl
  have hL' : patL m c ≤ c := hLc
  have ho := a.f.own
  have np : lenAt st.data.dmem (at' (at' (B m) 304) 24) = patL m c := a.terms.np
  have hjP : j < lenAt st.data.dmem (at' (at' (B m) 304) 24) := by omega
  have hpl := ho.pats.vec.le
  have hcP : capAt st.data.dmem (at' (at' (B m) 304) 24) ≠ 0 := by omega
  obtain ⟨-, -, pM, pN, -, -⟩ := ho.pats.vec.own hcP
  have pN' := pN
  unfold NoWrap at pN'
  have oJ : OwnV m st.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8 := ho.patCl j hjP
  have hroom := a.room
  have hjl := oJ.vec.le
  have hcJ : capAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) ≠ 0 := by omega
  obtain ⟨-, -, jM, jN, -, -⟩ := oJ.vec.own hcJ
  have jN' := jN
  unfold NoWrap at jN'
  have hjc := oJ.vec.capOk
  obtain ⟨sb, hb⟩ := a.f.base
  have hpf := hb.pf
  -- the header and the slot
  have hpb : 1048 * j + 1048 ≤ capAt st.data.dmem (at' (at' (B m) 304) 24) * 1048 := by
    have := Nat.mul_le_mul_left 1048 (show j + 1 ≤ capAt st.data.dmem (at' (at' (B m) 304) 24) by omega); omega
  have ePV : (patV st.data.dmem (at' (B m) 304) j).toNat =
      (ptrAt st.data.dmem (at' (at' (B m) 304) 24)).toNat + 1048 * j := toNat_add_ofNat _ _ (by omega)
  have eS : (at' (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
      (8 * lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))).toNat =
      (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j)).toNat +
        8 * lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) := toNat_add_ofNat _ _ (by omega)
  obtain ⟨hM, hN⟩ := part_ok pM pN (Kept.refl _) (b := patV st.data.dmem (at' (B m) 304) j) (n := 24)
    (by omega) (by omega)
  obtain ⟨sM, sN⟩ := part_ok jM jN (Kept.refl _) (b := at' (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
    (8 * lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))) (n := 8) (by omega) (by omega)
  have inH : ∀ q, InRange (patV st.data.dmem (at' (B m) 304) j) 24 q →
      InBlk st.data.dmem (at' (at' (B m) 304) 24) 1048 q := fun q hq =>
    inR_shift (o := 1048 * j) hq (by omega)
  have inS : ∀ q, InRange (at' (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
      (8 * lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))) 8 q →
      InBlk st.data.dmem (patV st.data.dmem (at' (B m) 304) j) 8 q := fun q hq =>
    inR_shift (o := 8 * lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j)) hq (by omega)
  have aG1 := apart_G hpre (a := patV st.data.dmem (at' (B m) 304) j) (n := 24) (by decide) fun q h hs => by
    have h1 := stack_mE hpre hs
    rw [(ho.pats.blk (inH q h)).2.1] at h1
    exact absurd h1 (by decide)
  have aG2 := apart_G hpre (a := at' (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
      (8 * lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))) (n := 8) (by decide) fun q h hs => by
    have h1 := stack_mE hpre hs
    rw [(oJ.blk (inS q h)).2.1] at h1
    exact absurd h1 (by decide)
  have a12 : Apart (patV st.data.dmem (at' (B m) 304) j) 24
      (at' (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
        (8 * lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))) 8 :=
    apart_nb (by decide) (by decide) fun q h1 h2 => hpf.clP j hjP q (inS q h2) (inH q h1)
  unfold Apart at aG1 aG2 a12
  let E := Env.ofMachine st.data [(G m, 5456), (patV st.data.dmem (at' (B m) 304) j, 24),
    (at' (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
      (8 * lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j)), 8)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨gM.of_kept hk, gN⟩, ⟨hM, hN⟩, ⟨sM, sN⟩] [hG, h0, h8, ePV, eS, aG1, aG2, a12]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have e1 : E.base 1 = patV st.data.dmem (at' (B m) 304) j := Env.base_eq rfl
  have e2 : E.base 2 = at' (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
      (8 * lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j)) := Env.base_eq rfl
  have L18 : E.load 1 8 8 = ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) := by
    rw [load_eq (r := 1) rfl hM (by decide)]; rfl
  have er14 : E.regs .r14 = BitVec.ofNat 64 (lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j)) := a.r14
  have hm : Match E S409 st.data := by
    match_with using [S409] [hrsp] [hG, hal, h0, h8, hGa, ePV, eS]
    · rw [e1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; exact a.r15
    · simp only [Sym.eval]
      rw [L18, er14, e2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
        show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, mulN]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [Nat.mul_comm]
  walk_keep hp w409 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w409_ok with kp0 r140 sp0 m116 m20 ww0 rg0
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  -- the written bytes
  have hY : SameOutside st.data.dmem st1.data.dmem fun q =>
      InRange (at' (patV st.data.dmem (at' (B m) 304) j) 16) 8 q ∨
        InRange (at' (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
          (8 * lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))) 8 q :=
    (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [E, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inl ((inR_at (N := 24) (by omega) (by decide) (by decide)).mpr ⟨h1, h2⟩)
      · simp only [E, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr ((inRange_iff (by rw [eS]; omega)).mpr ⟨by simpa using h1, by simpa using h2⟩)
  have hYn : ∀ q, (InRange (at' (patV st.data.dmem (at' (B m) 304) j) 16) 8 q ∨
      InRange (at' (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
        (8 * lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))) 8 q) →
      (mE m).dmem.get? q = none ∧ sb.data.dmem.get? q = none ∧ ¬InRange base size q := fun q hy => by
    rcases hy with hy | hy
    · have h1 : InBlk st.data.dmem (at' (at' (B m) 304) 24) 1048 q :=
        inH q (inR_shift (o := 16) hy (by decide))
      exact ⟨(ho.pats.blk h1).2.1, hpf.pats q h1, (ho.pats.blk h1).2.2⟩
    · exact ⟨(oJ.blk (inS q hy)).2.1, hpf.cl j hjP q (inS q hy), (oJ.blk (inS q hy)).2.2⟩
  have hFr : ∀ q, InStk K m q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hs => hY q fun hy => by
    have := inStk_mE hpre hs
    rw [(hYn q hy).1] at this
    exact absurd this (by decide)
  have kF : ∀ o, o + 8 ≤ 5424 → word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) :=
    fun o h => word_congr fun i hi => hFr _ (stkR hpre (o := o) (n := 8) h (inR hi))
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    GrowKit.live_of_same hY fun i hi hy => (hYn _ hy).2.2 (inRange_add base_nw hi)
  -- the two words
  have W16 : word st1.data.dmem (at' (patV st.data.dmem (at' (B m) 304) j) 16) =
      BitVec.ofNat 64 (lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j) + 1) := by
    rw [hm1.word hwf (r := 1) (sz := 24) (by rw [rg0]; rfl) rfl (o := 16) (by decide), m116]
    simp only [Sym.eval]
    rw [er14]; exact addN _ _
  have W0 : word st1.data.dmem (at' (ptrAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))
      (8 * lenAt st.data.dmem (patV st.data.dmem (at' (B m) 304) j))) = BitVec.ofNat 64 c := by
    have := hm1.word hwf (r := 2) (sz := 8) (by rw [rg0]; rfl) rfl (o := 0) (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, m20] at this
    rw [this]; exact a.rbx
  -- the terms
  have hA : ∀ q, InRange (at' (B m) 304) 80 q → ((mE m).dmem.get? q).isSome := fun q hq =>
    inStk_mE hpre (stkR hpre (o := 304) (n := 80) (by decide) hq)
  have hpl' : j < (tAt m c 0).patterns.length := hjL
  obtain ⟨hT, hO, hPF⟩ := pat_push a.terms ho hpf (hb.clOld hpre) rfl hpl' hroom (by omega) hA hY hk1 hl1 W16 W0
  have hcf1 : CallFrame (mE m) (B m) (svWs m) st1.data := fx.bd.cf.keep hY (fun p hp i hi hy => by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    have h1 : p.1 + 8 ≤ 5424 := by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have := inStk_mE hpre (stkR hpre (o := p.1) (n := 8) h1 (inR hi))
    rw [(hYn _ hy).1] at this
    exact absurd this (by decide)) hm1.df hk1
  have hsp1 : rspOf st1.data = B m := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp0]
    exact (eval_ptr rfl 32).trans (bG hpre).symm
  have f1 := Fix353.moveF hpre a.f hb (hY.mono fun q hy => .inr (hYn q hy).2.1) (fun q _ h => hk1 q h)
    (fun q _ => hl1 q) hsp1 hcf1 (Reg0Alloc.regInv_same fx.bd.ri hl1 hk1)
    (fun o ho => kF o (by have := keepB_le ho; omega)) (kF 8 (by decide)) (kF 136 (by decide))
    (kF 624 (by decide)) (fun q hq => hFr q (by
      rcases hq with hq | hq | hq
      · exact stkR hpre (o := 1128) (n := 24) (by decide) hq
      · exact stkR hpre (o := 304) (n := 24) (by decide) hq
      · exact stkR hpre (o := 352) (n := 24) (by decide) hq)) hO hPF
  refine .done _ ⟨hpc1, f1, by rw [tAt_hit hjL a.ne a.hit]; exact hT, ?_, ?_, ?_⟩
  · exact (reg_all hm1 kp0 (q := .rdi) (by simp)).trans a.rdi
  · refine (reg_all hm1 kp0 (q := .rbp) (by simp)).trans (a.rbp.trans ?_)
    unfold slotP; rw [kF 296 (by decide)]
  · exact (reg_all hm1 kp0 (q := .r12) (by simp)).trans (a.r12.trans (kF 336 (by decide)).symm)

end

end

end X86.Pilot.StackOpenBasis
