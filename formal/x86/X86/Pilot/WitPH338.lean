module

public import X86.Pilot.WitPH336
public import X86.Pilot.WitPHWalks336

/-!
# `Witness::prove`'s head: the words' capacity to 408 (walk `w336c`, cut 336 to 338)

`M338`: `Q328`, the words' header copied to 400, 408 and 528, `dot`'s value in RDX:RAX. `ownS_of`: a frame vector
by its header's words. `fromFirst_one`: for one segment the rest from the first claim is the layer loop's head.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept)

@[expose] public section

section
variable (C : Callees) (R : Rep C) [XHost] [AllocModel]

/-- **Cut 338**, the words' capacity at 408. -/
structure M338 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 338)
  q : Q328 C R K m seg rl st
  w400 : fw m st.data.dmem 400 = ptrAt st.data.dmem (ab m 8224)
  w408 : fw m st.data.dmem 408 = word st.data.dmem (ab m 8224)
  w528 : fw m st.data.dmem 528 = word st.data.dmem (ab m 8240)
  rax : reg st.data .rax = (dotM (eqSumsM (shapeOf m) (cmOf m) (instOf m))
    (wordWeightsM (shapeOf m) (firstM (instOf m) seg rl))).extractLsb' 0 64
  rdx : reg st.data .rdx = (dotM (eqSumsM (shapeOf m) (cmOf m) (instOf m))
    (wordWeightsM (shapeOf m) (firstM (instOf m) seg rl))).extractLsb' 64 64

end

/-- **A vector by its header's words.** -/
theorem ownS_of [AllocModel] {m : MachineData} {d : DataMem} {v : BitVec 64} {xs : List V} (h : OwnV m d v xs) :
    OwnS m d (word d v) (ptrAt d v) (word d (v + BitVec.ofNat 64 16)) xs := by
  obtain ⟨hV, hE, hF⟩ := h
  refine ⟨⟨hV.le, hV.capOk, fun hc => ?_, hE⟩, hF⟩
  obtain ⟨a, b, c, e, f, -⟩ := hV.own hc
  exact ⟨a, b, c, e, f⟩

/-- **One segment**: nothing sent, the rest from the first claim is the layer loop's head at step 0. -/
theorem fromFirst_one (C : Callees) (w : C.Wt) (sh : Shape) (cm : List (BitVec 64)) (inst seg rl : List V)
    (h : ¬1 < sh.segments) :
    fromFirst C w sh cm inst seg rl = fromHead C w sh cm inst
      (C.outputWords sh cm inst (C.wordWeights sh (C.first inst seg rl))).1 (C.wordWeights sh (C.first inst seg rl)) 0
      (C.first inst seg rl) (C.tables sh) := by
  simp only [fromFirst, h, ↓reduceIte, StackOpenModel.Mv.bind] <;> rfl

section
variable [XHost] [AllocModel]

/-- **The words' capacity at 408** (336 to 338). -/
theorem s336a {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {st : MachineState} (a : H336 C R K k m seg rl st) :
    Eventually stepX (M338 C R K k m seg rl) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.hk.bd
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 338)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hr15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 8256 := a.r15.trans (aG m 8224)
  have hm : Match E SF328 st.data := by match_with using [SF328] [hrsp, hr15] [hg, h0, h8, a1, a2, hga]
  walk_keep hp w336c hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w336c_ok with kp sp r15 l440 ww rg
  have hw : WS m 440 8 st st1 :=
    ⟨((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hBG.symm, hm1.kept hwf,
      hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 440) (hi := 448) rfl (gN.mono (by decide))
        (by decide), hm1.df, by decide, by decide⟩
  have hr : ∀ r ∈ [Reg64.rbx, .rbp, .r15], st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · exact reg_all hm1 kp (by simp)
    · exact reg_all hm1 kp (by simp)
    · exact (reg_of hm1 r15).trans ((eval_ptr rfl 8256).trans hr15.symm)
  have kw : ∀ o, o = 8224 ∨ o = 8232 ∨ o = 8240 ∨ o = 400 ∨ o = 528 →
      fw m st1.data.dmem o = fw m st.data.dmem o := fun o ho =>
    hwFw hK hpre hw (by rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases ho with rfl | rfl | rfl | rfl | rfl <;> decide)
  have e8 : ab m 8224 + BitVec.ofNat 64 8 = ab m 8232 := at_8 m 8224
  have hptr : ∀ d, ptrAt d (ab m 8224) = fw m d 8232 := fun d => by unfold ptrAt fw; rw [e8]
  refine .done _ ⟨hpc1, q328WS hK hpre ⟨a.hk, a.tr, a.kp, a.words, a.r15, a.ob⟩ hw (.inr (.inr rfl)) hr, ?_, ?_, ?_,
    (reg_all hm1 kp (by simp)).trans a.rax, (reg_all hm1 kp (by simp)).trans a.rdx⟩
  · rw [kw 400 (by simp), hptr, kw 8232 (by simp), ← hptr]; exact a.w400
  · show fw m st1.data.dmem 408 = fw m st1.data.dmem 8224
    rw [kw 8224 (by simp)]
    unfold fw
    rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l440, aG]
    exact load_eq (r := 0) rfl gM (by decide)
  · show fw m st1.data.dmem 528 = fw m st1.data.dmem 8240
    rw [kw 528 (by simp), kw 8240 (by simp)]; exact a.w528

end

end

end X86.Pilot.WitPHead
