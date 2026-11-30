module

public import X86.Pilot.WitPH324
public import X86.Pilot.WitPHWalks328

/-!
# `Witness::prove`'s head: to `dot`'s call (walks `w328c`, `w332`, cut 328 to 332 to 333)

`Q328`: what the cuts from 328 to `dot` keep (`H328`'s fields but the PC). `q328WS`: `Q328` through a walk writing
frame 400, 408 or 528. Walk `w328c` stores the words' pointer at 400 (`M332`), walk `w332` their length at 528 (`M333`).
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

/-- **What the cuts from 328 to `dot` keep.** -/
structure Q328 (K : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  hk : HK K m seg rl st
  tr : TrA C R m seg rl st
  kp : K324 m seg rl st
  words : OwnV m st.data.dmem (ab m 8224) (eqSumsM (shapeOf m) (cmOf m) (instOf m))
  r15 : reg st.data .r15 = ab m 8224
  ob : OwnB m st.data.dmem (old m st.data.dmem) (ob328 m st.data.dmem)

/-- **Cut 332**, the words' pointer at 400. -/
structure M332 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 332)
  q : Q328 C R K m seg rl st
  rdi : reg st.data .rdi = fw m st.data.dmem 8232
  rsi : reg st.data .rsi = fw m st.data.dmem 8240
  w400 : fw m st.data.dmem 400 = fw m st.data.dmem 8232

/-- **Cut 333**, their length at 528. -/
structure M333 (K k : Nat) (m : MachineData) (seg rl : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 333)
  q : Q328 C R K m seg rl st
  rdi : reg st.data .rdi = fw m st.data.dmem 8232
  rsi : reg st.data .rsi = fw m st.data.dmem 8240
  w400 : fw m st.data.dmem 400 = fw m st.data.dmem 8232
  w528 : fw m st.data.dmem 528 = fw m st.data.dmem 8240

end

section
variable [XHost] [AllocModel]

/-- **`Q328` through a walk writing frame 400, 408 or 528.** -/
theorem q328WS {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 : MachineState} (a : Q328 C R K m seg rl st) {lo : Nat} (h : WS m lo 8 st st1)
    (hlo : lo = 432 ∨ lo = 560 ∨ lo = 440)
    (hr : ∀ r ∈ [Reg64.rbx, .rbp, .r15], st1.data.regs.get64 r = st.data.regs.get64 r) : Q328 C R K m seg rl st1 := by
  have kf : ∀ x, x + 8 ≤ 400 ∨ (416 ≤ x ∧ x + 8 ≤ 528) ∨ 536 ≤ x → 32 + x + 8 ≤ 87936 →
      fw m st1.data.dmem x = fw m st.data.dmem x :=
    fun x h1 h2 => hwFw hK hpre h h2 (by omega)
  have own : ∀ v xs, 568 ≤ v → v + 24 ≤ 87936 → OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs →
      OwnV m st1.data.dmem (G m + BitVec.ofNat 64 v) xs := fun v xs h1 h2 hO =>
    hwOwn hK hpre h h2 (.inr (by omega)) hO
  obtain ⟨cp, cw, cmu⟩ := a.kp.kp.claim
  have cp' : OwnV m st.data.dmem (at' (B m) 1440) _ := cp
  have cw' : OwnV m st.data.dmem (at' (at' (B m) 1440) 24) _ := cw
  have e1464 : at' (at' (B m) 1440) 24 = G m + BitVec.ofNat 64 1496 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have e1488 : at' (at' (B m) 1440) 48 = G m + BitVec.ofNat 64 1520 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [aG] at cp'
  rw [e1464] at cw'
  have k416 := kf 416 (by omega) (by decide)
  have k424 := kf 424 (by omega) (by decide)
  have k128 := kf 128 (by omega) (by decide)
  have wws := a.kp.wws
  refine ⟨hkWSx hK hpre a.hk h (.inr (by omega)) (hr .rbp (by simp)), hwTr hK hpre a.hk.sep h a.tr,
    ⟨⟨(kf 544 (by omega) (by decide)).trans a.kp.kp.o544, (kf 536 (by omega) (by decide)).trans a.kp.kp.t536, ?_, ?_,
      ?_⟩, ?_, (kf 120 (by omega) (by decide)).trans a.kp.n120, (hr .rbx (by simp)).trans a.kp.rbx⟩, ?_,
    (hr .r15 (by simp)).trans a.r15, ?_⟩
  · show OwnV m st1.data.dmem (at' (B m) 1440) _
    rw [aG]; exact own _ _ (by decide) (by decide) cp'
  · show OwnV m st1.data.dmem (at' (at' (B m) 1440) 24) _
    rw [e1464]; exact own _ _ (by decide) (by decide) cw'
  · rw [← cmu]
    show esAt st1.data.dmem (at' (at' (B m) 1440) 48) 16 = esAt st.data.dmem (at' (at' (B m) 1440) 48) 16
    rw [e1488]
    refine StackOpenHead.esAt_congr fun x hx => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hwWord hK hpre h (by omega) (.inr (by omega))
  · rw [k416, k128, k424]
    exact ownS_keep wws (fun i hi => hwHeap hK hpre h (fresh_stk hK hpre (wws.2 (by omega) i hi)))
      fun _ => hwLive hK hpre h _
  · show OwnV m st1.data.dmem (at' (B m) 8224) _
    have wd : OwnV m st.data.dmem (at' (B m) 8224) _ := a.words
    rw [aG] at wd ⊢
    exact own _ _ (by decide) (by decide) wd
  · unfold ob328
    rw [old_eq fun o ho => kf o (by rcases ho with rfl | rfl | rfl | rfl <;> omega)
      (by rcases ho with rfl | rfl | rfl | rfl <;> decide),
      vb_fw (kf 8224 (by omega) (by decide)) (kf 8232 (by omega) (by decide)),
      vb_fw (kf 1440 (by omega) (by decide)) (kf 1448 (by omega) (by decide)),
      vb_fw (kf 1464 (by omega) (by decide)) (kf 1472 (by omega) (by decide)), k128, k416]
    exact a.ob.keep (hwPs hK hpre a.hk.sep h)

/-- **The words' pointer at 400** (328 to 332). -/
theorem s328a {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {st : MachineState} (a : H328 C R K k m seg rl st) :
    Eventually stepX (M332 C R K k m seg rl) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.hk.bd
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 332)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hr15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 8256 := a.r15.trans (aG m 8224)
  have hm : Match E SF328 st.data := by match_with using [SF328] [hrsp, hr15] [hg, h0, h8, a1, a2, hga]
  have hld : ∀ o, o + 8 ≤ 87936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl gM ho
  walk_keep hp w328c hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w328c_ok with kp di si sp r15 l432 ww rg
  have hw : WS m 432 8 st st1 :=
    ⟨((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hBG.symm, hm1.kept hwf,
      hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 432) (hi := 440) rfl (gN.mono (by decide))
        (by decide), hm1.df, by decide, by decide⟩
  have hr : ∀ r ∈ [Reg64.rbx, .rbp, .r15], st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · exact reg_all hm1 kp (by simp)
    · exact reg_all hm1 kp (by simp)
    · exact (reg_of hm1 r15).trans ((eval_ptr rfl 8256).trans hr15.symm)
  have f8232 : fw m st1.data.dmem 8232 = fw m st.data.dmem 8232 := hwFw hK hpre hw (by decide) (.inr (by decide))
  have f8240 : fw m st1.data.dmem 8240 = fw m st.data.dmem 8240 := hwFw hK hpre hw (by decide) (.inr (by decide))
  have e8264 : E.load 0 8264 8 = fw m st.data.dmem 8232 :=
    (hld 8264 (by decide)).trans (congrArg (word st.data.dmem) (aG m 8232).symm)
  refine .done _ ⟨hpc1, q328WS hK hpre ⟨a.hk, a.tr, a.kp, a.words, a.r15, a.ob⟩ hw (.inl rfl) hr,
    (reg_of hm1 di).trans (e8264.trans f8232.symm), (reg_of hm1 si).trans ((hld 8272 (by decide)).trans
      ((congrArg (word st.data.dmem) (aG m 8240).symm).trans f8240.symm)), ?_⟩
  rw [f8232, ← e8264]
  unfold fw
  rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l432]
  rfl

/-- **The words' length at 528** (332 to 333). -/
theorem s332 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {st : MachineState} (a : M332 C R K k m seg rl st) :
    Eventually stepX (M333 C R K k m seg rl) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.q.hk.bd
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 333)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hr15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 8256 := a.q.r15.trans (aG m 8224)
  have hm : Match E SF328 st.data := by match_with using [SF328] [hrsp, hr15] [hg, h0, h8, a1, a2, hga]
  walk_keep hp w332 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w332_ok with kp sp r15 l560 ww rg
  have hw : WS m 560 8 st st1 :=
    ⟨((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hBG.symm, hm1.kept hwf,
      hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 560) (hi := 568) rfl (gN.mono (by decide))
        (by decide), hm1.df, by decide, by decide⟩
  have hr : ∀ r ∈ [Reg64.rbx, .rbp, .r15], st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · exact reg_all hm1 kp (by simp)
    · exact reg_all hm1 kp (by simp)
    · exact (reg_of hm1 r15).trans ((eval_ptr rfl 8256).trans hr15.symm)
  have f8232 : fw m st1.data.dmem 8232 = fw m st.data.dmem 8232 := hwFw hK hpre hw (by decide) (.inr (by decide))
  have f8240 : fw m st1.data.dmem 8240 = fw m st.data.dmem 8240 := hwFw hK hpre hw (by decide) (.inr (by decide))
  have f400 : fw m st1.data.dmem 400 = fw m st.data.dmem 400 := hwFw hK hpre hw (by decide) (.inl (by decide))
  refine .done _ ⟨hpc1, q328WS hK hpre a.q hw (.inr (.inl rfl)) hr,
    (reg_all hm1 kp (by simp)).trans (a.rdi.trans f8232.symm), (reg_all hm1 kp (by simp)).trans (a.rsi.trans
      f8240.symm), f400.trans (a.w400.trans f8232.symm), ?_⟩
  rw [f8240, ← a.rsi]
  unfold fw
  rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l560]
  rfl

end

end

end X86.Pilot.WitPHead
