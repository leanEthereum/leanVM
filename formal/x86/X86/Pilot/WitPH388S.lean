module

public import X86.Pilot.WitPH388

/-!
# `Witness::prove`'s head: cut 388 to 357 (turn 0) or 400 (turn 1)
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept seg8)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The first table's header, back to the loop's head** (388 to 357, turn 0 to 1). -/
theorem s388a {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {p : BitVec 64} {st : MachineState} (a : D388 C R K k m seg rl 0 p st) :
    Eventually stepX (L357 C R K k m seg rl 1) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have pb := gm.pb
  have bd := a.q.hk.bd
  obtain ⟨-, -, -, hpos, hlt⟩ := szOk hpre (show 0 < 2 by decide)
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  obtain ⟨pM, pN⟩ := pbMap hpre hK hpre.argB bd
  have e40 : (PB m + BitVec.ofNat 64 40).toNat = (PB m).toNat + 40 := toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(G m, 87936), (PB m + BitVec.ofNat 64 40, 24)] (fun _ => 0)
    (Host.addrOf (k + 357)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩, ⟨pM, pN⟩] [hg, h0, h8, a1, a2, pb, e40]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hrbp : st.data.regs.get64 .rbp = PB m + BitVec.ofNat 64 40 := a.q.hk.rbp
  have hr15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 8256 := a.lr.r15.trans (aG m _)
  have hm : Match E S388a st.data := by
    match_with using [S388a] [hrsp, hr15, hrbp] [hg, h0, h8, a1, a2, hga, pb, e40]
  have hld : ∀ o, o + 8 ≤ 87936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl gM ho
  have h12 : (E.regs .r12).setWidth 8 = if true then 1#8 else 0#8 := a.lr.r12
  walk_keep hp w388a hwf a.pc hm as st1 hm1 hc1 hpc1
  · ok_split w388a_ok with kp cx dx sp r12 r15 l8256 l8264 l8272 ww rg vm
    have hw : WS m 8256 24 st st1 :=
      ⟨((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hBG.symm, hm1.kept hwf,
        hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 8256) (hi := 8280) rfl (gN.mono (by decide))
          (by decide), hm1.df, by decide, by decide⟩
    have hrb : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := reg_all hm1 kp (by simp)
    have q1 := qWS hK hpre a.q hw (.inr (.inr (.inr (by decide)))) (.inr (.inr (.inr (by decide)))) hrb
    have w0 : fw m st1.data.dmem 8224 = BitVec.ofNat 64 (tl m 0) := by
      unfold fw
      rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l8256]
      show E.load 0 56 8 = _
      rw [hld 56 (by decide), ← aG m 24]
      exact a.w24
    have w8 : fw m st1.data.dmem 8232 = p := by
      unfold fw
      rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l8264]
      exact a.r13
    have w16 : fw m st1.data.dmem 8240 = BitVec.ofNat 64 (tl m 0) := by
      unfold fw
      rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l8272]
      exact a.r14
    have nb1 := a.nb.keep hw.k1 (hwLive hK hpre hw p)
    have zs1 : ∀ j < tl m 0, eAt st1.data.dmem p j = 0 := fun j hj => by
      rw [← a.zs j hj]
      refine blkSame (n := tl m 0) (fun x hx => hwHeap hK hpre hw (fresh_stk hK hpre (a.nb.fr x hx))) j hj
    have ev : tbs m st1.data.dmem 1 = [(p, 16 * tl m 0)] := by
      unfold tbs vb capAt ptrAt
      simp only [ite_true]
      have e8 : ab m 8224 + BitVec.ofNat 64 8 = at' (B m) 8232 := at_8 m 8224
      rw [e8]
      rw [show word st1.data.dmem (ab m 8224) = fw m st1.data.dmem 8224 from rfl,
        show word st1.data.dmem (at' (B m) 8232) = fw m st1.data.dmem 8232 from rfl, w0, w8,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    have t1 : T343 m 1 st1.data.dmem :=
      ⟨by decide, (hwFw hK hpre hw (by decide) (by decide)).trans a.t.l0,
        (hwFw hK hpre hw (by decide) (by decide)).trans a.t.l1,
        fun _ => ownZ hK hpre (o := 8224) (by decide) w0 w8 w16 hlt hpos nb1 zs1⟩
    refine .done _ ⟨hpc1, ev ▸ q1, t1, ⟨?_, ?_⟩, ?_, reg_of hm1 cx, reg_of hm1 dx, ?_⟩
    · exact (reg_of hm1 r15).trans ((eval_ptr rfl 8280).trans (aG m (8224 + 24 * 1)).symm)
    · show BitVec.setWidth 8 (st1.data.regs.get64 .r12) = 0#8
      rw [reg_of hm1 r12]
      rfl
    · exact (reg_all hm1 kp (by simp)).trans (a.rbx.trans rfl)
    · rw [hm1.vregs .mm0 zL vm, zL, VSym.eval]
      simp only [Sym.eval]
      decide +kernel
  · exfalso
    simp only [CondsOk, AllOf, and_true] at hc1
    rw [cond393 E h12] at hc1
    exact absurd hc1 (by decide)

/-- **The second table's header, out of the loop** (388 to 400, turn 1). -/
theorem s388b {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {p : BitVec 64} {st : MachineState} (a : D388 C R K k m seg rl 1 p st) :
    Eventually stepX (M400 C R K k m seg rl) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have pb := gm.pb
  have bd := a.q.hk.bd
  obtain ⟨-, -, -, hpos, hlt⟩ := szOk hpre (show 1 < 2 by decide)
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  obtain ⟨pM, pN⟩ := pbMap hpre hK hpre.argB bd
  have e40 : (PB m + BitVec.ofNat 64 40).toNat = (PB m).toNat + 40 := toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(G m, 87936), (PB m + BitVec.ofNat 64 40, 24)] (fun _ => 0)
    (Host.addrOf (k + 400)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩, ⟨pM, pN⟩] [hg, h0, h8, a1, a2, pb, e40]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hrbp : st.data.regs.get64 .rbp = PB m + BitVec.ofNat 64 40 := a.q.hk.rbp
  have hr15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 8280 := a.lr.r15.trans (aG m _)
  have hm : Match E S388b st.data := by
    match_with using [S388b] [hrsp, hr15, hrbp] [hg, h0, h8, a1, a2, hga, pb, e40]
  have hld : ∀ o, o + 8 ≤ 87936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl gM ho
  have h12 : (E.regs .r12).setWidth 8 = if false then 1#8 else 0#8 := a.lr.r12
  walk_keep hp w388b hwf a.pc hm as st1 hm1 hc1 hpc1
  · exfalso
    simp only [CondsOk, AllOf, and_true] at hc1
    rw [cond393 E h12] at hc1
    exact absurd hc1 (by decide)
  · ok_split w388b_ok with kp sp l8280 l8288 l8296 ww rg
    have hw : WS m 8280 24 st st1 :=
      ⟨((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hBG.symm, hm1.kept hwf,
        hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 8280) (hi := 8304) rfl (gN.mono (by decide))
          (by decide), hm1.df, by decide, by decide⟩
    have hrb : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := reg_all hm1 kp (by simp)
    have q1 := qWS hK hpre a.q hw (.inr (.inr (.inr (by decide)))) (.inr (.inr (.inr (by decide)))) hrb
    have w0 : fw m st1.data.dmem 8248 = BitVec.ofNat 64 (tl m 1) := by
      unfold fw
      rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l8280]
      show E.load 0 56 8 = _
      rw [hld 56 (by decide), ← aG m 24]
      exact a.w24
    have w8 : fw m st1.data.dmem 8256 = p := by
      unfold fw
      rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l8288]
      exact a.r13
    have w16 : fw m st1.data.dmem 8264 = BitVec.ofNat 64 (tl m 1) := by
      unfold fw
      rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l8296]
      exact a.r14
    have nb1 := a.nb.keep hw.k1 (hwLive hK hpre hw p)
    have zs1 : ∀ j < tl m 1, eAt st1.data.dmem p j = 0 := fun j hj => by
      rw [← a.zs j hj]
      refine blkSame (n := tl m 1) (fun x hx => hwHeap hK hpre hw (fresh_stk hK hpre (a.nb.fr x hx))) j hj
    have t1 := tWS hK hpre a.t hw (.inr (by decide)) fun _ => .inr (by decide)
    exact .done _ ⟨hpc1, q1.hk, q1.tr, q1.kt, t1.t0 rfl,
      ownZ hK hpre (o := 8248) (by decide) w0 w8 w16 hlt hpos nb1 zs1⟩

end

end

end X86.Pilot.WitPHead
