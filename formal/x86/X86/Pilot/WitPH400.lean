module

public import X86.Pilot.WitPH388S

/-!
# `Witness::prove`'s head: the tables' words copied (walks `w400`, `w405`, cuts 400 to 410)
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

/-- **`P400` through a walk writing a frame range** between 328 and 344 or 392 and 408. -/
theorem pWS {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 : MachineState} (a : P400 C R K m seg rl st) {lo n : Nat} (h : WS m lo n st st1)
    (hlo : (328 ≤ lo ∧ lo + n ≤ 344) ∨ (392 ≤ lo ∧ lo + n ≤ 408))
    (hrbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp) : P400 C R K m seg rl st1 := by
  have e : ∀ o, ab m o = G m + BitVec.ofNat 64 (32 + o) := fun o => by unfold ab; rw [aG]
  have t0 := a.t0
  have t1 := a.t1
  rw [e] at t0 t1
  refine ⟨hkWSy hK hpre a.hk h (by omega) hrbp, hwTr hK hpre a.hk.sep h a.tr, ktWS hK hpre a.kt h (by omega),
    ?_, ?_⟩
  · rw [e]; exact hwOwn hK hpre h (by decide) (by omega) t0
  · rw [e]; exact hwOwn hK hpre h (by decide) (by omega) t1

/-- **The first table's words** (400 to 405). -/
theorem s400 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {st : MachineState} (a : M400 C R K k m seg rl st) :
    Eventually stepX (M405 C R K k m seg rl) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.p.hk.bd
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 405)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hm : Match E SF343 st.data := by match_with using [SF343] [hrsp] [hg, h0, h8, a1, a2, hga]
  have hld : ∀ o, o + 8 ≤ 87936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl gM ho
  walk_keep hp w400 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w400_ok with kp sp r15 l336 l328 ww rg
  have hw : WS m 328 16 st st1 :=
    ⟨((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hBG.symm, hm1.kept hwf,
      hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 328) (hi := 344) rfl (gN.mono (by decide))
        (by decide), hm1.df, by decide, by decide⟩
  have kf : ∀ x, x = 8224 ∨ x = 8232 ∨ x = 8240 → fw m st1.data.dmem x = fw m st.data.dmem x := fun x hx =>
    hwFw hK hpre hw (by omega) (by omega)
  have ld : ∀ x, x = 8224 ∨ x = 8232 ∨ x = 8240 → E.load 0 (32 + x) 8 = fw m st1.data.dmem x := fun x hx => by
    rw [kf x hx, hld _ (by omega)]; unfold fw; rw [aG]
  refine .done _ ⟨hpc1, pWS hK hpre a.p hw (.inl (by decide)) (reg_all hm1 kp (by simp)),
    (reg_of hm1 r15).trans (ld 8224 (by simp)), ?_, ?_⟩
  · unfold fw
    rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l336]
    exact ld 8232 (by simp)
  · unfold fw
    rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l328]
    exact ld 8240 (by simp)

/-- **The second table's words** (405 to 410). -/
theorem s405 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {st : MachineState} (a : M405 C R K k m seg rl st) :
    Eventually stepX (M410 C R K k m seg rl) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.p.hk.bd
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 410)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hm : Match E SF343 st.data := by match_with using [SF343] [hrsp] [hg, h0, h8, a1, a2, hga]
  have hld : ∀ o, o + 8 ≤ 87936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl gM ho
  walk_keep hp w405 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w405_ok with kp sp r12 l400 l392 ww rg
  have hw : WS m 392 16 st st1 :=
    ⟨((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hBG.symm, hm1.kept hwf,
      hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 392) (hi := 408) rfl (gN.mono (by decide))
        (by decide), hm1.df, by decide, by decide⟩
  have kf : ∀ x, x = 8224 ∨ x = 8232 ∨ x = 8240 ∨ x = 8248 ∨ x = 8256 ∨ x = 8264 ∨ x = 304 ∨ x = 296 →
      fw m st1.data.dmem x = fw m st.data.dmem x := fun x hx => hwFw hK hpre hw (by omega) (by omega)
  have ld : ∀ x, x = 8248 ∨ x = 8256 ∨ x = 8264 → E.load 0 (32 + x) 8 = fw m st1.data.dmem x := fun x hx => by
    rw [kf x (by omega), hld _ (by omega)]; unfold fw; rw [aG]
  refine .done _ ⟨hpc1, pWS hK hpre a.p hw (.inr (by decide)) (reg_all hm1 kp (by simp)),
    (reg_all hm1 kp (by simp)).trans (a.r15.trans (kf 8224 (by simp)).symm),
    (kf 304 (by simp)).trans (a.w304.trans (kf 8232 (by simp)).symm),
    (kf 296 (by simp)).trans (a.w296.trans (kf 8240 (by simp)).symm),
    (reg_of hm1 r12).trans (ld 8248 (by simp)), ?_, ?_⟩
  · unfold fw
    rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l400]
    exact ld 8256 (by simp)
  · unfold fw
    rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l392]
    exact ld 8264 (by simp)

end

end

end X86.Pilot.WitPHead
