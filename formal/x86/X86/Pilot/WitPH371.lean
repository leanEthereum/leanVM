module

public import X86.Pilot.WitPH368

/-!
# `Witness::prove`'s head: the block's null check and the closure (walks `w371c`, `w380`, cuts 371 to 384)

`mbWS`: `MB` through a walk writing a frame range off the kept words. `s371`: the null trap refuted (the block is
nonzero), the length stored at 24, the block in R13. `s380`: the closure (the zero value's cell, the block) at 33856.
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

/-- **`MB` through a walk writing a frame range** off the kept words. -/
theorem mbWS {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {i : Nat} {p : BitVec 64} {st st1 : MachineState} (a : MB C R K m seg rl i p st) {lo n : Nat}
    (h : WS m lo n st st1)
    (hH : lo + n ≤ 64 ∨ (248 ≤ lo ∧ lo + n ≤ 368) ∨ (376 ≤ lo ∧ lo + n ≤ 584) ∨ 864 ≤ lo)
    (hT : lo + n ≤ 152 ∨ (168 ≤ lo ∧ lo + n ≤ 432) ∨ (464 ≤ lo ∧ lo + n ≤ 560) ∨ 1776 ≤ lo)
    (hL : lo + n ≤ 3072 ∨ 3088 ≤ lo) (h1 : lo + n ≤ 8256 ∨ 8280 ≤ lo) (hz : lo + n ≤ 59488 ∨ 59504 ≤ lo)
    (hr : ∀ r ∈ [Reg64.rbp, .r12, .r14, .r15], st1.data.regs.get64 r = st.data.regs.get64 r) :
    MB C R K m seg rl i p st1 := by
  have hh := h.lhi
  have q1 := qWS hK hpre a.q h hH hT (hr .rbp (by simp))
  have e : tbs m st1.data.dmem i = tbs m st.data.dmem i :=
    tbs_eq (hwFw hK hpre h (by decide) (by omega)) (hwFw hK hpre h (by decide) (by omega))
  have lr : LR m i st1 := by
    refine ⟨(hr .r15 (by simp)).trans a.lr.r15, ?_⟩
    rw [show reg st1.data .r12 = reg st.data .r12 from hr .r12 (by simp)]
    exact a.lr.r12
  refine ⟨e ▸ q1, a.nb.keep h.k1 (hwLive hK hpre h _), tWS hK hpre a.t h hL fun _ => h1, lr,
    (hr .r14 (by simp)).trans a.r14, (hwFw hK hpre h (by decide) (by omega)).trans a.z0,
    (hwFw hK hpre h (by decide) (by omega)).trans a.z8⟩

/-- **The null check, the length at 24** (371 to 380). -/
theorem s371 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {i : Nat} {p : BitVec 64} {st : MachineState}
    (a : M371 C R K k m seg rl i p st) : Eventually stepX (M380 C R K k m seg rl i p) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.b.q.hk.bd
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 380)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hm : Match E SF343 st.data := by match_with using [SF343] [hrsp] [hg, h0, h8, a1, a2, hga]
  have hrax : E.regs .rax = p := a.rax
  walk_keep hp w371c hwf a.pc hm as st1 hm1 hc1 hpc1
  · exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hrax] at hc1
    rw [show BinOp.apply .and .W64 p p = p by simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]] at hc1
    exact a.b.nb.ne hc1
  ok_split w371c_ok with kp sp r13 l56 ww rg
  have hw : WS m 56 8 st st1 :=
    ⟨((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hBG.symm, hm1.kept hwf,
      hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 56) (hi := 64) rfl (gN.mono (by decide))
        (by decide), hm1.df, by decide, by decide⟩
  have hr : ∀ r ∈ [Reg64.rbp, .r12, .r14, .r15], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr => reg_all hm1 kp (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp)
  refine .done _ ⟨hpc1, mbWS hK hpre a.b hw (.inl (by decide)) (.inl (by decide)) (.inl (by decide))
    (.inl (by decide)) (.inl (by decide)) hr, (reg_of hm1 r13).trans hrax,
    (reg_all hm1 kp (by simp)).trans a.rbx, ?_⟩
  unfold fw
  rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l56]
  exact a.b.r14

/-- **The closure** (380 to 384). -/
theorem s380 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {i : Nat} {p : BitVec 64} {st : MachineState}
    (a : M380 C R K k m seg rl i p st) : Eventually stepX (M384 C R K k m seg rl i p) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.b.q.hk.bd
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 384)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hm : Match E SF343 st.data := by match_with using [SF343] [hrsp] [hg, h0, h8, a1, a2, hga]
  walk_keep hp w380 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w380_ok with kp bx sp l33888 l33896 ww rg
  have hw : WS m 33888 16 st st1 :=
    ⟨((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hBG.symm, hm1.kept hwf,
      hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 33888) (hi := 33904) rfl (gN.mono (by decide))
        (by decide), hm1.df, by decide, by decide⟩
  have hr : ∀ r ∈ [Reg64.rbp, .r12, .r14, .r15], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr => reg_all hm1 kp (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp)
  have hlt := a.b.t.lt
  refine .done _ ⟨hpc1, mbWS hK hpre a.b hw (.inr (.inr (.inr (by decide)))) (.inr (.inr (.inr (by decide))))
    (.inr (by decide)) (.inr (by decide)) (.inl (by decide)) hr, (reg_all hm1 kp (by simp)).trans a.r13, ?_,
    (hwFw hK hpre hw (by decide) (by decide)).trans a.w24, ?_, ?_⟩
  · refine (reg_of hm1 bx).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (E.regs .rbx) = _
    rw [show E.regs .rbx = ab m (3040 + 8 * i) from a.rbx]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold ab at'
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  · unfold fw
    rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l33888]
    exact (eval_ptr rfl 59488).trans (aG m 59456).symm
  · unfold fw
    rw [aG, hm1.word hwf (r := 0) (by rw [rg]; rfl) rfl (by decide), l33896]
    exact a.r13

end

end

end X86.Pilot.WitPHead
