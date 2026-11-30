module

public import X86.Pilot.WitPH384P

/-!
# `Witness::prove`'s head: the pool's fill of a table (walk `w384`, `dispatch`, cut 384 to 388)

`dPost`: back from `dispatch`, its writes split (`midSt`) into its window and the block, each slot of the block the
zero value (`WitPFill.fJoin`): `D388`.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept seg8)
open X86.End (stackWin)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Back from `dispatch`**: cut 388. -/
theorem dPost {C : Callees} {R : Rep C} {K k D : Nat} (hK : 400 ≤ K) (hDK : D + 1000 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {i : Nat} {p : BitVec 64} {st st1 st2 : MachineState}
    (c : A387 C R K k m seg rl i p st st1) (hpc2 : st2.pc = Host.addrOf (k + 388))
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) (hpost : DispatchKit.Post D WitPFill.fF st1.data st2.data)
    (hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) :
    D388 C R K k m seg rl i p st2 := by
  have hD := fdAt hK hpre c
  have a := c.a
  have bd := a.b.q.hk.bd
  have h := c.cs
  obtain ⟨-, -, -, hpos, hlt⟩ := szOk hpre a.b.t.lt
  obtain ⟨hj, hfr2, hsv2⟩ := hpost
  have hx : CXOk K 32 0 D := ⟨by decide, by decide, by omega⟩
  have hS0 : WitPFill.fF.S = 0 := rfl
  have hf : SameOutside st1.data.dmem st2.data.dmem
      fun q => InRange (G m + BitVec.ofNat 64 24 - BitVec.ofNat 64 D) D q ∨ InRange p (16 * tl m i) q :=
    hfr2.mono fun q hq => by
      rcases hq with ho | hw
      · refine .inr ?_
        have := (outB hD ho (by rw [hD.nn]; omega)).1
        unfold InRange; exact this
      · refine .inl ?_
        unfold DispatchKit.Win stackWin at hw
        rw [h.sp, hS0] at hw
        exact hw
  obtain ⟨hA, hnp, -⟩ := OwnB.head a.b.q.ob
  obtain ⟨fm, k1, hlv, hcfm, bw⟩ := midSt hK hpre bd a.b.q.hk.sep h hx a.b.nb.fr a.b.nb.nw a.b.nb.g hnp hf hsv2.2.1
    hsv2.2.2
  have hreg : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st2.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr => by
      have hcr : calleeSaved r = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      exact (hcs r hcr).trans (c.rk r hr)
  have qm := qCall (st2 := midS st1 st2 p (16 * tl m i)) hK hpre a.b.q h hx (.inl ⟨rfl, rfl⟩) hsp2 fm k1
    (fun q _ => hlv q) hcfm (hreg .rbp (by simp))
  have q2 := qBW (st1 := st2) hK hpre qm bw rfl
  have kf : ∀ x, x = 24 ∨ x = 8224 ∨ x = 8232 →
      fw m st2.data.dmem x = fw m st.data.dmem x := fun x hx' =>
    (bwFw hK hpre bw (by omega)).trans (hcFw hK hpre bd h hx fm (by omega) (by omega) (by omega))
  have kfm : ∀ x, x = 8224 ∨ x = 8232 → fw m (midS st1 st2 p (16 * tl m i)).data.dmem x = fw m st.data.dmem x :=
    fun x hx' => hcFw hK hpre bd h hx fm (by omega) (by omega) (by omega)
  have e : tbs m st2.data.dmem i = tbs m st.data.dmem i := tbs_eq (kf 8224 (by simp)) (kf 8232 (by simp))
  have em : tbs m (midS st1 st2 p (16 * tl m i)).data.dmem i = tbs m st.data.dmem i :=
    tbs_eq (kfm 8224 (by simp)) (kfm 8232 (by simp))
  obtain ⟨hA', -, -⟩ := OwnB.head qm.ob
  have tm := tCall (st2 := midS st1 st2 p (16 * tl m i)) hK hpre bd a.b.t h hx (by decide) fm k1
    (fun q _ => hlv q)
  have t2 := tBW hK hpre tm bw fun _ r hr hn hr2 => by
    rw [em] at hr
    exact (hA' r (List.mem_append_left _ (List.mem_append_left _ hr)) hn hr2).symm
  have nb2 : NB m st2.data.dmem p (16 * tl m i) := a.b.nb.keep (h.k1.trans (k1.trans bw.k1))
    ((bwLive bw p).trans ((hlv p).trans (hcWalkLive hK hpre h p)))
  have lr : LR m i st2 := by
    refine ⟨(hreg .r15 (by simp)).trans a.b.lr.r15, ?_⟩
    rw [show reg st2.data .r12 = reg st.data .r12 from hreg .r12 (by simp)]
    exact a.b.lr.r12
  have hz0 : word st1.data.dmem (ab m 59456) = 0#64 := by
    have := hcFw hK hpre bd h hx (hf := fun q _ => rfl) (st2 := st1) (x := 59456) (by omega) (by omega) (by omega)
    exact this.trans a.b.z0
  have hz8 : word st1.data.dmem (ab m 59456 + BitVec.ofNat 64 8) = 0#64 := by
    rw [at_8]
    have := hcFw hK hpre bd h hx (hf := fun q _ => rfl) (st2 := st1) (x := 59464) (by omega) (by omega) (by omega)
    exact this.trans a.b.z8
  refine ⟨hpc2, e ▸ q2, nb2, t2, lr, (hreg .r14 (by simp)).trans a.b.r14, (hreg .r13 (by simp)).trans a.r13,
    (hreg .rbx (by simp)).trans a.rbx, (kf 24 (by simp)).trans a.w24, fun j hj' => ?_⟩
  obtain ⟨w0, w8⟩ := WitPFill.fJoin hD hj j hj'
  unfold eAt
  rw [w0, w8, hz0, hz8]
  rfl

/-- **The pool's fill of a table** (384 to 388). -/
theorem s384 {C : Callees} {R : Rep C} {K k D : Nat} (hp : Placed code k) (hK : 400 ≤ K) (hDK : D + 1000 ≤ K)
    (hd : DispatchKit.DispatchSpec D)
    (h2 : Spec (Labels.label X86.Code.F.New_call_2.sym) Filled16b.Pre Filled16b.Post)
    (hlab : (Labels.label X86.Code.F.New_call_2.sym).toBitVec.toNat < 2 ^ 32) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {i : Nat} {p : BitVec 64} {st : MachineState}
    (a : M384 C R K k m seg rl i p st) : Eventually stepX (D388 C R K k m seg rl i p) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.b.q.hk.bd
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 388)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hm : Match E SF343 st.data := by match_with using [SF343] [hrsp] [hg, h0, h8, a1, a2, hga]
  walk_keep hp w384 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w384_ok with kp dx di sp l24 ww rg
  ok_split w384_rsi with rsi
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 8) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 32) rfl (gN.mono (by decide))
      (by decide)
  have h : CS m 8 st st1 :=
    ⟨(reg_of hm1 sp).trans (eval_ptr rfl 24), hm1.kept hwf, hf1, hm1.df, by decide, by decide⟩
  have hcall : DispatchKit.callOf st1.data = Labels.label X86.Code.F.New_call_2.sym := by
    unfold DispatchKit.callOf
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ rsi]
    have e : (Sym.un .trunc .W32 (.label lab0)).eval E = (Labels.label X86.Code.F.New_call_2.sym).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      show (UnOp.apply .trunc .W32 (Labels.label lab0).toBitVec).toNat = _
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
      rw [show lab0 = X86.Code.F.New_call_2.sym from rfl]
      omega
    rw [e]
    rfl
  have c : A387 C R K k m seg rl i p st st1 :=
    ⟨a, h, (reg_of hm1 dx).trans ((eval_ptr rfl 33888).trans (aG m 33856).symm), (reg_of hm1 di).trans a.b.r14,
      hcall, fun r hr => reg_all hm1 kp (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)⟩
  exact DispatchKit.dispatch_step hd WitPFill.fF (hcCf hK hpre bd h) hpc1 (dPre hK hDK hpre c h2) (dWs hK hDK hpre c)
    fun st2 hpc2 hsp2 hpost _ hcs => .done _ (dPost hK hDK hpre c hpc2 hsp2 hpost hcs)

end

end

end X86.Pilot.WitPHead
