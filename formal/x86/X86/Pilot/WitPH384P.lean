module

public import X86.Pilot.WitPH371
public import X86.Pilot.WitPFill16

/-!
# `Witness::prove`'s head: the pool's fill of a table, at the call (`dispatch`'s precondition)

`A387`: the call site of `dispatch(tl m i, filled's task, &[&zero, block])` reached from cut 384 by a walk writing
the return address. `fdAt`: what the dispatch entry knows (`WitPFill.FD`): the closure at frame 33856, the zero value
at 59456, the block. `dPre`: `DispatchKit.Pre D fF`, the window below the call off the closure, the value and the
block.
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
variable (C : Callees) (R : Rep C) [XHost] [AllocModel]

/-- **`dispatch`'s call site** (387) at turn `i`, reached from cut 384 by a walk writing the return address. -/
structure A387 (K k : Nat) (m : MachineData) (seg rl : List V) (i : Nat) (p : BitVec 64) (st st1 : MachineState) :
    Prop where
  a : M384 C R K k m seg rl i p st
  cs : CS m 8 st st1
  rdx : reg st1.data .rdx = ab m 33856
  rdi : reg st1.data .rdi = BitVec.ofNat 64 (tl m i)
  call : DispatchKit.callOf st1.data = Labels.label X86.Code.F.New_call_2.sym
  rk : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data r = reg st.data r

end

section
variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
theorem inRp {p q : BitVec 64} : p + BitVec.ofNat 64 (q - p).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- A frame range at a call site: on the stack, data memory, not wrapping, its bytes' offsets. -/
theorem frAt {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (bd : Body K m st) (h : CS m 8 st st1) {x n : Nat} (hx : x + n ≤ 87936) :
    Mapped st1.data.dmem (G m + BitVec.ofNat 64 x) n ∧ NoWrap (G m + BitVec.ofNat 64 x) n ∧
      (G m + BitVec.ofNat 64 x).toNat = (G m).toNat + x ∧
      ∀ q, InRange (G m + BitVec.ofNat 64 x) n q → InRange (Stack K m).1 (Stack K m).2 q := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have e : (G m + BitVec.ofNat 64 x).toNat = (G m).toNat + x := toNat_add_ofNat _ _ (by omega)
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m + BitVec.ofNat 64 x) (n := n) (by rw [e]; omega)
    (by rw [e]; omega)
  exact ⟨gM.of_kept h.k1, gN, e, fun q hq => stack_in hpre (by omega) (by rw [e]; omega) (by rw [e]; omega) hq⟩

/-- **What the dispatch entry knows.** -/
theorem fdAt {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {i : Nat} {p : BitVec 64} {st st1 : MachineState} (c : A387 C R K k m seg rl i p st st1) :
    WitPFill.FD st1.data (ab m 59456) p (tl m i) := by
  have a := c.a
  have bd := a.b.q.hk.bd
  have h := c.cs
  obtain ⟨-, -, -, hpos, hlt⟩ := szOk hpre a.b.t.lt
  have hdx : DispatchKit.dataOf st1.data = G m + BitVec.ofNat 64 33888 := c.rdx.trans (by unfold ab; rw [aG])
  have e59 : ab m 59456 = G m + BitVec.ofNat 64 59488 := by unfold ab; rw [aG]
  have kw : ∀ x, 32 ≤ x → x + 8 ≤ 87936 →
      word st1.data.dmem (G m + BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 x) := fun x h1 h2 =>
    h.f1.word fun j hj hx => by
      have gm := geo hpre (by omega)
      have hg := gm.g
      have h0 := gm.h0
      have h8 := gm.h8
      have a1 := gm.al1
      have a2 := gm.al2
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hx
      omega
  obtain ⟨cM, cN, cE, cS⟩ := frAt hK hpre bd h (x := 33888) (n := 16) (by decide)
  obtain ⟨vM, vN, vE, vS⟩ := frAt hK hpre bd h (x := 59488) (n := 16) (by decide)
  have nb := a.b.nb
  have bS : ∀ q, InRange p (16 * tl m i) q → ¬InRange (Stack K m).1 (Stack K m).2 q := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := PushSiteKit.of_inRange hq
    exact fresh_stk hK hpre (nb.fr j hj)
  refine ⟨?_, ?_, ?_, by omega, by rw [hdx]; exact cM, by rw [hdx]; exact cN, by rw [e59]; exact vM,
    by rw [e59]; exact vN, nb.map.of_kept h.k1, nb.nw, fun q hq hr => ?_⟩
  · rw [hdx, kw 33888 (by decide) (by decide), ← aG m 33856]
    exact a.c0
  · rw [hdx, BitVec.add_assoc, ← BitVec.ofNat_add, kw 33896 (by decide) (by decide), ← aG m 33864]
    exact a.c8
  · unfold DispatchKit.nOf
    rw [c.rdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rcases hr with hr | hr
    · rw [hdx] at hr; exact bS q hq (cS q hr)
    · have e : word st1.data.dmem (DispatchKit.dataOf st1.data) = G m + BitVec.ofNat 64 59488 := by
        rw [hdx, kw 33888 (by decide) (by decide), ← aG m 33856, ← e59]
        exact a.c0
      rw [e] at hr; exact bS q hq (vS q hr)

omit [XHost] [AllocModel] in
/-- A range's bytes in the block, their offsets. -/
theorem outB {d : MachineData} {Cv p : BitVec 64} {n s e : Nat} (hD : WitPFill.FD d Cv p n) {q : BitVec 64}
    (ho : WitPFill.fF.out d s e q) (hs : s < e) :
    (q - p).toNat < 16 * n ∧ 16 * s ≤ (q - p).toNat ∧ (q - p).toNat < 16 * e := by
  obtain ⟨he, hq⟩ := ho
  have hb := hD.base
  have hn := hD.nb
  rw [hD.nn] at he
  rw [hb] at hq
  have := WitPFill.outIdx hq (by omega)
  omega

/-- **`dispatch`'s precondition** at the call. -/
theorem dPre {C : Callees} {R : Rep C} {K k D : Nat} (hK : 400 ≤ K) (hDK : D + 1000 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {i : Nat} {p : BitVec 64} {st st1 : MachineState}
    (c : A387 C R K k m seg rl i p st st1)
    (h2 : Spec (Labels.label X86.Code.F.New_call_2.sym) Filled16b.Pre Filled16b.Post) :
    DispatchKit.Pre D WitPFill.fF st1.data := by
  have hD := fdAt hK hpre c
  have a := c.a
  have bd := a.b.q.hk.bd
  have h := c.cs
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hga := gm.ga
  have nb := a.b.nb
  have eW := cx_w hK hpre (w := D) (by omega)
  have e24 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  have hsp : rspOf st1.data = G m + BitVec.ofNat 64 24 := h.sp
  have hS0 : WitPFill.fF.S = 0 := rfl
  have hwin : stackWin (D + WitPFill.fF.S) st1.data = G m + BitVec.ofNat 64 24 - BitVec.ofNat 64 D := by
    unfold stackWin; rw [hsp]; rfl
  obtain ⟨wM, wN, -⟩ := bd_stk hpre (by omega) bd (b := G m + BitVec.ofNat 64 24 - BitVec.ofNat 64 D) (n := D + 8)
    (by rw [eW]; omega) (by rw [eW]; omega)
  have wS : ∀ q, InRange (G m + BitVec.ofNat 64 24 - BitVec.ofNat 64 D) (D + 8) q →
      InRange (Stack K m).1 (Stack K m).2 q := fun q hq =>
    stack_in hpre (by omega) (by rw [eW]; omega) (by rw [eW]; omega) hq
  have bS : ∀ q, (q - p).toNat < 16 * tl m i → ¬InRange (Stack K m).1 (Stack K m).2 q := fun q hq => by
    have := fresh_stk hK hpre (nb.fr _ hq)
    rwa [inRp] at this
  have hdx : DispatchKit.dataOf st1.data = G m + BitVec.ofNat 64 33888 := c.rdx.trans (by unfold ab; rw [aG])
  have e59 : ab m 59456 = G m + BitVec.ofNat 64 59488 := by unfold ab; rw [aG]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, h.df.trans (bd.cf.df.trans hpre.stk.df), fun q hq hx => ?_,
    fun s e q hs he ho => ?_, fun s1 e1 s2 e2 q h1 hle h2' he ho1 ho2 => ?_, WitPFill.fTasks h2 hD c.call⟩
  · rw [hsp, e24, hS0]; omega
  · rw [hsp, e24]; omega
  · rw [← hwin] at wM; rw [hS0]; exact wM.of_kept h.k1
  · rw [hsp, e24]; omega
  · rw [hwin, hS0] at hq
    have hq' := (inRange_iff (by rw [eW]; omega)).mp hq
    rw [eW] at hq'
    rcases hx with (hr | hr) | ho
    · rw [hdx, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hr
      omega
    · rw [hD.cell, e59, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at hr
      omega
    · have hn0 : DispatchKit.nOf st1.data ≠ 0 := fun h0' => by
        obtain ⟨-, hp'⟩ := ho
        rw [h0'] at hp'
        unfold InRange at hp'
        omega
      exact bS q (outB hD ho (by omega)).1 (wS q hq)
  · obtain ⟨hb, -, -⟩ := outB hD ho hs
    refine ⟨⟨Nat.le_refl _, ?_⟩, hD.oRo q hb⟩
    show InRange (word st1.data.dmem (DispatchKit.dataOf st1.data + _) + _) _ q
    rw [hD.base, hD.nn, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
    exact hb
  · obtain ⟨-, a1', a2'⟩ := outB hD ho1 h1
    obtain ⟨-, b1, b2⟩ := outB hD ho2 h2'
    omega

/-- **The caller's words miss `dispatch`'s frame.** -/
theorem dWs {C : Callees} {R : Rep C} {K k D : Nat} (hK : 400 ≤ K) (hDK : D + 1000 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {i : Nat} {p : BitVec 64} {st st1 : MachineState}
    (c : A387 C R K k m seg rl i p st st1) :
    ∀ w ∈ svWs m, ∀ j < 8, ¬(WitPFill.fF.out st1.data 0 (DispatchKit.nOf st1.data)
      (PB m + BitVec.ofNat 64 w.1 + BitVec.ofNat 64 j) ∨
      DispatchKit.Win D WitPFill.fF st1.data (PB m + BitVec.ofNat 64 w.1 + BitVec.ofNat 64 j)) := by
  have hD := fdAt hK hpre c
  have a := c.a
  have bd := a.b.q.hk.bd
  have h := c.cs
  have hx : CXOk K 32 0 D := ⟨by decide, by decide, by omega⟩
  have hws := hcWs hK hpre bd h hx
  intro w hw j hj hc
  rcases hc with ho | hwn
  · have hn0 : DispatchKit.nOf st1.data ≠ 0 := fun h0' => by
      obtain ⟨-, hp'⟩ := ho
      rw [h0'] at hp'
      unfold InRange at hp'
      omega
    have hb := (outB hD ho (by omega)).1
    have := fresh_stk hK hpre (a.b.nb.fr _ hb)
    rw [inRp] at this
    have gm := geo hpre (by omega)
    have hg := gm.g
    have h0 := gm.h0
    have h8 := gm.h8
    have a1 := gm.al1
    have a2 := gm.al2
    have pb := gm.pb
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hp48 : w.1 ≤ 48 := by rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    have e : (PB m + BitVec.ofNat 64 (w.1 + j)).toNat = (PB m).toNat + (w.1 + j) := toNat_add_ofNat _ _ (by omega)
    have hin : InRange (PB m + BitVec.ofNat 64 (w.1 + j)) 1 (PB m + BitVec.ofNat 64 (w.1 + j)) := by
      unfold InRange; rw [BitVec.sub_self]; decide
    exact this (stack_in hpre (by omega) (by rw [e]; omega) (by rw [e]; omega) hin)
  · refine hws w hw j hj (.inr (.inr (.inr ?_)))
    unfold DispatchKit.Win stackWin at hwn
    rw [h.sp] at hwn
    exact hwn

end

end

end X86.Pilot.WitPHead
