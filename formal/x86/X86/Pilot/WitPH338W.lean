module

public import X86.Pilot.WitPH338

/-!
# `Witness::prove`'s head: the segments' branch (walk `w338`, cut 338 to 343 or `add_scalar`'s call)

One segment (`s338w`'s first leaf): nothing written, cut 343 with the rest from the first claim the layer loop's head
(`fromFirst_one`). More: the call site `A342` (`ps` in RDI, `dot`'s value in RSI:RDX).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept seg8)

@[expose] public section

/-- `add_scalar`'s label. -/
def addL : Label := X86.Code.F.Add_scalar.sym

section
variable (C : Callees) (R : Rep C) [XHost] [AllocModel]

/-- **`add_scalar`'s call site** (directive 342), reached from cut 338 (`st`) by a walk writing the return
address only. -/
structure A342 (K k : Nat) (m : MachineData) (seg rl : List V) (st st1 : MachineState) : Prop where
  a : M338 C R K k m seg rl st
  cs : CS m 8 st st1
  pc : st1.pc = Labels.label addL
  ret : retOf st1.data = Host.addrOf (k + 343)
  seg : 1 < (shapeOf m).segments
  rdi : reg st1.data .rdi = psP m
  rsi : reg st1.data .rsi = reg st.data .rax
  rdx : reg st1.data .rdx = reg st.data .rdx
  rk : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14], reg st1.data r = reg st.data r
  r15 : reg st1.data .r15 = ab m 8224

end

/-- The segments' word read at 338. -/
theorem segW [XHost] [AllocModel] {m : MachineData} {d : DataMem}
    (h : fw m d 136 = word m.dmem (at' (selfP m) 40)) :
    fw m d 136 = BitVec.ofNat 64 (shapeOf m).segments := by
  rw [h]
  have e : (shapeOf m).segments = (word m.dmem (at' (selfP m) 40)).toNat := rfl
  rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The branch at 338 on `segments < 2`, for the shape's segment counts. -/
theorem seg_lt {s : Shape} (h : s.Ok) : (BitVec.ofNat 64 s.segments).ult 2#64 = decide (s.segments < 2) := by
  rcases seg8 h with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] <;> decide

section
variable [XHost] [AllocModel]

/-- **The segments' branch** (338 to 343, or to `add_scalar`'s call). -/
theorem s338w {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {st : MachineState} (a : M338 C R K k m seg rl st) :
    Eventually stepX (fun st1 => H343 C R K k m seg rl st1 ∨ A342 C R K k m seg rl st st1) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have q := a.q
  have bd := q.hk.bd
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 343)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hr15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 8256 := q.r15.trans (aG m 8224)
  have hm : Match E SF328 st.data := by match_with using [SF328] [hrsp, hr15] [hg, h0, h8, a1, a2, hga]
  have hld : ∀ o, o + 8 ≤ 87936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl gM ho
  have hsg : E.load 0 168 8 = BitVec.ofNat 64 (shapeOf m).segments := by
    rw [hld 168 (by decide), ← segW q.hk.args.seg]; unfold fw; rw [aG]
  walk_keep hp w338 hwf a.pc hm as st1 hm1 hc1 hpc1
  · -- one segment: to 343
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hsg] at hc1
    rw [seg_lt hpre.sh] at hc1
    have hs1 : ¬1 < (shapeOf m).segments := by have := of_decide_eq_true hc1; omega
    ok_split w338_ok0 with kp sp r15 ww rg
    have hw : WS m 440 8 st st1 :=
      ⟨((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hBG.symm, hm1.kept hwf,
        (hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 440) (hi := 448) rfl (gN.mono (by decide))
          (by decide)), hm1.df, by decide, by decide⟩
    have hr : ∀ r ∈ [Reg64.rbx, .rbp, .r15], st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl
      · exact reg_all hm1 kp (by simp)
      · exact reg_all hm1 kp (by simp)
      · exact (reg_of hm1 r15).trans ((eval_ptr rfl 8256).trans hr15.symm)
    have q2 := q328WS hK hpre q hw (.inr (.inr rfl)) hr
    have hsame : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q =>
      hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 440) (hi := 440) rfl (gN.mono (by decide))
        (by decide) q (inRange_zero (a := G m + BitVec.ofNat 64 440) (q := q))
    have kw : ∀ o, o = 8224 ∨ o = 8232 ∨ o = 8240 ∨ o = 400 ∨ o = 408 ∨ o = 528 →
        fw m st1.data.dmem o = fw m st.data.dmem o := fun o _ => word_congr fun i _ => hsame _
    have e8 : ab m 8224 + BitVec.ofNat 64 8 = ab m 8232 := at_8 m 8224
    have e16 : ab m 8224 + BitVec.ofNat 64 16 = ab m 8240 := by
      unfold ab at'; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hptr : ∀ d, ptrAt d (ab m 8224) = fw m d 8232 := fun d => by unfold ptrAt fw; rw [e8]
    have w400 : fw m st1.data.dmem 400 = ptrAt st1.data.dmem (ab m 8224) := by
      rw [kw 400 (by simp), hptr, kw 8232 (by simp), ← hptr]; exact a.w400
    have w408 : fw m st1.data.dmem 408 = word st1.data.dmem (ab m 8224) := by
      show fw m st1.data.dmem 408 = fw m st1.data.dmem 8224
      rw [kw 408 (by simp), kw 8224 (by simp)]; exact a.w408
    have w528 : fw m st1.data.dmem 528 = word st1.data.dmem (ab m 8224 + BitVec.ofNat 64 16) := by
      rw [e16]
      show fw m st1.data.dmem 528 = fw m st1.data.dmem 8240
      rw [kw 528 (by simp), kw 8240 (by simp)]; exact a.w528
    have tr : TrB C R m seg rl st1 := by
      have t := q2.tr
      unfold TrA at t
      rw [fromFirst_one _ _ _ _ _ _ _ hs1] at t
      exact t
    have ob : ob343 m st1.data.dmem = ob328 m st1.data.dmem := by
      unfold ob343 ob328 vb
      rw [w400, w408]
      rfl
    refine .done _ (.inl ⟨hpc1, q2.hk, tr, ⟨q2.kp, ?_⟩, q2.r15, ob ▸ q2.ob⟩)
    rw [w400, w408, w528]
    exact ownS_of q2.words
  · -- more: add_scalar's call
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hsg] at hc1
    rw [seg_lt hpre.sh] at hc1
    have hs2 : 1 < (shapeOf m).segments := by have := of_decide_eq_false hc1; omega
    ok_split w338_ok1 with kp rsi rdi sp r15 l24 ww rg
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 8) :=
      hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 32) rfl (gN.mono (by decide))
        (by decide)
    refine .done _ (.inr ⟨a, ⟨(reg_of hm1 sp).trans (eval_ptr rfl 24), hm1.kept hwf, hf1, hm1.df, by decide,
      by decide⟩, hpc1.1, hpc1.2, hs2, ?_, reg_of hm1 rsi, reg_all hm1 kp (by simp), fun r hr => ?_,
      (reg_of hm1 r15).trans ((eval_ptr rfl 8256).trans (aG m 8224).symm)⟩)
    · refine (reg_of hm1 rdi).trans ?_
      show E.load 0 112 8 = psP m
      rw [hld 112 (by decide), ← q.hk.args.ps]; unfold fw; rw [aG]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact reg_all hm1 kp (by simp)

end

end

end X86.Pilot.WitPHead
