module

public import X86.Pilot.WitPH219A

/-!
# `Witness::prove`'s head: the first word weight (walk `w236c`, cut 236 to 240)

`ckSw`: `slot_weights`' block at a copy cut (its capacity at least its `64 c` entries, apart from the new block).
`ckReg`: an entry of each block as a walk's regions. `swEl`: `slot_weights`' entries in memory. `s236`: the null
check (refuted), the first entry copied.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept)

@[expose] public section

section
variable [XHost] [AllocModel]

omit [XHost] in
/-- **`slot_weights`' block at a copy cut.** -/
theorem ckSw {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} {seg rl : List V} {p : BitVec 64}
    {st : MachineState} (a : CK C R K m seg rl p st) :
    ∃ c, capAt st.data.dmem (ab m 8224) = c ∧ 64 * cn m ≤ c ∧ NB m st.data.dmem (fw m st.data.dmem 8232) (c * 16) ∧
      Apart p (cn m * 16) (fw m st.data.dmem 8232) (c * 16) ∧
      NPs m st.data.dmem (fw m st.data.dmem 8232) (c * 16) := by
  obtain ⟨hV, hE, hF⟩ := a.sw
  have hl : lenAt st.data.dmem (ab m 8224) = 64 * cn m := by
    have := congrArg List.length hE
    simp only [vecE, esAt, List.length_map, List.length_range, swOf_length] at this
    exact this
  have hle := hV.le
  have hc0 : capAt st.data.dmem (ab m 8224) ≠ 0 := by have := cn_pos m; omega
  obtain ⟨pNZ, pLv, pM, pN, pG, -⟩ := hV.own hc0
  have ePtr : ptrAt st.data.dmem (ab m 8224) = fw m st.data.dmem 8232 := by unfold fw ptrAt ab; rw [at_8]
  have hF' : FreshB m (ptrAt st.data.dmem (ab m 8224)) (capAt st.data.dmem (ab m 8224) * 16) := hF hc0
  rw [ePtr] at pNZ pLv pM pN pG hF'
  obtain ⟨obS, -, obP⟩ := a.ob
  refine ⟨_, rfl, by omega, ⟨pNZ, pLv, pM, pN, pG, hF'⟩, ?_, ?_⟩
  · have := (List.pairwise_cons.mp obS).1 (vb st.data.dmem (ab m 8224)) List.mem_cons_self
      (by have := cn_pos m; omega) (by simp only [vb]; omega)
    simp only [vb] at this
    rw [ePtr] at this
    exact this
  · have := obP (vb st.data.dmem (ab m 8224)) (by simp)
    simp only [vb] at this
    rw [ePtr] at this
    exact this

/-- **An entry of each block** as a walk's regions: mapped, not wrapping, apart from the frame and each other. -/
theorem ckReg {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {p : BitVec 64} {st : MachineState} (a : CK C R K m seg rl p st) {o1 o2 : Nat}
    (h1 : o1 + 16 ≤ 64 * cn m * 16) (h2 : o2 + 16 ≤ cn m * 16) :
    Mapped st.data.dmem (fw m st.data.dmem 8232 + BitVec.ofNat 64 o1) 16 ∧
      NoWrap (fw m st.data.dmem 8232 + BitVec.ofNat 64 o1) 16 ∧
      Mapped st.data.dmem (p + BitVec.ofNat 64 o2) 16 ∧ NoWrap (p + BitVec.ofNat 64 o2) 16 ∧
      Apart (fw m st.data.dmem 8232 + BitVec.ofNat 64 o1) 16 (G m) 87936 ∧
      Apart (p + BitVec.ofNat 64 o2) 16 (G m) 87936 ∧
      Apart (fw m st.data.dmem 8232 + BitVec.ofNat 64 o1) 16 (p + BitVec.ofNat 64 o2) 16 := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  obtain ⟨c, -, hc, sb, sA, -⟩ := ckSw a
  have blk := a.blk
  have h1' : o1 + 16 ≤ c * 16 := by omega
  refine ⟨sb.map.shift h1', sb.nw.shift h1' (by decide), blk.map.shift h2, blk.nw.shift h2 (by decide), ?_, ?_, ?_⟩
  · refine freshApart hK hpre (by decide) (by decide) (fun i hi => ?_) (by omega) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact sb.fr _ (by omega)
  · refine freshApart hK hpre (by decide) (by decide) (fun i hi => ?_) (by omega) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact blk.fr _ (by omega)
  · exact (apIn blk.nw h2 (by decide) (apIn sb.nw h1' (by decide) sA.symm).symm).symm

omit [XHost] in
/-- **`slot_weights`' entries in memory.** -/
theorem swEl {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} {seg rl : List V} {p : BitVec 64}
    {st : MachineState} (a : CK C R K m seg rl p st) {i : Nat} (hi : i < 64 * cn m) :
    eAt st.data.dmem (fw m st.data.dmem 8232) i = (swOf m seg rl).getD i 0 := by
  obtain ⟨-, hE, -⟩ := a.sw
  have hl : lenAt st.data.dmem (ab m 8224) = 64 * cn m := by
    have := congrArg List.length hE
    simp only [vecE, esAt, List.length_map, List.length_range, swOf_length] at this
    exact this
  have ePtr : ptrAt st.data.dmem (ab m 8224) = fw m st.data.dmem 8232 := by unfold fw ptrAt ab; rw [at_8]
  rw [← hE]
  unfold vecE esAt
  rw [hl, ePtr, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- **The first entry** (236 to 240). -/
theorem s236 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {p : BitVec 64} {st : MachineState} (a : M236 C R K k m seg rl p st) :
    Eventually stepX (M240 C R K k m seg rl p) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have ck := a.ck
  have bd := ck.hk.bd
  have hc1 := cn_pos m
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  obtain ⟨sM, sN, pM, pN, sG, pG, sP⟩ := ckReg hK hpre ck (o1 := 0) (o2 := 0) (by omega) (by omega)
  have sN' := sN
  have pN' := pN
  unfold NoWrap at sN' pN'
  unfold Apart at sG pG sP
  let E := Env.ofMachine st.data [(G m, 87936), (fw m st.data.dmem 8232 + BitVec.ofNat 64 0, 16),
    (p + BitVec.ofNat 64 0, 16)] (fun _ => 0) (Host.addrOf (k + 236)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩, ⟨sM, sN⟩, ⟨pM, pN⟩] [hg, h0, h8, a1, a2, sN', pN', sG, pG, sP]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hr15 : st.data.regs.get64 .r15 = fw m st.data.dmem 8232 + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero]; exact ck.r15
  have hrax : st.data.regs.get64 .rax = p + BitVec.ofNat 64 0 := by rw [BitVec.add_zero]; exact a.rax
  have hm : Match E S236c st.data := by match_with using [S236c] [hrsp, hr15, hrax] [hg, h0, h8, a1, a2, hga]
  walk_keep hp w236c hwf a.pc hm as st1 hm1 hc1 hpc1
  · exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, E, BinOp.apply, low_W64, ext_W64] at hc1
    exact ck.blk.ne (a.rax ▸ hc1)
  ok_split w236c_ok with kp sp m0 m8 ww rg
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (p + BitVec.ofNat 64 0) 16) := by
    have := hm1.sameOutside_range hwf ww (r := 2) (b := p + BitVec.ofNat 64 0) (sz := 16) (lo := 0) (hi := 16) rfl
      pN (by decide)
    rwa [show p + BitVec.ofNat 64 0 + BitVec.ofNat 64 0 = p + BitVec.ofNat 64 0 from BitVec.add_zero _] at this
  have hrs : rspOf st1.data = rspOf st.data :=
    ((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hrsp.symm
  have hBW := bwOf ck (o := 0) (n := 16) (by decide) (by omega) hrs (hm1.kept hwf) hf1 hm1.df
  have hr : ∀ r ∈ [Reg64.rax, .rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr => reg_all hm1 kp (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hld1 : ∀ o, o + 8 ≤ 16 → E.load 1 o 8 =
      word st.data.dmem (fw m st.data.dmem 8232 + BitVec.ofNat 64 0 + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 1) rfl sM ho
  have w0 : word st1.data.dmem (p + BitVec.ofNat 64 0) = word st.data.dmem (fw m st.data.dmem 8232) := by
    have := hm1.word hwf (r := 2) (by rw [rg]; rfl) rfl (o := 0) (by decide)
    rw [m0, BitVec.add_zero] at this
    refine this.trans ?_
    show E.load 1 0 8 = _
    rw [hld1 0 (by decide), BitVec.add_zero, BitVec.add_zero]
  have w8 : word st1.data.dmem (p + BitVec.ofNat 64 8) =
      word st.data.dmem (fw m st.data.dmem 8232 + BitVec.ofNat 64 8) := by
    have := hm1.word hwf (r := 2) (by rw [rg]; rfl) rfl (o := 8) (by decide)
    rw [m8, BitVec.add_zero] at this
    refine this.trans ?_
    show E.load 1 8 8 = _
    rw [hld1 8 (by decide), BitVec.add_zero]
  have ck1 := ckBW hK hpre ck (by decide) (by omega) hBW (fun r hr' => hr r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr' ⊢
    rcases hr' with h | h | h | h | h <;> simp [h]))
  refine .done _ ⟨hpc1, ck1, fun i hi => ?_, (hr .rax (by simp)).trans a.rax, (hr .r12 (by simp)).trans a.r12⟩
  obtain rfl : i = 0 := by omega
  rw [wwL_getD (by omega), Nat.mul_zero, ← swEl ck (by omega)]
  unfold eAt
  simp only [Nat.mul_zero, Nat.zero_add]
  rw [w8, w0, BitVec.add_zero]

end

end

end X86.Pilot.WitPHead
