module

public import X86.Pilot.WitPH177F

/-!
# `Witness::prove`'s head: the weights' loop's step (175 to 162 or 209)

`s177`: walk `w177` from `A177` (the loop's head again, or the claim's assembly and `free(lanes)`). `s175`: walk
`w175s` (the store, `toA177`), then `s177`.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept stkR nb2)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The loop's test** (177 to 162 or 209). -/
theorem s177 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K)
    (hfree : Spec (Labels.label "free") FreePre FreePost) {m : MachineData} (hpre : Pre C R K m) {seg rl : List V}
    {j : Nat} {st : MachineState} (a : A177 C R K k m seg rl j st) :
    Eventually stepX (fun st' => (j + 1 < 1600 ∧ H162 C R K k m seg rl (j + 1) st') ∨
      (j + 1 = 1600 ∧ H209 C R K k m seg rl st')) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.hk.bd
  have hj := a.wl.lt
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 209)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hm : Match E S177 st.data := by match_with using [S177] [hrsp] [hg, h0, h8, a1, a2, hga]
  have hld : ∀ o, o + 8 ≤ 87936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl gM ho
  have hrbx : E.regs .rbx = BitVec.ofNat 64 (j + 1) := a.rbx
  -- `lanes`' capacity is nonzero
  have hC : E.load 0 3072 8 ≠ 0#64 := fun h0' => by
    obtain ⟨lV, lE, -⟩ := a.wl.kp.lanes
    have hlen : lenAt st.data.dmem (ab m 3040) = 32 := by
      have := congrArg List.length lE
      simp only [vecE, esAt, eqL, List.length_map, List.length_range, a.hk.rlL] at this
      exact this
    have := lV.le
    rw [hld 3072 (by decide), show G m + BitVec.ofNat 64 3072 = ab m 3040 from (aG m 3040).symm] at h0'
    unfold capAt at this
    rw [h0'] at this
    simp at this
    omega
  walk_keep hp w177 hwf a.pc hm as st1 hm1 hc1 hpc1
  · -- back to the loop's head
    have hne : j + 1 ≠ 1600 := fun he => by
      simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hrbx, he] at hc1
    ok_split w177_ok0 with kp sp r15 ww rg
    have hw : WS m 24 0 st st1 :=
      ⟨((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hBG.symm, hm1.kept hwf,
        hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 24) rfl (gN.mono (by decide)) rfl,
        hm1.df, by decide, by decide⟩
    refine .done _ (.inl ⟨by omega, loop177 hK hpre a hw hpc1 (by omega) (fun r hr => reg_all hm1 kp (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)) (reg_of hm1 r15)⟩)
  · exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hC] at hc1
  · -- the claim's assembly, `free(lanes)`
    have hj1 : j + 1 = 1600 := by
      refine Classical.byContradiction fun hne => ?_
      have hne' : BitVec.ofNat 64 (j + 1) ≠ BitVec.ofNat 64 1600 := fun he => hne (by
        have := congrArg BitVec.toNat he
        simp only [BitVec.toNat_ofNat] at this
        omega)
      simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hrbx, hne'] at hc1
    ok_split w177_ok2 with kp di sp l24 cl ww rg
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 1752) :=
      hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 1776) rfl (gN.mono (by decide))
        (by decide)
    have h : CS m 1752 st st1 :=
      ⟨(reg_of hm1 sp).trans (eval_ptr rfl 24), hm1.kept hwf, hf1, hm1.df, by decide, by decide⟩
    have hwW := words_walk hm1 hwf (r := 0) (sz := 87936) (by rw [rg]; rfl) rfl w177_keep
    have hwC := words_walk hm1 hwf (r := 0) (sz := 87936) (by rw [rg]; rfl) rfl cl
    have kw1 : ∀ x ∈ keep177, word st1.data.dmem (G m + BitVec.ofNat 64 x) =
        word st.data.dmem (G m + BitVec.ofNat 64 x) := fun x hx => by
      rw [hwW (x, (Sym.load 0 x 8).eval E) (List.mem_map.mpr ⟨(x, .load 0 x 8), List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩)]
      exact hld x (by have := (show ∀ x ∈ keep177, x + 8 ≤ 87936 by decide) x hx; omega)
    have cw : ∀ p ∈ clTbl, word st1.data.dmem (G m + BitVec.ofNat 64 p.1) = p.2.eval E := fun p hp =>
      hwC (p.1, p.2.eval E) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have c0 : ∀ x, x = 0 ∨ x = 8 ∨ x = 16 → word st1.data.dmem (G m + BitVec.ofNat 64 (1472 + x)) =
        word st.data.dmem (G m + BitVec.ofNat 64 (59488 + x)) := fun x hx => by
      rcases hx with rfl | rfl | rfl
      · exact (cw (1472, .load 0 59488 8) (by simp [clTbl])).trans (hld _ (by decide))
      · exact (cw (1480, .load 0 59496 8) (by simp [clTbl])).trans (hld _ (by decide))
      · exact (cw (1488, .load 0 59504 8) (by simp [clTbl])).trans (hld _ (by decide))
    have cmu : ∀ i < 32, word st1.data.dmem (G m + BitVec.ofNat 64 (1520 + 8 * i)) =
        word st.data.dmem (G m + BitVec.ofNat 64 (33888 + 8 * i)) := fun i hi =>
      (cw (1520 + 8 * i, .load 0 (33888 + 8 * i) 8) (by
        simp only [clTbl, List.mem_append, List.mem_map, List.mem_range]
        exact .inr ⟨i, hi, rfl⟩)).trans (hld _ (by omega))
    refine Eventually.bind (free177 hK hfree hpre a hj1 h kw1 c0 (cw (1496, .lit 1600) (by simp [clTbl]))
      ((cw (1504, .load 0 56 8) (by simp [clTbl])).trans (hld _ (by decide))) (cw (1512, .lit 1600) (by simp [clTbl]))
      cmu (reg_of hm1 di) (reg_all hm1 kp (by simp)) hpc1) fun st2 h2 => .done _ (.inr ⟨hj1, h2⟩)

/-- **The weights' loop, the store and the test** (175 to 162 or 209 at turn `j`). -/
theorem s175 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K)
    (hfree : Spec (Labels.label "free") FreePre FreePost) (j : Nat) :
    HStep C R K (fun m seg rl => H175 C R K k m seg rl j) fun m seg rl st =>
      (j + 1 < 1600 ∧ H162 C R K k m seg rl (j + 1) st) ∨ (j + 1 = 1600 ∧ H209 C R K k m seg rl st) := by
  intro m hpre seg rl st a
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.hk.bd
  have wl := a.wl
  have hj := wl.lt
  have blk := wl.blk
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  have hi : 16 * j + 16 ≤ 25600 := by omega
  have eM := blk.map.shift hi
  have eN := blk.nw.shift hi (by decide)
  have eF : FreshB m (fw m st.data.dmem 24 + BitVec.ofNat 64 (16 * j)) 16 := fun i hi' => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact blk.fr _ (by omega)
  have eA : Apart (fw m st.data.dmem 24 + BitVec.ofNat 64 (16 * j)) 16 (G m) 87936 :=
    freshApart hK hpre (by decide) (by decide) eF (by omega) (by omega)
  have eN' := eN
  unfold NoWrap at eN'
  unfold Apart at eA
  let E := Env.ofMachine st.data [(G m, 87936), (fw m st.data.dmem 24 + BitVec.ofNat 64 (16 * j), 16)]
    (fun _ => 0) (Host.addrOf (k + 177)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩, ⟨eM, eN⟩] [hg, h0, h8, a1, a2, eN', eA]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hm : Match E S175s st.data := by
    match_with using [S175s] [hrsp] [hg, h0, h8, a1, a2, hga]
    refine (show st.data.regs.get64 .r15 = _ from wl.r15).trans ?_
    refine Eq.trans ?_ (eval_ptr (env := E) (r := 1) rfl 8).symm
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  walk_keep hp w175s hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w175s_ok with kp sp l8 l0 ww rg
  have hr : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 r = st.data.regs.get64 r :=
    fun r hr => reg_all hm1 kp (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (fw m st.data.dmem 24 + BitVec.ofNat 64 (16 * j)) 16) := by
    have := hm1.sameOutside_range hwf ww (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl eN (by decide)
    rwa [BitVec.add_zero] at this
  have hP : NPs m st.data.dmem (fw m st.data.dmem 24 + BitVec.ofNat 64 (16 * j)) 16 := fun i hi' => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact wl.ob.ps (fw m st.data.dmem 24, 25600) (by simp) (16 * j + i) (by omega_only [hj, hi'])
  have hG : Apart (fw m st.data.dmem 24 + BitVec.ofNat 64 (16 * j)) 16 base size := by
    have g := blk.g
    have bn := blk.nw
    unfold Apart at g ⊢
    unfold NoWrap at bn
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hBW : BW m (fw m st.data.dmem 24 + BitVec.ofNat 64 (16 * j)) 16 st st1 :=
    ⟨((reg_of hm1 sp).trans (eval_ptr rfl 32)).trans hrsp.symm, hm1.kept hwf, hf1, hm1.df, eF, eN, hG, hP⟩
  have sw0 : word st1.data.dmem (fw m st.data.dmem 24 + BitVec.ofNat 64 (16 * j)) = reg st.data .rax := by
    have := hm1.word hwf (r := 1) (by rw [rg]; rfl) rfl (o := 0) (by decide)
    rw [BitVec.add_zero, l0] at this
    exact this
  have sw8 : word st1.data.dmem (fw m st.data.dmem 24 + BitVec.ofNat 64 (16 * j + 8)) = reg st.data .rdx := by
    have := hm1.word hwf (r := 1) (by rw [rg]; rfl) rfl (o := 8) (by decide)
    rw [l8, BitVec.add_assoc, ← BitVec.ofNat_add] at this
    exact this
  exact s177 hp hK hfree hpre (toA177 hK hpre a hBW hpc1 hr sw0 sw8)

end

end

end X86.Pilot.WitPHead
