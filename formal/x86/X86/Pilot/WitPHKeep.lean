module

public import X86.Pilot.WitPH119
public import X86.Pilot.WitPHMalloc
public import X86.Pilot.WitPHWalk
public import X86.Pilot.WitPWalksKit
public import X86.Code.F.Prove_a5ef7a26
public import X86.Sym

/-!
# `Witness::prove`'s head: what a call keeps

Through a walk to a call site (`CS`) and a call with frame `CX m o n w` whose slot misses the cut's words: `HK`
(`hkCall`); for a call with no slot, the weights' loop state `WL` (`wlCall`). `blkSame`: a block's elements from its
bytes.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept stkR nb2)

@[expose] public section

/-- **A block's elements** from its bytes. -/
theorem blkSame {d d' : DataMem} {p : BitVec 64} {n : Nat}
    (hb : ∀ i < 16 * n, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    ∀ i < n, eAt d' p i = eAt d p i := by
  intro i hi
  unfold eAt
  rw [word_congr (d := d) (d' := d') fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hb _ (by omega),
    word_congr (d := d) (d' := d') fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hb _ (by omega)]

section
variable [XHostV] [AllocModel]

/-- **`HK` through a walk and a call** whose slot lies above the challenges' vectors (or is empty at 32). -/
theorem hkCall {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 st2 : MachineState} (a : HK K m seg rl st) {L : Nat} (h : CS m L st st1) (hL : L ≤ 40)
    {o n w : Nat} (hx : CXOk K o n w) (ho : 864 ≤ o ∨ (n = 0 ∧ o = 32))
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m o n w st1.data)) (hk : Kept st1.data.dmem st2.data.dmem)
    (hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q)
    (hcf2 : CallFrame st.data (PB m) (svWs m) st2.data)
    (hrbp : st2.data.regs.get64 .rbp = st.data.regs.get64 .rbp) : HK K m seg rl st2 := by
  have bd := a.bd
  have kf : ∀ x, 32 ≤ x → x + 8 ≤ 832 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x h1 h2 =>
    hcFw hK hpre bd h hx hf (by omega) (by omega) (by omega)
  have own : ∀ v xs, 64 ≤ v → v + 24 ≤ 864 → OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs →
      OwnV m st2.data.dmem (G m + BitVec.ofNat 64 v) xs := fun v xs h1 h2 hO' =>
    hcOwn hK hpre bd h hx hf hk hlv (by omega) (by omega) (by omega) hO'
  have sg := a.seg
  have rlv := a.rl
  rw [aG] at sg rlv
  refine ⟨hcBody hK hpre bd h hx hsp2 hf hlv hcf2, hcSep hK hpre h hx hf a.sep, a.sgL, a.rlL, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, FsZ.keep (hcPsSame hK hpre bd a.sep h hx hf) a.fz,
    onp_keep (hcPsSame hK hpre bd a.sep h hx hf) (fun o ho => by
      rcases ho with rfl | rfl | rfl | rfl <;> exact kf _ (by decide) (by decide)) a.onp⟩
  · rw [aG]; exact own _ _ (by decide) (by decide) sg
  · rw [aG]; exact own _ _ (by decide) (by decide) rlv
  · exact (kf 32 (by decide) (by decide)).trans a.sg
  · exact (kf 552 (by decide) (by decide)).trans a.sl
  · exact (kf 80 (by decide) (by decide)).trans a.args.ps
  · exact (kf 336 (by decide) (by decide)).trans a.args.self
  · exact (kf 184 (by decide) (by decide)).trans a.args.depth
  · exact (kf 136 (by decide) (by decide)).trans a.args.seg
  · exact (kf 160 (by decide) (by decide)).trans a.args.inst
  · exact (kf 208 (by decide) (by decide)).trans a.args.cmp
  · exact (kf 192 (by decide) (by decide)).trans a.args.cmn
  · exact hrbp.trans a.rbp

/-- **The weights' loop state through a walk and a call with no slot.** -/
theorem wlCall {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {j : Nat} {st st1 st2 : MachineState} (bd : Body K m st) (sep : ∃ dg, Sep K m dg st.data.dmem)
    (a : WL m seg rl j st) {L : Nat} (h : CS m L st st1) (hL : L ≤ 8) {w : Nat} (hx : CXOk K 32 0 w)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m 32 0 w st1.data)) (hk : Kept st1.data.dmem st2.data.dmem)
    (hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q)
    (hcs : ∀ r ∈ [Reg64.r12, .r13, .r14, .r15], st2.data.regs.get64 r = st.data.regs.get64 r) : WL m seg rl j st2 := by
  have kf : ∀ x, 24 ≤ x → 32 + x + 8 ≤ 87936 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x h1 h2 =>
    hcFw hK hpre bd h hx hf (by omega) h2 (.inr (by omega))
  have own : ∀ v xs, 56 ≤ v → v + 24 ≤ 87936 → OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs →
      OwnV m st2.data.dmem (G m + BitVec.ofNat 64 v) xs := fun v xs h1 h2 hO' =>
    hcOwn hK hpre bd h hx hf hk hlv (by omega) h2 (.inr (by omega)) hO'
  have lnv : OwnV m st.data.dmem (at' (B m) 3040) (eqL rl) := a.kp.lanes
  have ptv : OwnV m st.data.dmem (at' (B m) 59456) ((instOf m).drop 4 ++ seg) := a.kp.point
  rw [aG] at lnv ptv
  have b24 := kf 24 (by decide) (by decide)
  have blk := a.blk
  have hbs : ∀ i < 16 * 1600, st2.data.dmem.get? (fw m st.data.dmem 24 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (fw m st.data.dmem 24 + BitVec.ofNat 64 i) := fun i hi =>
    hcFresh hK hpre h hx hf (h.k1 _ (blk.map i hi)) (blk.fr i hi) (not_inRange_of_apart blk.g blk.nw base_nw hi)
  refine ⟨⟨(kf 544 (by decide) (by decide)).trans a.kp.o544, (kf 536 (by decide) (by decide)).trans a.kp.t536,
    ?_, ?_, ?_⟩, a.lt, ?_, fun i hi => ?_,
    (hcs .r14 (by simp)).trans a.r14, (hcs .r12 (by simp)).trans (a.r12.trans (kf 3048 (by decide) (by decide)).symm),
    (hcs .r13 (by simp)).trans (a.r13.trans (kf 3056 (by decide) (by decide)).symm), ?_, ?_⟩
  · show OwnV m st2.data.dmem (at' (B m) 3040) _
    rw [aG]; exact own _ _ (by decide) (by decide) lnv
  · rw [← a.kp.mu]
    show esAt st2.data.dmem (at' (B m) 33856) 16 = esAt st.data.dmem (at' (B m) 33856) 16
    rw [aG]
    refine StackOpenHead.esAt_congr fun o ho => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hcWord hK hpre bd h hx hf (by omega) (by omega) (.inr (by omega))
  · show OwnV m st2.data.dmem (at' (B m) 59456) _
    rw [aG]; exact own _ _ (by decide) (by decide) ptv
  · rw [b24]
    refine ⟨blk.ne, ?_, blk.map.of_kept (h.k1.trans hk), blk.nw, blk.g, blk.fr⟩
    rw [hlv _ (h.k1 _ (by have := blk.map 0 (by decide); rwa [BitVec.add_zero] at this)),
      hcWalkLive hK hpre h]
    exact blk.lv
  · rw [b24, blkSame hbs i (by have := a.lt; omega)]
    exact a.wr i hi
  · exact (hcs .r15 (by simp)).trans (a.r15.trans (by rw [b24]))
  · rw [old_eq fun o ho => kf o (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
      (by rcases ho with rfl | rfl | rfl | rfl <;> decide),
      vb_fw (kf 3040 (by decide) (by decide)) (kf 3048 (by decide) (by decide)),
      vb_fw (kf 59456 (by decide) (by decide)) (kf 59464 (by decide) (by decide)), b24]
    exact a.ob.keep (hcPsSame hK hpre bd sep h hx hf)

end

end

end X86.Pilot.WitPHead
