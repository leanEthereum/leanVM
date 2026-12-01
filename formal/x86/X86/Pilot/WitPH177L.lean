module

public import X86.Pilot.WitPH175

/-!
# `Witness::prove`'s head: the weights' loop, back to its head (177 to 162)

`hkWS`: `HK` through a walk writing only below frame offset 32 (or above the challenges' vectors). `loop177`: from
`A177` and a walk writing nothing (R15 advanced by 16), cut 162 at turn `j + 1`.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept stkR nb2)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **`HK` through a walk between cuts** writing below frame offset 32 or above the challenges' vectors. -/
theorem hkWS {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 : MachineState} (a : HK K m seg rl st) {lo n : Nat} (h : WS m lo n st st1)
    (hlo : 864 ≤ lo ∨ lo + n ≤ 64) (hrbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp) :
    HK K m seg rl st1 := by
  have kf : ∀ x, 32 ≤ x → x + 8 ≤ 832 → fw m st1.data.dmem x = fw m st.data.dmem x := fun x h1 h2 =>
    hwFw hK hpre h (by omega) (by omega)
  have sg := a.seg
  have rlv := a.rl
  rw [aG] at sg rlv
  refine ⟨hwBody hK hpre a.bd h, hwSep hK hpre h a.sep, a.sgL, a.rlL, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hrbp.trans a.rbp, FsZ.keep (hwPs hK hpre a.sep h) a.fz,
    onp_keep (hwPs hK hpre a.sep h) (fun o ho => by
      rcases ho with rfl | rfl | rfl | rfl <;> exact kf _ (by decide) (by decide)) a.onp⟩
  · rw [aG]; exact hwOwn hK hpre h (by decide) (by omega) sg
  · rw [aG]; exact hwOwn hK hpre h (by decide) (by omega) rlv
  · exact (kf 32 (by decide) (by decide)).trans a.sg
  · exact (kf 552 (by decide) (by decide)).trans a.sl
  · exact (kf 80 (by decide) (by decide)).trans a.args.ps
  · exact (kf 336 (by decide) (by decide)).trans a.args.self
  · exact (kf 184 (by decide) (by decide)).trans a.args.depth
  · exact (kf 136 (by decide) (by decide)).trans a.args.seg
  · exact (kf 160 (by decide) (by decide)).trans a.args.inst
  · exact (kf 208 (by decide) (by decide)).trans a.args.cmp
  · exact (kf 192 (by decide) (by decide)).trans a.args.cmn

/-- **Back to the loop's head** (177 to 162, turn `j + 1`). -/
theorem loop177 {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {j : Nat} {st st1 : MachineState} (a : A177 C R K k m seg rl j st) (h : WS m 24 0 st st1)
    (hpc : st1.pc = Host.addrOf (k + 162)) (hlt : j + 1 < 1600)
    (hr : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14], st1.data.regs.get64 r = st.data.regs.get64 r)
    (h15 : st1.data.regs.get64 .r15 = 16#64 + st.data.regs.get64 .r15) : H162 C R K k m seg rl (j + 1) st1 := by
  have wl := a.wl
  have kf : ∀ x, x + 40 ≤ 87936 → fw m st1.data.dmem x = fw m st.data.dmem x := fun x hx =>
    hwFw hK hpre h (by omega) (.inr (by omega))
  have b24 := kf 24 (by decide)
  have own : ∀ v xs, 64 ≤ v → v + 24 ≤ 87936 → OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs →
      OwnV m st1.data.dmem (G m + BitVec.ofNat 64 v) xs := fun v xs h1 h2 hO =>
    hwOwn hK hpre h h2 (.inr (by omega)) hO
  have lnv : OwnV m st.data.dmem (at' (B m) 3040) (eqL rl) := wl.kp.lanes
  have ptv : OwnV m st.data.dmem (at' (B m) 59456) ((instOf m).drop 4 ++ seg) := wl.kp.point
  rw [aG] at lnv ptv
  have blk := wl.blk
  have heap : ∀ i < 25600, st1.data.dmem.get? (fw m st.data.dmem 24 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (fw m st.data.dmem 24 + BitVec.ofNat 64 i) := fun i hi =>
    hwHeap hK hpre h (fresh_stk hK hpre (blk.fr i hi))
  refine ⟨hpc, hkWS hK hpre a.hk h (.inr (by decide)) (hr .rbp (by simp)), hwTr hK hpre a.hk.sep h a.tr,
    ⟨⟨(kf 544 (by decide)).trans wl.kp.o544, (kf 536 (by decide)).trans wl.kp.t536, ?_, ?_, ?_⟩, hlt, ?_,
    fun i hi => ?_, (hr .r14 (by simp)).trans wl.r14,
    (hr .r12 (by simp)).trans (wl.r12.trans (kf 3048 (by decide)).symm),
    (hr .r13 (by simp)).trans (wl.r13.trans (kf 3056 (by decide)).symm), ?_, ?_⟩,
    (hr .rbx (by simp)).trans a.rbx⟩
  · show OwnV m st1.data.dmem (at' (B m) 3040) _
    rw [aG]; exact own _ _ (by decide) (by decide) lnv
  · rw [← wl.kp.mu]
    show esAt st1.data.dmem (at' (B m) 33856) 16 = esAt st.data.dmem (at' (B m) 33856) 16
    rw [aG]
    refine StackOpenHead.esAt_congr fun o ho => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hwWord hK hpre h (by omega) (.inr (by omega))
  · show OwnV m st1.data.dmem (at' (B m) 59456) _
    rw [aG]; exact own _ _ (by decide) (by decide) ptv
  · rw [b24]
    refine ⟨blk.ne, ?_, blk.map.of_kept h.k1, blk.nw, blk.g, blk.fr⟩
    rw [hwLive hK hpre h]; exact blk.lv
  · rw [b24, blkSame (n := 1600) (fun i hi => heap i hi) i (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact wl.wr i hi
    · exact a.wj
  · show st1.data.regs.get64 .r15 = _
    rw [h15, show st.data.regs.get64 .r15 = _ from wl.r15, b24, BitVec.add_comm (16#64), BitVec.add_assoc,
      show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    congr 2
  · rw [old_eq fun o ho => kf o (by rcases ho with rfl | rfl | rfl | rfl <;> decide),
      vb_fw (kf 3040 (by decide)) (kf 3048 (by decide)), vb_fw (kf 59456 (by decide)) (kf 59464 (by decide)), b24]
    exact wl.ob.keep (hwPs hK hpre a.hk.sep h)

end

end

end X86.Pilot.WitPHead
