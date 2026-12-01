module

public import X86.Pilot.WitPH90
public import X86.Pilot.WitPHFree2
public import X86.Pilot.WitPHWalks96
public import X86.Code.F.Prove_a5ef7a26
public import X86.Sym
public import X86.Pilot.WitPHCat2
public import X86.Pilot.WitPHCall3

/-!
# `Witness::prove`'s head: the point `instance[4..] ++ segment` (walk `w119c`, cut 119 to 150)

Walk `w119c` (the result at 544, `n_log - 4` at 536, `mu` copied back to 33856, the two slices at 8224), then `concat`
by its contract (`catCall`, `catVec`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove_a5ef7a26
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept stkR nb2 run_ok)

@[expose] public section

/-- The segment count's log is at most 5. -/
theorem segLog_le5 {s : Shape} (h : s.Ok) : s.segLog ≤ 5 := by
  have := WitPChal.seg_mem h
  unfold Shape.segLog
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with e | e | e | e | e | e | e | e <;> rw [e] <;> decide

section
variable [XHostV] [AllocModel]

/-- **Cut 150 from `concat`'s return**: the walk's words, the frame and the point. -/
theorem h150_of {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 st2 : MachineState} (a : H119 C R K k m seg rl st) (h : CS m 34120 st st1)
    (hpc2 : st2.pc = Host.addrOf (k + 150)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m 59488 24 (stack + 136) st1.data))
    (hk : Kept st1.data.dmem st2.data.dmem)
    (hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q)
    (hcf2 : CallFrame st.data (PB m) (svWs m) st2.data)
    (hcs2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r)
    (hcs1 : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = st.data.regs.get64 r)
    (kw1 : ∀ x ∈ keep96, word st1.data.dmem (G m + BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 x))
    (mw1 : ∀ j < 32, word st1.data.dmem (G m + BitVec.ofNat 64 (33888 + 8 * j)) =
      word st.data.dmem (G m + BitVec.ofNat 64 (8256 + 8 * j)))
    (c576 : word st1.data.dmem (G m + BitVec.ofNat 64 576) = outP m)
    (c568 : ∀ x, x = 568 ∨ x = 8264 → word st1.data.dmem (G m + BitVec.ofNat 64 x) =
      BitVec.ofNat 64 ((shapeOf m).nLog - 4))
    (hO : OwnV m st2.data.dmem (G m + BitVec.ofNat 64 59488) ((instOf m).drop 4 ++ seg))
    (hFr : ∀ i < capAt st2.data.dmem (G m + BitVec.ofNat 64 59488) * 16,
      st1.data.dmem.get? (ptrAt st2.data.dmem (G m + BitVec.ofNat 64 59488) + BitVec.ofNat 64 i) = none) :
    H150 C R K k m seg rl st2 := by
  have bd := a.hk.bd
  have hx : CXOk K 59488 24 (stack + 136) := ⟨by decide, by decide, by omega⟩
  have kb : ∀ x ∈ keep96, 24 ≤ x ∧ x + 8 ≤ 87936 := by decide
  -- what the call keeps
  have kx : ∀ x ∈ keep96, x + 8 ≤ 59488 := by decide
  have kw : ∀ x ∈ keep96, word st2.data.dmem (G m + BitVec.ofNat 64 x) =
      word st.data.dmem (G m + BitVec.ofNat 64 x) := fun x hx' =>
    (hcWord1 hK hpre bd h hx hf (kb x hx').1 (kb x hx').2 (.inl (kx x hx'))).trans (kw1 x hx')
  have kf : ∀ o, 32 + o ∈ keep96 → fw m st2.data.dmem o = fw m st.data.dmem o := fun o ho => by
    unfold fw; rw [aG]; exact kw _ ho
  have cr : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    (hcs2 q hq).trans (hcs1 q hq)
  have own : ∀ v xs, v + 0 ∈ keep96 → v + 8 ∈ keep96 → v + 16 ∈ keep96 →
      OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs → OwnV m st2.data.dmem (G m + BitVec.ofNat 64 v) xs :=
    fun v xs h0 h8 h16 hO' => hcOwn2 hK hpre h hx hf hk hlv hO' fun x hx' => by
      rcases hx' with rfl | rfl | rfl
      · exact kw _ h0
      · exact kw _ h8
      · exact kw _ h16
  have w1 : ∀ x, 24 ≤ x → x + 8 ≤ 59488 → word st2.data.dmem (G m + BitVec.ofNat 64 x) =
      word st1.data.dmem (G m + BitVec.ofNat 64 x) := fun x h1 h2 =>
    hcWord1 hK hpre bd h hx hf h1 (by omega) (.inl h2)
  have sg := a.hk.seg
  have rlv := a.hk.rl
  have lnv : OwnV m st.data.dmem (at' (B m) 3040) (eqL rl) := a.lanes
  rw [aG] at sg rlv lnv
  refine ⟨hpc2, ⟨hcBody hK hpre bd h hx hsp2 hf hlv hcf2, hcSep hK hpre h hx hf a.hk.sep, a.hk.sgL,
    a.hk.rlL, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
      FsZ.keep (hcPsSame hK hpre bd a.hk.sep h hx hf) a.hk.fz,
      onp_keep (hcPsSame hK hpre bd a.hk.sep h hx hf) (fun o ho => by
        rcases ho with rfl | rfl | rfl | rfl <;> exact kf _ (by decide)) a.hk.onp⟩,
      hcTr hK hpre bd a.hk.sep h hx hf hk hlv a.tr,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [aG]; exact own _ _ (by decide) (by decide) (by decide) sg
  · rw [aG]; exact own _ _ (by decide) (by decide) (by decide) rlv
  · exact (kf 32 (by decide)).trans a.hk.sg
  · exact (kf 552 (by decide)).trans a.hk.sl
  · exact (kf 80 (by decide)).trans a.hk.args.ps
  · exact (kf 336 (by decide)).trans a.hk.args.self
  · exact (kf 184 (by decide)).trans a.hk.args.depth
  · exact (kf 136 (by decide)).trans a.hk.args.seg
  · exact (kf 160 (by decide)).trans a.hk.args.inst
  · exact (kf 208 (by decide)).trans a.hk.args.cmp
  · exact (kf 192 (by decide)).trans a.hk.args.cmn
  · exact (cr .rbp rfl).trans a.hk.rbp
  · unfold fw; rw [aG]; exact (w1 576 (by decide) (by decide)).trans c576
  · unfold fw; rw [aG]; exact (w1 568 (by decide) (by decide)).trans (c568 568 (.inl rfl))
  · show OwnV m st2.data.dmem (at' (B m) 3040) _
    rw [aG]; exact own _ _ (by decide) (by decide) (by decide) lnv
  · rw [← a.mu]
    show esAt st2.data.dmem (at' (B m) 33856) 16 = esAt st.data.dmem (at' (B m) 8224) 16
    rw [aG, aG]
    unfold esAt
    refine List.map_congr_left fun j hj => ?_
    have hj' : j < 16 := List.mem_range.mp hj
    unfold eAt
    have w2 : ∀ x, x < 256 → x % 8 = 0 → word st2.data.dmem (G m + BitVec.ofNat 64 (32 + 33856) +
        BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 (32 + 8224) + BitVec.ofNat 64 x) :=
      fun x hx' h8' => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
          w1 _ (by omega) (by omega)]
        have := mw1 (x / 8) (by omega)
        rw [show 33888 + 8 * (x / 8) = 32 + 33856 + x by omega, show 8256 + 8 * (x / 8) = 32 + 8224 + x by omega]
          at this
        exact this
    rw [w2 _ (by omega) (by omega), w2 _ (by omega) (by omega)]
  · show OwnV m st2.data.dmem (at' (B m) 59456) _
    rw [aG]
    exact hO
  · rw [old_eq fun o ho => kf o (by rcases ho with rfl | rfl | rfl | rfl <;> decide),
      vb_fw (kf 3040 (by decide)) (kf 3048 (by decide))]
    show OwnB _ _ _ (vb st2.data.dmem (at' (B m) 59456) :: _)
    rw [aG m 59456]
    have hm' : ∀ r ∈ [vb st.data.dmem (ab m 3040)] ++ old m st.data.dmem, r.2 ≠ 0 →
        Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := by
      intro r hr
      simp only [old, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact vecAt_map a.lanes.1
      · exact vecAt_map a.hk.seg.1
      · exact vecAt_map a.hk.rl.1
    exact ownB_alloc hpre bd a.hk.sep a.tr.2 h.k1 a.ob hm' hFr (hcPsSame hK hpre bd a.hk.sep h hx hf)


end

end

end X86.Pilot.WitPHead
