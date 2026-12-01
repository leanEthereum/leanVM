module

public import X86.Pilot.WitPH219Cuts

/-!
# `Witness::prove`'s head: the copy's kits

`apIn`: a range inside a block keeps the block's apartness. `bwOf`: a walk writing only bytes of the new block is a
`BW`. `ckBW`: `CK` through it. `ckWS`: `CK` through a walk writing the frame word 128.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.WitPModel
  X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt eAt vecE)
open X86.Pilot.WitPChal (G geo aG)

@[expose] public section

/-- A range inside a block is apart from what the block is apart from. -/
theorem apIn {p a : BitVec 64} {N o n k : Nat} (hN : NoWrap p N) (hon : o + n ≤ N) (hn : 0 < n)
    (hA : Apart p N a k) : Apart (p + BitVec.ofNat 64 o) n a k := by
  unfold NoWrap at hN
  unfold Apart at hA ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem cn_pos (m : MachineData) : 0 < cn m := Nat.two_pow_pos _

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- **A walk writing only bytes of the copy's block** is a `BW`. -/
theorem bwOf {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} {seg rl : List V} {p : BitVec 64}
    {st st1 : MachineState} (a : CK C R K m seg rl p st) {o n : Nat} (hn : 0 < n) (hon : o + n ≤ cn m * 16)
    (sp : rspOf st1.data = rspOf st.data) (k1 : Kept st.data.dmem st1.data.dmem)
    (f1 : SameOutside st.data.dmem st1.data.dmem (InRange (p + BitVec.ofNat 64 o) n))
    (df : st1.data.df = st.data.df) : BW m (p + BitVec.ofNat 64 o) n st st1 := by
  have blk := a.blk
  refine ⟨sp, k1, f1, df, fun i hi => ?_, blk.nw.shift hon hn, apIn blk.nw hon hn blk.g, fun i hi => ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact blk.fr _ (by omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact a.ob.ps (p, cn m * 16) List.mem_cons_self (o + i) (by omega)

omit [XHostV] in
/-- The cut's other blocks apart from a range of the copy's block. -/
theorem ckApart {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} {seg rl : List V} {p : BitVec 64}
    {st : MachineState} (a : CK C R K m seg rl p st) {o n : Nat} (hn : 0 < n) (hon : o + n ≤ cn m * 16) :
    ∀ r ∈ [vb st.data.dmem (ab m 8224), vb st.data.dmem (ab m 1440), vb st.data.dmem (ab m 1464)] ++
      old m st.data.dmem, r.2 ≠ 0 → Apart r.1 r.2 (p + BitVec.ofNat 64 o) n := by
  intro r hr hr0
  obtain ⟨obS, obO, -⟩ := a.ob
  have hc0 : cn m * 16 ≠ 0 := by have := cn_pos m; omega
  have hA : Apart p (cn m * 16) r.1 r.2 := by
    rcases List.mem_append.mp hr with hr | hr
    · exact (List.pairwise_cons.mp obS).1 r hr hc0 hr0
    · exact obO _ List.mem_cons_self r hr hc0 hr0
  exact (apIn a.blk.nw hon hn hA).symm

/-- **`CK` through a write to the copy's block.** -/
theorem ckBW {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {p : BitVec 64} {st st1 : MachineState} (a : CK C R K m seg rl p st) {o n : Nat}
    (hn : 0 < n) (hon : o + n ≤ cn m * 16) (h : BW m (p + BitVec.ofNat 64 o) n st st1)
    (hr : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 r = st.data.regs.get64 r) :
    CK C R K m seg rl p st1 := by
  have blk := a.blk
  have hEl := ckApart a hn hon
  have kf : ∀ x, x + 40 ≤ 87936 → fw m st1.data.dmem x = fw m st.data.dmem x := fun x hx => bwFw hK hpre h (by omega)
  have own : ∀ v xs, v + 24 ≤ 87936 →
      vb st.data.dmem (G m + BitVec.ofNat 64 v) ∈ [vb st.data.dmem (ab m 8224), vb st.data.dmem (ab m 1440),
        vb st.data.dmem (ab m 1464)] ++ old m st.data.dmem →
      OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs → OwnV m st1.data.dmem (G m + BitVec.ofNat 64 v) xs :=
    fun v xs h2 hv hO => bwOwn hK hpre h h2 hO fun hc _ => hEl _ hv (by simp only [vb]; omega)
  obtain ⟨cp, cw, cmu⟩ := a.kp.claim
  have cp' : OwnV m st.data.dmem (at' (B m) 1440) _ := cp
  have cw' : OwnV m st.data.dmem (at' (at' (B m) 1440) 24) _ := cw
  have sw' : OwnV m st.data.dmem (at' (B m) 8224) _ := a.sw
  have e1464 : at' (at' (B m) 1440) 24 = G m + BitVec.ofNat 64 1496 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have e1488 : at' (at' (B m) 1440) 48 = G m + BitVec.ofNat 64 1520 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [aG] at cp' sw'
  rw [e1464] at cw'
  refine ⟨bwHK hK hpre a.hk h (fun o' ho _ ho0 => hEl o' (List.mem_append_right _ ho) ho0) (hr .rbp (by simp)),
    bwTr h a.tr, ⟨(kf 544 (by decide)).trans a.kp.o544, (kf 536 (by decide)).trans a.kp.t536, ?_, ?_, ?_⟩, ?_,
    ⟨blk.ne, by rw [bwLive h]; exact blk.lv, blk.map.of_kept h.k1, blk.nw, blk.g, blk.fr⟩, ?_,
    (hr .rbx (by simp)).trans a.rbx, (hr .r13 (by simp)).trans a.r13, (hr .r14 (by simp)).trans a.r14,
    (hr .r15 (by simp)).trans (a.r15.trans (kf 8232 (by decide)).symm)⟩
  · show OwnV m st1.data.dmem (at' (B m) 1440) _
    rw [aG]; exact own _ _ (by decide) (by simp [aG]) cp'
  · show OwnV m st1.data.dmem (at' (at' (B m) 1440) 24) _
    rw [e1464]; exact own _ _ (by decide) (by simp [aG]) cw'
  · rw [← cmu]
    show esAt st1.data.dmem (at' (at' (B m) 1440) 48) 16 = esAt st.data.dmem (at' (at' (B m) 1440) 48) 16
    rw [e1488]
    refine StackOpenHead.esAt_congr fun x hx => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact bwWord hK hpre h (by omega)
  · show OwnV m st1.data.dmem (at' (B m) 8224) _
    rw [aG]; exact own _ _ (by decide) (by simp [aG]) sw'
  · rw [old_eq fun o ho => kf o (by rcases ho with rfl | rfl | rfl | rfl <;> decide),
      vb_fw (kf 8224 (by decide)) (kf 8232 (by decide)), vb_fw (kf 1440 (by decide)) (kf 1448 (by decide)),
      vb_fw (kf 1464 (by decide)) (kf 1472 (by decide))]
    exact a.ob.keep (bwPs h)

/-- **`HK` through a walk writing frame word 128.** -/
theorem hkWS128 {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 : MachineState} (a : HK K m seg rl st) (h : WS m 160 8 st st1)
    (hrbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp) : HK K m seg rl st1 := by
  have kf : ∀ x, x = 32 ∨ x = 552 ∨ x = 80 ∨ x = 336 ∨ x = 184 ∨ x = 136 ∨ x = 160 ∨ x = 208 ∨ x = 192 →
      fw m st1.data.dmem x = fw m st.data.dmem x := fun x hx =>
    hwFw hK hpre h (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have sg := a.seg
  have rlv := a.rl
  rw [aG] at sg rlv
  refine ⟨hwBody hK hpre a.bd h, hwSep hK hpre h a.sep, a.sgL, a.rlL, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hrbp.trans a.rbp, FsZ.keep (hwPs hK hpre a.sep h) a.fz,
    onp_keep (hwPs hK hpre a.sep h) (fun o ho => by
      rcases ho with rfl | rfl | rfl | rfl <;> exact hwFw hK hpre h (by decide) (by simp)) a.onp⟩
  · rw [aG]; exact hwOwn hK hpre h (by decide) (.inr (by decide)) sg
  · rw [aG]; exact hwOwn hK hpre h (by decide) (.inr (by decide)) rlv
  · exact (kf 32 (by simp)).trans a.sg
  · exact (kf 552 (by simp)).trans a.sl
  · exact (kf 80 (by simp)).trans a.args.ps
  · exact (kf 336 (by simp)).trans a.args.self
  · exact (kf 184 (by simp)).trans a.args.depth
  · exact (kf 136 (by simp)).trans a.args.seg
  · exact (kf 160 (by simp)).trans a.args.inst
  · exact (kf 208 (by simp)).trans a.args.cmp
  · exact (kf 192 (by simp)).trans a.args.cmn

/-- **`CK` through a walk writing frame word 128.** -/
theorem ckWS {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {p : BitVec 64} {st st1 : MachineState} (a : CK C R K m seg rl p st) (h : WS m 160 8 st st1)
    (hr : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], st1.data.regs.get64 r = st.data.regs.get64 r) :
    CK C R K m seg rl p st1 := by
  have blk := a.blk
  have kf : ∀ x, 136 ≤ x → 32 + x + 8 ≤ 87936 → fw m st1.data.dmem x = fw m st.data.dmem x := fun x h1 h2 =>
    hwFw hK hpre h h2 (.inr (by omega))
  have own : ∀ v xs, 168 ≤ v → v + 24 ≤ 87936 → OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs →
      OwnV m st1.data.dmem (G m + BitVec.ofNat 64 v) xs := fun v xs h1 h2 hO =>
    hwOwn hK hpre h h2 (.inr (by omega)) hO
  obtain ⟨cp, cw, cmu⟩ := a.kp.claim
  have cp' : OwnV m st.data.dmem (at' (B m) 1440) _ := cp
  have cw' : OwnV m st.data.dmem (at' (at' (B m) 1440) 24) _ := cw
  have sw' : OwnV m st.data.dmem (at' (B m) 8224) _ := a.sw
  have e1464 : at' (at' (B m) 1440) 24 = G m + BitVec.ofNat 64 1496 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have e1488 : at' (at' (B m) 1440) 48 = G m + BitVec.ofNat 64 1520 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [aG] at cp' sw'
  rw [e1464] at cw'
  refine ⟨hkWS128 hK hpre a.hk h (hr .rbp (by simp)), hwTr hK hpre a.hk.sep h a.tr,
    ⟨(kf 544 (by decide) (by decide)).trans a.kp.o544, (kf 536 (by decide) (by decide)).trans a.kp.t536, ?_, ?_,
      ?_⟩, ?_, ⟨blk.ne, by rw [hwLive hK hpre h]; exact blk.lv, blk.map.of_kept h.k1, blk.nw, blk.g, blk.fr⟩, ?_,
    (hr .rbx (by simp)).trans a.rbx, (hr .r13 (by simp)).trans a.r13, (hr .r14 (by simp)).trans a.r14,
    (hr .r15 (by simp)).trans (a.r15.trans (kf 8232 (by decide) (by decide)).symm)⟩
  · show OwnV m st1.data.dmem (at' (B m) 1440) _
    rw [aG]; exact own _ _ (by decide) (by decide) cp'
  · show OwnV m st1.data.dmem (at' (at' (B m) 1440) 24) _
    rw [e1464]; exact own _ _ (by decide) (by decide) cw'
  · rw [← cmu]
    show esAt st1.data.dmem (at' (at' (B m) 1440) 48) 16 = esAt st.data.dmem (at' (at' (B m) 1440) 48) 16
    rw [e1488]
    refine StackOpenHead.esAt_congr fun x hx => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hwWord hK hpre h (by omega) (.inr (by omega))
  · show OwnV m st1.data.dmem (at' (B m) 8224) _
    rw [aG]; exact own _ _ (by decide) (by decide) sw'
  · rw [old_eq fun o ho => kf o (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
      (by rcases ho with rfl | rfl | rfl | rfl <;> decide),
      vb_fw (kf 8224 (by decide) (by decide)) (kf 8232 (by decide) (by decide)),
      vb_fw (kf 1440 (by decide) (by decide)) (kf 1448 (by decide) (by decide)),
      vb_fw (kf 1464 (by decide) (by decide)) (kf 1472 (by decide) (by decide))]
    exact a.ob.keep (hwPs hK hpre a.hk.sep h)

end

end

end X86.Pilot.WitPHead
