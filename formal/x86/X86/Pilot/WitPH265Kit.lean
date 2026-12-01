module

public import X86.Pilot.WitPH265Cuts

/-!
# `Witness::prove`'s head: the slices' kits

`ownS_keep`: a vector by its header words through writes that keep its block. `hkWSx`, `sbWS`: `HK` and `SB`
through a walk writing a frame range between 120 and 160 or between 376 and 568 (region 0's offsets). `bwSB`,
`sbBW`: a walk writing only bytes of the slices' block, `SB` through it.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.WitPModel
  X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt eAt vecE)
open X86.Pilot.WitPChal (G geo aG)

@[expose] public section

/-- **A vector by its header words** through writes that keep its block's bytes and its registry entry. -/
theorem ownS_keep [AllocModel] {m : MachineData} {d d' : DataMem} {c p n : BitVec 64} {xs : List V}
    (h : OwnS m d c p n xs)
    (hb : ∀ i < c.toNat * 16, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i))
    (hl : c.toNat ≠ 0 → live d' p = live d p) : OwnS m d' c p n xs := by
  obtain ⟨⟨hle, hcap, hown, hels⟩, hF⟩ := h
  refine ⟨⟨hle, hcap, fun hc => ?_, ?_⟩, hF⟩
  · obtain ⟨h0, hlv, hM, hN, hG⟩ := hown hc
    exact ⟨h0, by rw [hl hc]; exact hlv, fun i hi => by rw [hb i hi]; exact hM i hi, hN, hG⟩
  · rw [← hels]
    refine StackOpenHead.esAt_congr fun o ho => word_congr fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hb _ (by omega)

/-- `2 ^ slot_log` as a word, as a number. -/
theorem ecnt {m : MachineData} (h : cn m ≤ 1024) : (cnt m).toNat = cn m := by
  unfold cnt cn at *
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

section
variable [XHostV] [AllocModel]

/-- **`HK` through a walk writing a frame range** between 120 and 160 or between 376 and 568. -/
theorem hkWSx {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st st1 : MachineState} (a : HK K m seg rl st) {lo n : Nat} (h : WS m lo n st st1)
    (hlo : (120 ≤ lo ∧ lo + n ≤ 160) ∨ (376 ≤ lo ∧ lo + n ≤ 568))
    (hrbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp) : HK K m seg rl st1 := by
  have kf : ∀ x, x = 32 ∨ x = 552 ∨ x = 80 ∨ x = 336 ∨ x = 184 ∨ x = 136 ∨ x = 160 ∨ x = 208 ∨ x = 192 →
      fw m st1.data.dmem x = fw m st.data.dmem x := fun x hx =>
    hwFw hK hpre h (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  have sg := a.seg
  have rlv := a.rl
  rw [aG] at sg rlv
  refine ⟨hwBody hK hpre a.bd h, hwSep hK hpre h a.sep, a.sgL, a.rlL, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hrbp.trans a.rbp, FsZ.keep (hwPs hK hpre a.sep h) a.fz,
    onp_keep (hwPs hK hpre a.sep h) (fun o ho => by
      rcases ho with rfl | rfl | rfl | rfl <;> exact hwFw hK hpre h (by decide) (by omega)) a.onp⟩
  · rw [aG]; exact hwOwn hK hpre h (by decide) (.inr (by omega)) sg
  · rw [aG]; exact hwOwn hK hpre h (by decide) (.inr (by omega)) rlv
  · exact (kf 32 (by simp)).trans a.sg
  · exact (kf 552 (by simp)).trans a.sl
  · exact (kf 80 (by simp)).trans a.args.ps
  · exact (kf 336 (by simp)).trans a.args.self
  · exact (kf 184 (by simp)).trans a.args.depth
  · exact (kf 136 (by simp)).trans a.args.seg
  · exact (kf 160 (by simp)).trans a.args.inst
  · exact (kf 208 (by simp)).trans a.args.cmp
  · exact (kf 192 (by simp)).trans a.args.cmn

/-- **`SB` through a walk writing a frame range** between 120 and 160 or between 376 and 568. -/
theorem sbWS {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {xs : List (BitVec 64 × Nat)} {st st1 : MachineState} (a : SB C R K m seg rl xs st)
    {lo n : Nat} (h : WS m lo n st st1) (hlo : (120 ≤ lo ∧ lo + n ≤ 160) ∨ (376 ≤ lo ∧ lo + n ≤ 568))
    (hrbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp) : SB C R K m seg rl xs st1 := by
  have kf : ∀ x, 536 ≤ x ∨ x = 128 → 32 + x + 8 ≤ 87936 → fw m st1.data.dmem x = fw m st.data.dmem x :=
    fun x h1 h2 => hwFw hK hpre h h2 (by omega)
  have own : ∀ v xs, 568 ≤ v → v + 24 ≤ 87936 → OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs →
      OwnV m st1.data.dmem (G m + BitVec.ofNat 64 v) xs := fun v xs h1 h2 hO =>
    hwOwn hK hpre h h2 (.inr (by omega)) hO
  obtain ⟨cp, cw, cmu⟩ := a.kp.claim
  have cp' : OwnV m st.data.dmem (at' (B m) 1440) _ := cp
  have cw' : OwnV m st.data.dmem (at' (at' (B m) 1440) 24) _ := cw
  have e1464 : at' (at' (B m) 1440) 24 = G m + BitVec.ofNat 64 1496 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have e1488 : at' (at' (B m) 1440) 48 = G m + BitVec.ofNat 64 1520 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [aG] at cp'
  rw [e1464] at cw'
  have w128 := kf 128 (.inr rfl) (by decide)
  refine ⟨hkWSx hK hpre a.hk h hlo hrbp, hwTr hK hpre a.hk.sep h a.tr,
    ⟨(kf 544 (.inl (by decide)) (by decide)).trans a.kp.o544, (kf 536 (.inl (by decide)) (by decide)).trans a.kp.t536,
      ?_, ?_, ?_⟩, ?_, ?_⟩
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
  · rw [w128]
    refine ownS_keep a.wws (fun i hi => hwHeap hK hpre h (fresh_stk hK hpre (a.wws.2 (by omega) i hi)))
      fun _ => hwLive hK hpre h _
  · rw [old_eq fun o ho => kf o (.inl (by rcases ho with rfl | rfl | rfl | rfl <;> decide))
      (by rcases ho with rfl | rfl | rfl | rfl <;> decide),
      vb_fw (kf 1440 (.inl (by decide)) (by decide)) (kf 1448 (.inl (by decide)) (by decide)),
      vb_fw (kf 1464 (.inl (by decide)) (by decide)) (kf 1472 (.inl (by decide)) (by decide)), w128]
    exact a.ob.keep (hwPs hK hpre a.hk.sep h)

omit [XHostV] in
/-- **A walk writing only bytes of the slices' block** is a `BW`. -/
theorem bwSB {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} {seg rl : List V} {p : BitVec 64} {N : Nat}
    {st st1 : MachineState} (a : SB C R K m seg rl [(p, N)] st) (blk : NB m st.data.dmem p N) {o n : Nat}
    (hn : 0 < n) (hon : o + n ≤ N) (sp : rspOf st1.data = rspOf st.data) (k1 : Kept st.data.dmem st1.data.dmem)
    (f1 : SameOutside st.data.dmem st1.data.dmem (InRange (p + BitVec.ofNat 64 o) n))
    (df : st1.data.df = st.data.df) : BW m (p + BitVec.ofNat 64 o) n st st1 := by
  refine ⟨sp, k1, f1, df, fun i hi => ?_, blk.nw.shift hon hn, apIn blk.nw hon hn blk.g, fun i hi => ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact blk.fr _ (by omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact a.ob.ps (p, N) List.mem_cons_self (o + i) (by omega)

/-- **`SB` through a write to the slices' block.** -/
theorem sbBW {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {p : BitVec 64} {N : Nat} {st st1 : MachineState} (a : SB C R K m seg rl [(p, N)] st)
    (blk : NB m st.data.dmem p N) {o n : Nat} (hn : 0 < n) (hon : o + n ≤ N)
    (h : BW m (p + BitVec.ofNat 64 o) n st st1)
    (hrbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp) : SB C R K m seg rl [(p, N)] st1 := by
  obtain ⟨obS, obO, -⟩ := a.ob
  have hN0 : N ≠ 0 := by omega
  -- every other block the cut knows is apart from the written range
  have hEl : ∀ r ∈ [(fw m st.data.dmem 128, cn m * 16), vb st.data.dmem (ab m 1440), vb st.data.dmem (ab m 1464)] ++
      old m st.data.dmem, r.2 ≠ 0 → Apart r.1 r.2 (p + BitVec.ofNat 64 o) n := by
    intro r hr hr0
    have hA : Apart p N r.1 r.2 := by
      rcases List.mem_append.mp hr with hr | hr
      · exact (List.pairwise_cons.mp obS).1 r hr hN0 hr0
      · exact obO _ List.mem_cons_self r hr hN0 hr0
    exact (apIn blk.nw hon hn hA).symm
  have kf : ∀ x, x + 40 ≤ 87936 → fw m st1.data.dmem x = fw m st.data.dmem x := fun x hx => bwFw hK hpre h (by omega)
  have own : ∀ v xs, v + 24 ≤ 87936 →
      vb st.data.dmem (G m + BitVec.ofNat 64 v) ∈ [(fw m st.data.dmem 128, cn m * 16), vb st.data.dmem (ab m 1440),
        vb st.data.dmem (ab m 1464)] ++ old m st.data.dmem →
      OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs → OwnV m st1.data.dmem (G m + BitVec.ofNat 64 v) xs :=
    fun v xs h2 hv hO => bwOwn hK hpre h h2 hO fun hc _ => hEl _ hv (by simp only [vb]; omega)
  obtain ⟨cp, cw, cmu⟩ := a.kp.claim
  have cp' : OwnV m st.data.dmem (at' (B m) 1440) _ := cp
  have cw' : OwnV m st.data.dmem (at' (at' (B m) 1440) 24) _ := cw
  have e1464 : at' (at' (B m) 1440) 24 = G m + BitVec.ofNat 64 1496 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have e1488 : at' (at' (B m) 1440) 48 = G m + BitVec.ofNat 64 1520 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [aG] at cp'
  rw [e1464] at cw'
  have w128 := kf 128 (by decide)
  have hW := hEl (fw m st.data.dmem 128, cn m * 16) (by simp)
  have hc : (cnt m).toNat = cn m := ecnt (cn_le hpre).2
  have wN := (a.wws.1.own (by rw [hc]; have := cn_pos m; omega)).2.2.2.1
  rw [hc] at wN
  refine ⟨bwHK hK hpre a.hk h (fun o' ho _ ho0 => hEl o' (List.mem_append_right _ ho) ho0) hrbp,
    bwTr h a.tr, ⟨(kf 544 (by decide)).trans a.kp.o544, (kf 536 (by decide)).trans a.kp.t536, ?_, ?_, ?_⟩, ?_, ?_⟩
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
  · rw [w128]
    refine ownS_keep a.wws (fun i hi => bwOut h fun hx => ?_) fun _ => bwLive h _
    rw [hc] at hi
    exact not_inRange_of_apart (hW (by have := cn_pos m; omega)) wN h.nw hi hx
  · rw [old_eq fun o ho => kf o (by rcases ho with rfl | rfl | rfl | rfl <;> decide),
      vb_fw (kf 1440 (by decide)) (kf 1448 (by decide)), vb_fw (kf 1464 (by decide)) (kf 1472 (by decide)), w128]
    exact a.ob.keep (bwPs h)

end

end

end X86.Pilot.WitPHead
