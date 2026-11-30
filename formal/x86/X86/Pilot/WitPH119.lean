module

public import X86.Pilot.WitPH96
public import X86.Pilot.WitPHCat2
public import X86.Pilot.WitPHCall3
public import X86.Pilot.WitPHWalks119

/-!
# `Witness::prove`'s head: the point `instance[4..] ++ segment` (walk `w119c`, cut 119 to 150)

Walk `w119c` (the result at 544, `n_log - 4` at 536, `mu` copied back to 33856, the two slices at 8224), then `concat`
by its contract (`catCall`, `catVec`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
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
variable [XHost] [AllocModel]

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


/-- **The point** (119 to 150). -/
theorem s119 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K)
    (hcat : Spec (Labels.label catL) Concat.Pre Concat.Post) : HStep C R K (H119 C R K k) (H150 C R K k) := by
  intro m hpre seg rl st a
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.hk.bd
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 150)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hm : Match E S119c st.data := by match_with using [S119c] [hrsp] [hg, h0, h8, a1, a2, hga]
  walk_keep hp w119c hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w119c_ok with cs dx si di sp l24 kw mw cw ww rg
  have hld : ∀ o, o + 8 ≤ 87936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl gM ho
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 34120) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 34144) rfl (gN.mono (by decide))
      (by decide)
  have h : CS m 34120 st st1 :=
    ⟨(reg_of hm1 sp).trans (eval_ptr rfl 24), hm1.kept hwf, hf1, hm1.df, by decide, by decide⟩
  -- the shape
  have hok := run_ok hpre
  have hsh := hpre.sh
  have hn9 := hsh.nLog
  have hst := hsh.stack
  unfold Shape.stackLog at hst
  have hsg5 := segLog_le5 hsh
  have hil : ilen m = BitVec.ofNat 64 (shapeOf m).nLog := by
    unfold ilen
    rw [← hok.1]
    unfold instN
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- the walk's words
  have hwK := words_walk hm1 hwf (r := 0) (sz := 87936) (by rw [rg]; rfl) rfl kw
  have hwM := words_walk hm1 hwf (r := 0) (sz := 87936) (by rw [rg]; rfl) rfl mw
  have hwC := words_walk hm1 hwf (r := 0) (sz := 87936) (by rw [rg]; rfl) rfl cw
  have kb : ∀ x ∈ keep96, 24 ≤ x ∧ x + 8 ≤ 87936 := by decide
  have kw1 : ∀ x ∈ keep96, word st1.data.dmem (G m + BitVec.ofNat 64 x) =
      word st.data.dmem (G m + BitVec.ofNat 64 x) := fun x hx => by
    rw [hwK (x, (Sym.load 0 x 8).eval E) (List.mem_map.mpr ⟨(x, .load 0 x 8), List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩)]
    exact hld x (kb x hx).2
  have mw1 : ∀ j < 32, word st1.data.dmem (G m + BitVec.ofNat 64 (33888 + 8 * j)) =
      word st.data.dmem (G m + BitVec.ofNat 64 (8256 + 8 * j)) := fun j hj => by
    rw [hwM (33888 + 8 * j, (Sym.load 0 (8256 + 8 * j) 8).eval E) (List.mem_map.mpr
      ⟨(33888 + 8 * j, .load 0 (8256 + 8 * j) 8), List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, rfl⟩)]
    exact hld _ (by omega)
  have cw1 : ∀ p ∈ cat119, word st1.data.dmem (G m + BitVec.ofNat 64 p.1) = p.2.eval E := fun p hp =>
    hwC (p.1, p.2.eval E) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have c576 : word st1.data.dmem (G m + BitVec.ofNat 64 576) = outP m := by
    rw [cw1 (576, .reg .rbx) (by simp [cat119])]
    exact a.rbx
  have c568 : ∀ x, x = 568 ∨ x = 8264 → word st1.data.dmem (G m + BitVec.ofNat 64 x) =
      BitVec.ofNat 64 ((shapeOf m).nLog - 4) := fun x hx => by
    rcases hx with rfl | rfl
    · rw [cw1 (568, .bin .add .W64 (.reg .r13) (.lit 18446744073709551612)) (by simp [cat119])]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 18446744073709551612) = _
      rw [show st.data.regs.get64 .r13 = _ from a.r13, hil, addN]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, Nat.reducePow]
      omega
    · rw [cw1 (8264, .bin .add .W64 (.reg .r13) (.lit 18446744073709551612)) (by simp [cat119])]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 18446744073709551612) = _
      rw [show st.data.regs.get64 .r13 = _ from a.r13, hil, addN]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, Nat.reducePow]
      omega
  have c8256 : word st1.data.dmem (G m + BitVec.ofNat 64 8256) = instP m + BitVec.ofNat 64 64 := by
    rw [cw1 (8256, .bin .add .W64 (.load 0 192 8) (.lit 64)) (by simp [cat119])]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hld 192 (by decide)]
    have := a.hk.args.inst
    unfold fw at this
    rw [aG] at this
    rw [this]
  have c8272 : word st1.data.dmem (G m + BitVec.ofNat 64 8272) = fw m st.data.dmem 792 := by
    rw [cw1 (8272, .reg .r15) (by simp [cat119])]
    exact a.r15
  have c8280 : word st1.data.dmem (G m + BitVec.ofNat 64 8280) = fw m st.data.dmem 800 := by
    rw [cw1 (8280, .reg .r12) (by simp [cat119])]
    exact a.r12
  -- the segment's vector and the instance
  have sgv : OwnV m st.data.dmem (at' (B m) 784) seg := a.hk.seg
  rw [aG] at sgv
  simp only [Nat.reduceAdd] at sgv
  obtain ⟨sV, sE, sF⟩ := sgv
  have hsp : fw m st.data.dmem 792 = ptrAt st.data.dmem (G m + BitVec.ofNat 64 816) := by
    unfold fw ptrAt; rw [aG, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsl : (fw m st.data.dmem 800).toNat = lenAt st.data.dmem (G m + BitVec.ofNat 64 816) := by
    unfold fw lenAt; rw [aG, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsgl : lenAt st.data.dmem (G m + BitVec.ofNat 64 816) = seg.length := by
    rw [← sE]; simp [vecE, esAt]
  have sgL := a.hk.sgL
  obtain ⟨tM, tN, tS, tG, -, -⟩ := hpre.inst
  have hb : ∀ q, InRange (instP m) (16 * instN m) q → ¬PsBlocks m q := fun q hq => hpre.roB q (.inl hq)
  have hsame : ∀ q, InRange (instP m) (16 * instN m) q → st1.data.dmem.get? q = m.dmem.get? q := fun q hq => by
    rw [hf1 q fun hx => nb2 tS tN (stkR hpre (by omega)).2.1 hq (stack_in hpre (by omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hx)]
    exact roSame (by omega) hpre bd hpre.inst hb q hq
  have hin := hok.1
  unfold NoWrap at tN
  -- `concat`'s arguments
  have hdi : Concat.outOf st1.data = G m + BitVec.ofNat 64 59488 := (reg_of hm1 di).trans (eval_ptr rfl 59488)
  have hsi : Concat.srcOf st1.data = G m + BitVec.ofNat 64 8256 := (reg_of hm1 si).trans (eval_ptr rfl 8256)
  have hdx : Concat.nOf st1.data = 2 := by
    unfold Concat.nOf; rw [show reg st1.data .rdx = _ from reg_of hm1 dx]; rfl
  have L0 : Concat.lenAt st1.data.dmem (G m + BitVec.ofNat 64 8256) 0 = (shapeOf m).nLog - 4 := by
    unfold Concat.lenAt Concat.lenWord
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    show (word st1.data.dmem (G m + BitVec.ofNat 64 8264)).toNat = _
    rw [c568 8264 (.inr rfl), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : (shapeOf m).nLog - 4 < 64) (by decide))
  have P0 : Concat.ptrAt st1.data.dmem (G m + BitVec.ofNat 64 8256) 0 = instP m + BitVec.ofNat 64 64 := by
    unfold Concat.ptrAt
    show word st1.data.dmem (G m + BitVec.ofNat 64 8256 + 0#64) = _
    rw [BitVec.add_zero, c8256]
  have L1 : Concat.lenAt st1.data.dmem (G m + BitVec.ofNat 64 8256) 1 = seg.length := by
    unfold Concat.lenAt Concat.lenWord
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    show (word st1.data.dmem (G m + BitVec.ofNat 64 8280)).toNat = _
    rw [c8280, hsl, hsgl]
  have P1 : Concat.ptrAt st1.data.dmem (G m + BitVec.ofNat 64 8256) 1 =
      ptrAt st.data.dmem (G m + BitVec.ofNat 64 816) := by
    unfold Concat.ptrAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    show word st1.data.dmem (G m + BitVec.ofNat 64 8272) = _
    rw [c8272, hsp]
  have hT : Concat.T st1.data = (shapeOf m).nLog - 4 + seg.length := by
    unfold Concat.T; rw [hsi, hdx]; simp [Concat.pre, L0, L1]
  have hseg0 : seg.length ≠ 0 → capAt st.data.dmem (G m + BitVec.ofNat 64 816) ≠ 0 := fun h0 => by
    have := sV.le; omega
  have hslm : ∀ i < 2, Concat.lenAt st1.data.dmem (G m + BitVec.ofNat 64 8256) i ≠ 0 →
      Mapped st1.data.dmem (Concat.ptrAt st1.data.dmem (G m + BitVec.ofNat 64 8256) i)
        (16 * Concat.lenAt st1.data.dmem (G m + BitVec.ofNat 64 8256) i) ∧
      NoWrap (Concat.ptrAt st1.data.dmem (G m + BitVec.ofNat 64 8256) i)
        (16 * Concat.lenAt st1.data.dmem (G m + BitVec.ofNat 64 8256) i) ∧
      Apart (Concat.ptrAt st1.data.dmem (G m + BitVec.ofNat 64 8256) i)
        (16 * Concat.lenAt st1.data.dmem (G m + BitVec.ofNat 64 8256) i) (Stack K m).1 (Stack K m).2 ∧
      Apart (Concat.ptrAt st1.data.dmem (G m + BitVec.ofNat 64 8256) i)
        (16 * Concat.lenAt st1.data.dmem (G m + BitVec.ofNat 64 8256) i) base size := by
    intro i hi hl
    have e64 : (instP m + BitVec.ofNat 64 64).toNat = (instP m).toNat + 64 := toNat_add_ofNat _ _ (by omega)
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [P0, L0]
      unfold Apart at tS tG
      refine ⟨fun j hj => ?_, by unfold NoWrap; rw [e64]; omega, by unfold Apart; rw [e64]; omega,
        by unfold Apart; rw [e64]; omega⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hsame _ (inRange_add tN (by omega))]
      exact tM _ (by omega)
    · rw [P1, L1]
      rw [L1] at hl
      have hc0 := hseg0 hl
      obtain ⟨-, -, oM, oN, oG, -⟩ := sV.own hc0
      have hle : 16 * seg.length ≤ capAt st.data.dmem (G m + BitVec.ofNat 64 816) * 16 := by
        have := sV.le; omega
      have hs1 := gm.s1
      have hs2 := gm.s2
      exact ⟨(oM.of_kept h.k1).mono hle, oN.mono hle,
        freshApart hK hpre (by omega) (by omega) (fun i hi => sF hc0 i (by omega)) (by omega) (by omega),
        oG.mono hle (Nat.le_refl _)⟩
  have htot : 16 * Concat.T st1.data ≤ 9223372036854775800 := by rw [hT]; omega
  have hPre := catPre hK hpre bd h (by decide) (by decide) (by decide) (by decide) hdi hsi hdx (by decide) htot
    hslm
  refine catCall hK hcat hpre bd h (by decide) (by decide) hdi hPre hpc1
    fun st2 hpc2 hsp2 hf hk hlv hcf2 hcs2 hq => ?_
  have hx : CXOk K 59488 24 (stack + 136) := ⟨by decide, by decide, by omega⟩
  have hsl2 : ∀ i < 2, Mapped st1.data.dmem (Concat.ptrAt st1.data.dmem (Concat.srcOf st1.data) i)
      (16 * Concat.lenAt st1.data.dmem (Concat.srcOf st1.data) i) := fun i hi => by
    rw [hsi]
    by_cases hl : Concat.lenAt st1.data.dmem (G m + BitVec.ofNat 64 8256) i = 0
    · rw [hl]; exact fun j hj => absurd hj (by omega)
    · exact (hslm i hi hl).1
  obtain ⟨hO, hFr⟩ := catVec hK hpre bd h (by decide) (by decide) hdi hdx (by rw [hT]; omega) htot hsl2 hq
  rw [hsi, P0, L0, P1, L1] at hO
  -- the point's elements
  have e0 : esAt st1.data.dmem (instP m + BitVec.ofNat 64 64) ((shapeOf m).nLog - 4) = (instOf m).drop 4 := by
    unfold instOf
    rw [esAt_drop _ _ (by omega), hin]
    refine StackOpenHead.esAt_congr fun o ho => word_congr fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hsame _ (inRange_add tN (by omega))
  have e1 : esAt st1.data.dmem (ptrAt st.data.dmem (G m + BitVec.ofNat 64 816)) seg.length = seg := by
    rw [← hsgl]
    conv => rhs; rw [← sE]
    unfold vecE
    refine StackOpenHead.esAt_congr fun o ho => word_congr fun j hj => ?_
    have hc0 : capAt st.data.dmem (G m + BitVec.ofNat 64 816) ≠ 0 := by have := sV.le; omega
    obtain ⟨-, -, -, oN, -, -⟩ := sV.own hc0
    have hle := sV.le
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs1 := gm.s1
    have hs2 := gm.s2
    refine hf1 _ fun hx' => fresh_stk hK hpre (sF hc0 (o + j) (by omega)) (stack_in hpre (by omega) ?_ ?_ hx')
    · rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [toNat_add_ofNat _ _ (by omega)]; omega
  rw [e0, e1] at hO
  exact .done _ <| h150_of hK hpre a h hpc2 hsp2 hf hk hlv hcf2 hcs2 (fun q hq => reg_cs hm1 cs hq) kw1 mw1 c576
    c568 hO hFr

end

end

end X86.Pilot.WitPHead
