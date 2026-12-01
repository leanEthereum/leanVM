module

public import X86.Pilot.WitPH317P

/-!
# `Witness::prove`'s head: cut 324 from `eq_sums`' postcondition

`esX`: `eq_sums`' frame as a callee's (`CX`: the output slot at frame 8224, `stack + D + 944` bytes of stack).
`esWords`: the output holds `eqSumsM`'s words (`sumV317` over the instance and the committed chunks). `post317`:
cut 324, the words' block joining the owned ones.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt eAt vecE wsAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept run_ok stkR nb2
  instOf_length cmOf_length)

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- `eq_sums`' frame as a callee's (`CX`): the output's 24 bytes, its window, the registry, fresh bytes. -/
theorem esX {m : MachineData} {D : Nat} {m1 m2 : MachineData} (hq : EqSums.Post D m1 m2)
    (hdi : EqSums.outOf m1 = G m + BitVec.ofNat 64 8256) (hsp : rspOf m1 = G m + BitVec.ofNat 64 24) :
    SameOutside m1.dmem m2.dmem (CX m 8256 24 (stack + D + 944) m1) := by
  refine hq.2.2.2.2.2.1.mono fun q hx => ?_
  rcases hx with h' | h' | h' | h'
  · rw [hdi] at h'; exact .inl h'
  · unfold MallocKit.W at h'
    rw [hsp, EqSums.fr_eq, ← Nat.add_assoc] at h'
    exact .inr (.inr (.inr h'))
  · exact .inr (.inr (.inl h'))
  · exact .inr (.inl h')

/-- **`eq_sums`' sums** at its call are `eqSumsM`'s words. -/
theorem esWords {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {p : BitVec 64} {st st1 : MachineState} (a : M317 C R K k m seg rl p st) (h : CS m 8 st st1)
    (hsi : EqSums.pP st1.data = instP m) (hdx : EqSums.nOf st1.data = (shapeOf m).nLog)
    (hcx : EqSums.cP st1.data = p) (hr8 : EqSums.cN st1.data = cn m) :
    ∀ t < cn m, EqSums.sumV st1.data t = (eqSumsM (shapeOf m) (cmOf m) (instOf m)).getD t 0 := by
  have bd := a.sb.hk.bd
  have hok := run_ok hpre
  obtain ⟨hb1, hb2, hb3, hnn⟩ := nvBounds hpre
  have iro := hpre.inst
  have cro := hpre.cm
  have iS1 := roSame1 hK hpre bd h iro fun q hq => hpre.roB q (.inl hq)
  have cS1 := roSame1 hK hpre bd h cro fun q hq => hpre.roB q (.inr hq)
  have iN := iro.2.1
  have cN0 := cro.2.1
  have ecm : cmN m = nv m * cn m := by
    rw [hok.2]; unfold Shape.stackLog nv cn; rw [Nat.pow_add]
  refine sumV317 (by rw [hdx, instOf_length, hok.1]) (fun k hk => ?_) hr8 ?_ (fun t ht => (colAt hK hpre a h hcx ht).2)
    fun t ht j hj => ?_
  · rw [instOf_length] at hk
    have e : (instOf m).getD k 0 = eAt m.dmem (instP m) k := by
      unfold instOf esAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]
    unfold EqSums.rV
    rw [hsi, e, elOf_eAt]
    have w : ∀ o, o + 8 ≤ 16 * instN m → word st1.data.dmem (instP m + BitVec.ofNat 64 o) =
        word m.dmem (instP m + BitVec.ofNat 64 o) := fun o ho => word_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact iS1 _ (inRange_add iN (by omega))
    have w8 : word st1.data.dmem (instP m + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8) =
        word m.dmem (instP m + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact w _ (by omega)
    rw [w8, w (16 * k) (by omega)]
  · rw [cmOf_length, hok.2]; unfold Shape.stackLog cn
    rw [Nat.pow_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  · unfold EqSums.colW
    rw [(colAt hK hpre a h hcx ht).1]
    have hj' : j < nv m := hj
    have h1 : (t + 1) * nv m ≤ cn m * nv m := Nat.mul_le_mul_right _ ht
    rw [Nat.succ_mul] at h1
    have h2 : cn m * nv m = nv m * cn m := Nat.mul_comm _ _
    have e : 8 * nv m * t + 8 * j = 8 * (t * 2 ^ (shapeOf m).nLog + j) := by
      unfold nv; rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm (2 ^ _) t]
    have hi : t * 2 ^ (shapeOf m).nLog + j < cmN m := by
      rw [ecm]; unfold nv at h1 h2 hj' ⊢; omega
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, e]
    unfold cmOf wsAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    exact word_congr fun i hi' => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact cS1 _ (inRange_add cN0 (by omega))

/-- **Cut 324 from `eq_sums`' postcondition.** -/
theorem post317 {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {D : Nat} (hD : D + 1000 ≤ K)
    {m : MachineData} (hpre : Pre C R K m) {seg rl : List V} {p : BitVec 64} {st st1 st2 : MachineState}
    (a : M317 C R K k m seg rl p st) (h : CS m 8 st st1)
    (hdi : EqSums.outOf st1.data = G m + BitVec.ofNat 64 8256) (hsi : EqSums.pP st1.data = instP m)
    (hdx : EqSums.nOf st1.data = (shapeOf m).nLog) (hcx : EqSums.cP st1.data = p)
    (hr8 : EqSums.cN st1.data = cn m)
    (hr : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13], st1.data.regs.get64 r = st.data.regs.get64 r)
    (hr15 : st1.data.regs.get64 .r15 = G m + BitVec.ofNat 64 8256) (hq : EqSums.Post D st1.data st2.data)
    (hpc2 : st2.pc = Host.addrOf (k + 324))
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) (hcf2 : CallFrame st.data (PB m) (svWs m) st2.data) :
    H324 C R K k m seg rl st2 := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have sb := a.sb
  have bd := sb.hk.bd
  have blk := a.blk
  have hcl := (cn_le hpre).2
  have hcp := cn_pos m
  have hc := ecnt hcl
  have hS := esX hq hdi h.sp
  have hW := esWords hK hpre a h hsi hdx hcx hr8
  obtain ⟨q0, q16, qB, qlvO, qT, -, qsv⟩ := hq
  obtain ⟨qne, -, qF, qlv⟩ := qB (by rw [hr8]; exact hcp)
  rw [hdi, hr8] at q0 q16
  rw [hr8] at qF qlv qT
  have hx : CXOk K 8256 24 (stack + D + 944) := ⟨by decide, by decide, by omega⟩
  have qk := qsv.2.1
  have hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q := fun q hq1 =>
    qlvO q (fun he => by
      have := qF.2.1 0 (by omega)
      rw [BitVec.add_zero, ← he] at this
      rw [this] at hq1
      exact absurd hq1 (by decide)) hq1
  have kf : ∀ x, 32 ≤ x → 32 + x + 8 ≤ 8256 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x h1 h2 =>
    hcFw hK hpre bd h hx hS (by omega) (by omega) (.inl h2)
  have own : ∀ v xs, 64 ≤ v → v + 24 ≤ 8256 → OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs →
      OwnV m st2.data.dmem (G m + BitVec.ofNat 64 v) xs := fun v xs h1 h2 hO =>
    hcOwn hK hpre bd h hx hS qk hlv (by omega) (by omega) (.inl h2) hO
  obtain ⟨cp, cw, cmu⟩ := sb.kp.claim
  have cp' : OwnV m st.data.dmem (at' (B m) 1440) _ := cp
  have cw' : OwnV m st.data.dmem (at' (at' (B m) 1440) 24) _ := cw
  have e1464 : at' (at' (B m) 1440) 24 = G m + BitVec.ofNat 64 1496 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have e1488 : at' (at' (B m) 1440) 48 = G m + BitVec.ofNat 64 1520 := by
    rw [aG, at', BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [aG] at cp'
  rw [e1464] at cw'
  have eo : (G m + BitVec.ofNat 64 8256).toNat = (G m).toNat + 8256 := toNat_add_ofNat _ _ (by omega)
  obtain ⟨oM, oN, -⟩ := bd_stk hpre (by omega) bd (b := G m + BitVec.ofNat 64 8256) (n := 24)
    (by rw [eo]; omega) (by rw [eo]; omega)
  have wO := sb.wws.1.own (by rw [hc]; omega)
  rw [hc] at wO
  have w128 := kf 128 (by decide) (by decide)
  have r13 : reg st2.data .r13 = p := (qsv.1 .r13 rfl).trans ((hr .r13 (by simp)).trans a.r13)
  have hp0 := blk.map 0 (by omega)
  rw [BitVec.add_zero] at hp0
  have sP8 : word st2.data.dmem (G m + BitVec.ofNat 64 8256 + BitVec.ofNat 64 8) = EqSums.sP st1.data st2.data := by
    unfold EqSums.sP; rw [hdi]
  rw [Nat.mul_comm 16] at qF qlv
  refine ⟨hpc2, hkCall hK hpre sb.hk h (by decide) hx (.inl (by decide)) hsp2 hS qk hlv hcf2
    ((qsv.1 .rbp rfl).trans (hr .rbp (by simp))), hcTr hK hpre bd sb.hk.sep h hx hS qk hlv sb.tr,
    ⟨⟨(kf 544 (by decide) (by decide)).trans sb.kp.o544, (kf 536 (by decide) (by decide)).trans sb.kp.t536, ?_, ?_,
      ?_⟩, ?_, (kf 120 (by decide) (by decide)).trans a.w120, (qsv.1 .rbx rfl).trans ((hr .rbx (by simp)).trans a.rbx)⟩,
    ?_, (qsv.1 .r12 rfl).trans ((hr .r12 (by simp)).trans a.r12), (qsv.1 .r15 rfl).trans (hr15.trans (aG m 8224).symm),
    ?_, ?_⟩
  · show OwnV m st2.data.dmem (at' (B m) 1440) _
    rw [aG]; exact own _ _ (by decide) (by decide) cp'
  · show OwnV m st2.data.dmem (at' (at' (B m) 1440) 24) _
    rw [e1464]; exact own _ _ (by decide) (by decide) cw'
  · rw [← cmu]
    show esAt st2.data.dmem (at' (at' (B m) 1440) 48) 16 = esAt st.data.dmem (at' (at' (B m) 1440) 48) 16
    rw [e1488]
    refine StackOpenHead.esAt_congr fun x hx' => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hcWord hK hpre bd h hx hS (by omega) (by omega) (.inl (by omega))
  · -- the word weights by their frame words
    rw [kf 416 (by decide) (by decide), a.w416, w128, kf 424 (by decide) (by decide), a.w424]
    refine ownS_keep sb.wws (fun i hi => ?_) fun _ => ?_
    · rw [hc] at hi
      exact hcFresh hK hpre h hx hS (h.k1 _ (wO.2.2.1 i hi)) (sb.wws.2 (by rw [hc]; omega) i (by rw [hc]; exact hi))
        (not_inRange_of_apart wO.2.2.2.2 wO.2.2.2.1 base_nw hi)
    · have h0' := wO.2.2.1 0 (by omega)
      rw [BitVec.add_zero] at h0'
      rw [hlv _ (h.k1 _ h0'), hcWalkLive hK hpre h]
  · -- the words
    show OwnV m st2.data.dmem (at' (B m) 8224) _
    rw [aG]
    show OwnV m st2.data.dmem (G m + BitVec.ofNat 64 8256) _
    refine ownOf (n := cn m) q0 sP8 q16 (by omega) qne qlv qF.2.2.1 qF.1 qF.2.2.2
      (apart_fresh qF.2.1 (oM.of_kept h.k1) oN (by omega) (by decide))
      (fun i hi => bd_gone bd (none_of_kept h.k1 (qF.2.1 i hi))) ?_
    have hlen : (eqSumsM (shapeOf m) (cmOf m) (instOf m)).length = cn m := by
      have hok := run_ok hpre
      simp only [eqSumsM, List.length_map, List.length_range]
      rw [cmOf_length, hok.2]; unfold Shape.stackLog cn
      rw [Nat.pow_add, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    apply List.ext_getElem (by simp only [esAt, List.length_map, List.length_range]; exact hlen.symm)
    intro t h1 h2
    have ht : t < cn m := by simpa [esAt] using h1
    simp only [esAt, List.getElem_map, List.getElem_range]
    have e : eAt st2.data.dmem (EqSums.sP st1.data st2.data) t =
        word128 st2.data.dmem (EqSums.sP st1.data st2.data + BitVec.ofNat 64 (16 * t)) := by
      unfold eAt word128; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e, qT t ht, hW t ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
  · -- the slices' block
    rw [r13, hc]
    exact blk.keep (h.k1.trans qk) (by rw [hlv _ (h.k1 _ hp0), hcWalkLive hK hpre h])
  · -- the blocks
    rw [old_eq fun o ho => kf o (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
      (by rcases ho with rfl | rfl | rfl | rfl <;> decide),
      vb_fw (kf 1440 (by decide) (by decide)) (kf 1448 (by decide) (by decide)),
      vb_fw (kf 1464 (by decide) (by decide)) (kf 1472 (by decide) (by decide)), w128, r13,
      kf 416 (by decide) (by decide), a.w416, hc]
    have v8 : vb st2.data.dmem (ab m 8224) = (EqSums.sP st1.data st2.data, cn m * 16) := by
      unfold vb ptrAt capAt ab
      rw [aG]
      show (word st2.data.dmem (G m + BitVec.ofNat 64 8256 + BitVec.ofNat 64 8),
        (word st2.data.dmem (G m + BitVec.ofNat 64 8256)).toNat * 16) = _
      rw [sP8, q0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [v8]
    have hm' : ∀ r ∈ ([(p, cn m * 16)] ++ [(fw m st.data.dmem 128, cn m * 16), vb st.data.dmem (ab m 1440),
        vb st.data.dmem (ab m 1464)]) ++ old m st.data.dmem, r.2 ≠ 0 →
        Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := by
      intro r hr'
      simp only [old, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun _ => ⟨blk.map, blk.nw⟩
      · exact fun _ => ⟨wO.2.2.1, wO.2.2.2.1⟩
      · exact vecAt_map cp.1
      · have e : vb st.data.dmem (ab m 1464) = (ptrAt st.data.dmem (G m + BitVec.ofNat 64 1496),
            capAt st.data.dmem (G m + BitVec.ofNat 64 1496) * 16) := by
          unfold vb ab; rw [aG]
        rw [e]
        exact vecAt_map cw'.1
      · exact vecAt_map sb.hk.seg.1
      · exact vecAt_map sb.hk.rl.1
    have ob := ownB_alloc hpre bd sb.hk.sep sb.tr.2 h.k1 sb.ob hm' qF.2.1 (hcPsSame hK hpre bd sb.hk.sep h hx hS)
    exact ob.perm (List.Perm.swap _ _ _)

end

end

end X86.Pilot.WitPHead
