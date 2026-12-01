module

public import X86.Pilot.WsqSample
public import X86.Pilot.WsqElem

/-!
# `sample_queries`' inner turn: one chunk pushed

From the inner head at chunk `j`: the chunk stored at `len + j`, then the next chunk, the next sample, or the return.
-/

namespace X86.Pilot.WsqInner

open X86.Sym X86.Model.Sponge X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Cfg X86.Code.F.Whir_sample_queries_4a2092a6
open X86.Pilot.WsqWalks X86.Pilot.WsqModel X86.Pilot.WsqEntry X86.Pilot.WsqSetup X86.Pilot.WsqAlloc
open X86.Pilot.WsqSample X86.Pilot.WsqElem
open X86.Pilot.SpongeModel (spongeOf spongeOf_congr)

@[expose] public section

/-- **A walk's frame over three regions**, each write range bounded by `cᵢ` (decided). -/
theorem fr3 [Labels] {d st : MachineData} {S : SState} {b1 b2 b3 : BitVec 64} {n1 n2 n3 c1 c2 c3 : Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hm : Match (Env.ofMachine d [(b1, n1), (b2, n2), (b3, n3)] vars ret) S st)
    (hwf : (Env.ofMachine d [(b1, n1), (b2, n2), (b3, n3)] vars ret).WF) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (h1 : c1 ≤ n1) (h2 : c2 ≤ n2) (h3 : c3 ≤ n3)
    (hl : lim.all (fun q => (q.1 == 0 && decide (q.2.2 ≤ c1)) || (q.1 == 1 && decide (q.2.2 ≤ c2)) ||
      (q.1 == 2 && decide (q.2.2 ≤ c3))) = true) :
    SameOutside d.dmem st.dmem (fun a => InRange b1 c1 a ∨ InRange b2 c2 a ∨ InRange b3 c3 a) := by
  have n1w := hwf.noWrap 0 b1 n1 rfl
  have n2w := hwf.noWrap 1 b2 n2 rfl
  have n3w := hwf.noWrap 2 b3 n3 rfl
  unfold NoWrap at n1w n2w n3w
  refine (hm.sameOutside_within hwf hw).mono fun a ⟨q, hq, b, sz, hb, ha1, ha2⟩ => ?_
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rcases this with (⟨h0, hq2⟩ | ⟨h0, hq2⟩) | ⟨h0, hq2⟩
  · rw [h0] at hb
    cases hb
    exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  · rw [h0] at hb
    cases hb
    exact .inr (.inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩))
  · rw [h0] at hb
    cases hb
    exact .inr (.inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩))

variable [AllocModel] [XHostV]

/-- The element's address. -/
def eA (q : BitVec 64) (i : Nat) : BitVec 64 := q + BitVec.ofNat 64 (8 * i)

/-- The inner head's environment: the frame, the element, `out`. -/
def env84 (k : Nat) (m : MachineData) (q : BitVec 64) (i : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(B m, 152), (eA q i, 8), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 95)).toBitVec

/-- What the inner turn's leaves share, at leaf `S`: the walk's facts on `S`. -/
structure LeafOk (S : SState) : Prop where
  el : loadSym S.mem 1 0 8 = elemS
  rdi : S.reg .rdi = some (.reg .rdi)
  r8 : S.reg .r8 = some (.reg .r8)
  r11 : S.reg .r11 = some (.reg .r11)
  r12 : S.reg .r12 = some (.reg .r12)
  r13 : S.reg .r13 = some (.reg .r13)
  rdx : S.reg .rdx = some (.reg .rdx)
  rsi : S.reg .rsi = some (.reg .rsi)
  rbp : S.reg .rbp = some (.bin .add .W64 (.reg .rbp) (.lit 1))
  rsp : S.reg .rsp = some (.ptr 0 8)
  r15 : S.reg .r15 = some (.bin .add .W64 (.reg .r15) (.lit 1))
  s32 : loadSym S.mem 0 32 8 = .bin .add .W64 (.reg .rbp) (.lit 1)
  ww : writesWithin S [(0, 32, 40), (1, 0, 8)] = true
  reg : S.regions = [152, 8, 24]

omit [AllocModel] [XHostV] in
theorem ok0 : LeafOk w84.S0 := by
  ok_split w84_ok0 with a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  unfold WsqWalks.keeps at a1
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at a1
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := a1
  exact ⟨a0, b2, b3, b6, b7, b8, b0, b1, a4, a5, a7, a8, a9, a10⟩

omit [AllocModel] [XHostV] in
theorem ok1 : LeafOk w84.S1 := by
  ok_split w84_ok1 with a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  unfold WsqWalks.keeps at a1
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at a1
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := a1
  exact ⟨a0, b2, b3, b6, b7, b8, b0, b1, a4, a5, a7, a8, a9, a10⟩

/-- **The pushed chunk**: through a leaf that stores it, the loop's facts with `L ++ [chunk j]`. -/
theorem fixNext {k : Nat} {m : MachineData} (hpre : Pre m) {d : Nat} (hd1 : 1 ≤ d) (hd64 : d < 64)
    {q : BitVec 64} {acc : List (BitVec 64)} {v : BitVec 64 × BitVec 64} {j : Nat} {st st' : MachineState}
    (hfx : Fix m d q (acc ++ (List.range j).map (chunk (blOf m) d v)) st)
    (hj : j < min (128 / d) (cntOf m - acc.length)) (hj1 : acc.length + j + 1 < cntOf m)
    (hr14 : reg st.data .r14 = BitVec.ofNat 64 (j * d)) (hr13 : reg st.data .r13 = v.1)
    (hr11 : reg st.data .r11 = v.2) (hrdx : reg st.data .rdx = reg m .rdx - 1#64)
    (hbp : reg st.data .rbp = BitVec.ofNat 64 (acc.length + j))
    {S : SState} (hS : LeafOk S) (hm : Match (env84 k m q (acc.length + j) st.data) S st'.data)
    (hwf : (env84 k m q (acc.length + j) st.data).WF) :
    Fix m d q (acc ++ (List.range (j + 1)).map (chunk (blOf m) d v)) st' ∧
      ∀ i < 328, st'.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) =
        st.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) := by
  rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc]
  generalize hL : acc ++ (List.range j).map (chunk (blOf m) d v) = L at hfx
  have hLl : L.length = acc.length + j := by rw [← hL]; simp
  obtain ⟨hB, hW, hsp, hsp8, hBm⟩ := geo hpre
  have hF := hfx.fresh
  have hFn := hF.1
  unfold NoWrap at hFn
  have hc := hj1
  unfold cntOf at hc hFn
  have hnB : NoWrap (B m) 152 := by unfold NoWrap; omega
  have aqB := AllocZeroed.fresh_apart hF (by unfold cntOf; omega) hBm (by decide) hnB
  have aqO := AllocZeroed.fresh_apart hF (by unfold cntOf; omega) hpre.oMap (by decide) hpre.oNw
  have sW := hpre.sW
  have g := hF.2.2.2
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at aqB aqO sW g
  unfold NoWrap at b0
  unfold cntOf at aqB aqO g
  pre_facts hpre
  have hEa : (eA q (acc.length + j)).toNat = q.toNat + 8 * (acc.length + j) := toNat_add_ofNat _ _ (by omega)
  have hf : SameOutside st.data.dmem st'.data.dmem (fun a => InRange (B m + BitVec.ofNat 64 32) 8 a ∨
      InRange (eA q (acc.length + j)) 8 a) := by
    refine (hm.sameOutside_within hwf hS.ww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;>
      simp only [env84, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> simp only at h1 h2
    · exact .inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
        ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
    · exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  have hwd : ∀ o, o + 8 ≤ 152 → word st'.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (env84 k m q (acc.length + j) st.data) :=
    fun o ho => hm.word hwf (by rw [hS.reg]; rfl) rfl ho
  have hjd : j * d < 128 := by
    have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp (Nat.lt_min.mp hj).1
    rw [Nat.succ_mul] at this
    omega
  have hmask : reg m .rdx - 1#64 = BitVec.ofNat 64 (blOf m - 1) := by
    apply BitVec.eq_of_toNat_eq
    have := hpre.bl2
    unfold blOf at this ⊢
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hel : word st'.data.dmem (eA q (acc.length + j)) = chunk (blOf m) d v j := by
    have h := hm.word hwf (r := 1) (o := 0) (by rw [hS.reg]; rfl) rfl (by decide)
    rw [add_ofNat_zero, hS.el, elem_eval _ hjd hr13 hr11 hr14 hrdx, hmask] at h
    exact h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by simp only [List.length_append, List.length_singleton]; omega, hfx.q0,
    hfx.al, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept (hm.kept hwf), hF.2.2.2⟩, ?_, fun t ht => ?_, ?_, ?_⟩,
    fun i hi => ?_⟩
  · show st'.data.regs.get64 .rdi = q; rw [reg_of hm hS.rdi]; exact hfx.rdi
  · show st'.data.regs.get64 .r8 = _; rw [reg_of hm hS.r8]; exact hfx.r8
  · unfold rspOf; rw [reg_of hm hS.rsp]; exact eval_ptr rfl 8
  · refine CallFrame.walk hfx.cf hm hwf hS.ww (r := 0) rfl (by rfl) fun p hp hne b sz' hb => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact absurd rfl hne
    · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      show Apart _ 8 _ _
      unfold Apart
      omega
  · rw [← hfx.s24]
    exact hf.word fun i hi h => by
      rcases h with h | h <;> revert h <;> range_omega
  · rw [hwd 32 (by decide), hS.s32]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 1) = _
    rw [show st.data.regs.get64 .rbp = _ from hbp, addN]
    simp only [List.length_append, List.length_singleton, hLl]
  · have bB := b_base hpre
    unfold Apart at bB
    have hl : ∀ a, live st'.data.dmem a = live st.data.dmem a := live_eq hf fun i hi h => by
      rcases h with h | h <;> revert h <;> range_omega
    exact ⟨by rw [hl]; exact hfx.adds.1, fun a ha => by rw [hl]; exact hfx.adds.2 a ha, hfx.adds.3⟩
  · simp only [List.length_append, List.length_singleton] at ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | ht
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left ht, ← List.getD_eq_getElem?_getD,
        ← hfx.done t ht]
      exact hf.word fun i hi h => by
        rcases h with h | h <;> revert h <;> range_omega
    · rw [ht, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      rw [← hel, hLl]
      rfl
  · refine (hfx.frame.trans hf).mono fun a ha => ?_
    rcases ha with h | h | h
    · exact h
    · refine .inr (.inr (.inr (b_win hpre ?_)))
      revert h; range_omega
    · refine .inr (.inl ?_)
      revert h; unfold eA cntOf; range_omega
  · rw [hf.word fun i hi h => by
      have hn := RustAlloc.not_fresh hF (hpre.sMap (320 + i) (by omega))
      rcases h with h | h
      · revert h; range_omega
      · refine hn ?_
        revert h; unfold eA cntOf; range_omega]
    exact hfx.n4
  · have hn := RustAlloc.not_fresh hF (hpre.sMap i hi)
    refine hf _ fun h => ?_
    rcases h with h | h
    · revert h; range_omega
    · refine hn ?_
      revert h; unfold eA cntOf; range_omega

end

end X86.Pilot.WsqInner
