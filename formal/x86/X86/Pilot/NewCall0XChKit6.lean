module

public import X86.Pilot.NewCall0XChKit4

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, walks over heap blocks

`sub_*`: a range at offset `o` of a block allocated since the head. `env1`, `env2`: the frame and one or two such
ranges (of apart blocks) as a walk's regions. `fr1`, `fr2`: a walk's writes in the frame and in those regions.
`runJ_nil`: no chain running among the first `j`.
-/

namespace X86.Pilot.NewCall0XChKit6

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts X86.Pilot.NewCall0XChKit3
  X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChAl

@[expose] public section

theorem runJ_nil {m : MachineData} {i f j : Nat} (h : ∀ c < j, f < dg m i c) : runJ m i f j = [] := by
  unfold runJ
  rw [List.filter_eq_nil_iff]
  intro c hc
  have := h c (List.mem_range.mp hc)
  simp only [decide_eq_true_eq]
  omega

/-- A range inside a block: its address. -/
theorem sub_eq {p a : BitVec 64} {o N : Nat} (hnw : NoWrap p N) (ha : a.toNat = p.toNat + o) {j : Nat}
    (hj : o + j < N) : a + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (o + j) := by
  unfold NoWrap at hnw
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), ha]
  omega

theorem sub_in {p a q : BitVec 64} {o n N : Nat} (hnw : NoWrap p N) (ha : a.toNat = p.toNat + o) (ho : o + n ≤ N)
    (hq : InRange a n q) : InRange p N q := by
  have hnw' := hnw
  unfold NoWrap at hnw'
  rw [inRange_iff (show a.toNat + n ≤ 2 ^ 64 by omega)] at hq
  rw [inRange_iff hnw']
  omega

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A range of a block allocated since the head**: data memory, not wrapping, fresh since the head. -/
theorem sub_ok {d : DataMem} {p a : BitVec 64} {o n N : Nat} (hF : FB d0 d p N) (ha : a.toNat = p.toNat + o)
    (ho : o + n ≤ N) :
    Mapped d a n ∧ NoWrap a n ∧ ∀ j < n, d0.get? (a + BitVec.ofNat 64 j) = none := by
  have hnw := hF.nw
  unfold NoWrap at hnw
  refine ⟨fun j hj => ?_, by unfold NoWrap; omega, fun j hj => ?_⟩
  · rw [sub_eq hF.nw ha (by omega)]
    exact hF.map _ (by omega)
  · rw [sub_eq hF.nw ha (by omega)]
    exact hF.fresh _ (by omega)

variable [XHostV]

omit [XHostV] in
/-- A range fresh since the head: apart from the frame. -/
theorem fr_apart (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hnw : NoWrap a n) (hf : ∀ j < n, d0.get? (a + BitVec.ofNat 64 j) = none) : Apart (R m) 3392 a n := by
  obtain ⟨g0, -, g2, g3, g4, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  exact (apart_fresh hn (by decide) hnw hf (part_ok (z_d0 hpre hB) hpre.kNw (Kept.refl _) (b := R m) (n := 3392)
    (by omega) (by omega)).1).symm

omit [XHostV] in
/-- **The frame and a range of a block** allocated since the head: a walk's environment. -/
theorem env1 (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {p a : BitVec 64} {o n N : Nat}
    (hF : FB d0 st.data.dmem p N) (ha : a.toNat = p.toNat + o) (ho : o + n ≤ N) (hn : 0 < n)
    (vars : Nat → BitVec 64) (ret : BitVec 64) : (Env.ofMachine st.data [(R m, 3392), (a, n)] vars ret).WF := by
  obtain ⟨hmR, hnR⟩ := mapR hpre hB.cf.kept
  obtain ⟨hm, hnw, hf⟩ := sub_ok hF ha ho
  exact Env.wf_of ⟨⟨hmR, hnR⟩, ⟨hm, hnw⟩, trivial⟩ (List.pairwise_pair.mpr (fr_apart hpre hB hn hnw hf))

omit [XHostV] in
/-- **The frame and ranges of two apart blocks** allocated since the head: a walk's environment. -/
theorem env2 (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {p a p' a' : BitVec 64} {o n N o' n' N' : Nat}
    (hF : FB d0 st.data.dmem p N) (ha : a.toNat = p.toNat + o) (ho : o + n ≤ N) (hn : 0 < n)
    (hF' : FB d0 st.data.dmem p' N') (ha' : a'.toNat = p'.toNat + o') (ho' : o' + n' ≤ N') (hn' : 0 < n')
    (hA : Apart p N p' N') (vars : Nat → BitVec 64) (ret : BitVec 64) :
    (Env.ofMachine st.data [(R m, 3392), (a, n), (a', n')] vars ret).WF := by
  obtain ⟨hmR, hnR⟩ := mapR hpre hB.cf.kept
  obtain ⟨hm, hnw, hf⟩ := sub_ok hF ha ho
  obtain ⟨hm', hnw', hf'⟩ := sub_ok hF' ha' ho'
  have hA' : Apart a n a' n' := by
    unfold Apart at hA ⊢
    omega
  refine Env.wf_of ⟨⟨hmR, hnR⟩, ⟨hm, hnw⟩, ⟨hm', hnw'⟩, trivial⟩ ?_
  simp only [Env.ofMachine_regions]
  exact List.pairwise_cons.mpr ⟨fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact fr_apart hpre hB hn hnw hf
    · exact fr_apart hpre hB hn' hnw' hf', List.pairwise_pair.mpr hA'⟩

omit [AllocModel] [XHostV] in
/-- **A walk's writes** in the frame (`lim0`) and region 1 (`lim1`). -/
theorem fr1 [Labels] {d : MachineData} {a : BitVec 64} {n : Nat} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st' : MachineState} (hm : Match (Env.ofMachine d [(R m, 3392), (a, n)] vars ret) S st'.data)
    (hwf : (Env.ofMachine d [(R m, 3392), (a, n)] vars ret).WF) {lim0 lim1 : List (Nat × Nat × Nat)}
    (hw : writesWithin S (lim0 ++ lim1) = true) (h0 : ∀ p ∈ lim0, p.1 = 0)
    (h1 : ∀ p ∈ lim1, p.1 = 1 ∧ p.2.2 ≤ n) (hnw : NoWrap a n) :
    SameOutside d.dmem st'.data.dmem fun q => WW m lim0 q ∨ InRange a n q :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨x, hx, b', sz', hbq, h1', h2'⟩ => by
    simp only [Env.ofMachine_regions] at hbq
    rcases List.mem_append.mp hx with hx | hx
    · rw [h0 x hx] at hbq
      cases hbq
      exact .inl ⟨x, hx, h1', h2'⟩
    · obtain ⟨e, hle⟩ := h1 x hx
      rw [e] at hbq
      cases hbq
      have hnw' := hnw
      unfold NoWrap at hnw'
      exact .inr (by rw [inRange_iff hnw']; omega)

omit [AllocModel] [XHostV] in
/-- **A walk's writes** in the frame (`lim0`), region 1 (`lim1`) and region 2 (`lim2`). -/
theorem fr2 [Labels] {d : MachineData} {a a' : BitVec 64} {n n' : Nat} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st' : MachineState}
    (hm : Match (Env.ofMachine d [(R m, 3392), (a, n), (a', n')] vars ret) S st'.data)
    (hwf : (Env.ofMachine d [(R m, 3392), (a, n), (a', n')] vars ret).WF) {lim0 lim1 lim2 : List (Nat × Nat × Nat)}
    (hw : writesWithin S (lim0 ++ lim1 ++ lim2) = true) (h0 : ∀ p ∈ lim0, p.1 = 0)
    (h1 : ∀ p ∈ lim1, p.1 = 1 ∧ p.2.2 ≤ n) (h2 : ∀ p ∈ lim2, p.1 = 2 ∧ p.2.2 ≤ n') (hnw : NoWrap a n)
    (hnw2 : NoWrap a' n') :
    SameOutside d.dmem st'.data.dmem fun q => WW m lim0 q ∨ InRange a n q ∨ InRange a' n' q :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨x, hx, b', sz', hbq, h1', h2'⟩ => by
    simp only [Env.ofMachine_regions] at hbq
    have hnw' := hnw
    unfold NoWrap at hnw'
    have hnw2' := hnw2
    unfold NoWrap at hnw2'
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rw [h0 x hx] at hbq
        cases hbq
        exact .inl ⟨x, hx, h1', h2'⟩
      · obtain ⟨e, hle⟩ := h1 x hx
        rw [e] at hbq
        cases hbq
        exact .inr (.inl (by rw [inRange_iff hnw']; omega))
    · obtain ⟨e, hle⟩ := h2 x hx
      rw [e] at hbq
      cases hbq
      exact .inr (.inr (by rw [inRange_iff hnw2']; omega))

omit [XHostV] in
/-- **`XB` through a walk's writes in the frame and a block** allocated since the head; the registry kept. -/
theorem xb_blk (hpre : Pre m) {st st' : MachineState} (hB : XB m i d0 st) {lim : List (Nat × Nat × Nat)}
    (hl : xbLim lim = true) {p : BitVec 64} {N : Nat} (hF : FB d0 st.data.dmem p N)
    (hf : SameOutside st.data.dmem st'.data.dmem fun q => WW m lim q ∨ InRange p N q)
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = SP m) :
    XB m i d0 st' ∧ live st'.data.dmem = live st.data.dmem := by
  have hl' : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 3392 ∧ ∀ o ∈ xbO, q.2.2 ≤ o ∨ o + 8 ≤ q.2.1 := fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hlv : live st'.data.dmem = live st.data.dmem := live_congr fun j hj => hf _ fun hy => by
    rcases hy with ⟨x, hx, h1, h2⟩ | hy
    · exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by have := (hl' x hx).2.1; omega) j hj rfl
    · exact nin_ap hF.rg hF.nw base_nw hy (inRange_add base_nw hj)
  refine ⟨xb_move hpre hB hf (fun q hq => ?_) (fun q hq o ho => ?_) (hB.kp.trans hk) hdf hrsp
    (fun q _ => by rw [hlv]), hlv⟩
  · rcases hq with ⟨x, hx, h1, h2⟩ | hq
    · exact .inl (r_in_Z hpre (by omega) (by have := (hl' x hx).2.1; omega))
    · exact .inr (.inr (fresh_at hF.fresh hq))
  · rcases hq with ⟨x, hx, h1, h2⟩ | hq
    · rcases (hl' x hx).2.2 o ho with h | h <;> omega
    · exact fresh_xbO hpre hB hF.pos hF.nw hF.fresh hq o ho

omit [AllocModel] [XHostV] in
theorem ult_lit {a b : Nat} (h : a < b) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
    show Width.W64.bits = 64 from rfl]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb]
  exact h

/-- **The running chains' vector after a push** of `e` into its block's room. -/
theorem rv_push (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {es : List Nat} {e : Nat}
    (h : RV m i d0 st.data.dmem es) (hroom : es.length < capAt st.data.dmem (SP m + BitVec.ofNat 64 2240))
    {d' : DataMem} {lim : List (Nat × Nat × Nat)} (hl : NewCall0XKit2.inF lim = true)
    (hf : SameOutside st.data.dmem d' fun q => WW m lim q ∨
      InRange (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240) + BitVec.ofNat 64 (8 * es.length)) 8 q)
    (hk : Kept st.data.dmem d') (hlv : live d' = live st.data.dmem)
    (hc : word d' (SP m + BitVec.ofNat 64 2240) = word st.data.dmem (SP m + BitVec.ofNat 64 2240))
    (hp : ptrAt d' (SP m + BitVec.ofNat 64 2240) = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240))
    (hn : lenAt d' (SP m + BitVec.ofNat 64 2240) = es.length + 1)
    (hel : word d' (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240) + BitVec.ofNat 64 (8 * es.length)) =
      BitVec.ofNat 64 e)
    (hb : HB m i d' = HB m i st.data.dmem) : RV m i d0 d' (es ++ [e]) := by
  have hl' : ∀ q ∈ lim, q.2.2 ≤ 3392 := fun q hq => by
    have := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact this.2
  have hF := h.blk.1
  have hF' : FB d0 d' _ _ := fbKeep hF hk (by rw [hlv])
  have hcap : capAt d' (SP m + BitVec.ofNat 64 2240) = capAt st.data.dmem (SP m + BitVec.ofNat 64 2240) := by
    unfold capAt; rw [hc]
  have hnw := hF.nw
  unfold NoWrap at hnw
  obtain ⟨hp0, -, -, -, -, hpv⟩ := h.va.own h.pos
  refine ⟨⟨by rw [hn, hcap]; omega, by rw [hcap]; exact h.va.capOk, fun _ => ?_⟩, by rw [hn]; simp,
    by rw [hcap]; exact h.pos, by rw [hcap, hp]; exact ⟨hF', by rw [hb]; exact h.blk.2⟩, ?_⟩
  · rw [hcap, hp]
    exact ⟨hp0, hF'.lv, hF'.map, hF'.nw, hF'.rg, hpv⟩
  · intro t ht
    rw [hp]
    simp only [List.length_append, List.length_singleton] at ht
    rcases Nat.lt_or_ge t es.length with ht' | ht'
    · have hg : (es ++ [e]).getD t 0 = es.getD t 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left ht']
      rw [hg, ← h.els t ht']
      refine word_congr fun u hu => hf _ fun hy => ?_
      have e1 : (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240) + BitVec.ofNat 64 (8 * t) +
          BitVec.ofNat 64 u).toNat = (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240)).toNat + (8 * t + u) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
      rcases hy with ⟨x, hx, h1, h2⟩ | hy
      · have := fresh_out hpre hB hF.fresh (q := ptrAt st.data.dmem (SP m + BitVec.ofNat 64 2240) +
          BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 u) (by
            rw [inRange_iff hnw, e1]
            omega)
        have := hl' x hx
        omega
      · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega), e1] at hy
        omega
    · have ht2 : t = es.length := by omega
      subst ht2
      rw [hel]
      simp

omit [AllocModel] [XHostV] in
/-- **A walk's writes** in the frame (`lim0`) and region 2 (`lim2`) of three. -/
theorem fr02 [Labels] {d : MachineData} {a a' : BitVec 64} {n n' : Nat} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st' : MachineState}
    (hm : Match (Env.ofMachine d [(R m, 3392), (a, n), (a', n')] vars ret) S st'.data)
    (hwf : (Env.ofMachine d [(R m, 3392), (a, n), (a', n')] vars ret).WF) {lim0 lim2 : List (Nat × Nat × Nat)}
    (hw : writesWithin S (lim0 ++ lim2) = true) (h0 : ∀ p ∈ lim0, p.1 = 0)
    (h2 : ∀ p ∈ lim2, p.1 = 2 ∧ p.2.2 ≤ n') (hnw2 : NoWrap a' n') :
    SameOutside d.dmem st'.data.dmem fun q => WW m lim0 q ∨ InRange a' n' q :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨x, hx, b', sz', hbq, h1', h2'⟩ => by
    simp only [Env.ofMachine_regions] at hbq
    have hnw2' := hnw2
    unfold NoWrap at hnw2'
    rcases List.mem_append.mp hx with hx | hx
    · rw [h0 x hx] at hbq
      cases hbq
      exact .inl ⟨x, hx, h1', h2'⟩
    · obtain ⟨e, hle⟩ := h2 x hx
      rw [e] at hbq
      cases hbq
      exact .inr (by rw [inRange_iff hnw2']; omega)

end

end X86.Pilot.NewCall0XChKit6
