module

public import X86.Pilot.GetOrInsertEnd99

/-!
# `cpu::hints::WordMap::get_or_insert`'s rehash, the old block freed

`cap ≠ 0`: `w93`'s call leaf, `free(ptr)` (the old block, live), `wF` to the final `slot` call (`AtFin`), then `fin`
(`endFree`); `end93` dispatches on `cap`.
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

section
variable [AllocModel]

/-- What the free path writes: the old table, the registry, the stack below the frame's 16. -/
def YF (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (ptrW m) (24 * nOf m) q ∨ InRange base size q ∨
    ((WR 160 m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat + 16)

theorem YF_XE {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : YF m q) : XE m q := by
  have g := hpre.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ((inRange_iff (hpre.stk.wNw.mono (by omega))).mpr ⟨h.1, by omega⟩))

/-- The frame from 16 misses `YF`. -/
theorem YF_G {m : MachineData} (hpre : Pre m) {o b : Nat} (ho : 16 ≤ o) (hob : o + b < 176) :
    ¬YF m (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 b) := by
  have g := hpre.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have kG := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at kG
  unfold NoWrap at b0
  have ha : (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 b).toNat = (G m).toNat + o + b := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  intro h
  rcases h with h | h | h
  · exact notP hpre (.inl ⟨by rw [ha]; omega, by rw [ha]; omega⟩) h
  · rw [inRange_iff base_nw, ha] at h; omega
  · rw [ha] at h; omega

theorem YF_Q {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {d : DataMem} (hF : Fresh m.dmem d Q (24 * szOf m))
    {j : Nat} (hj : j < 24 * szOf m) : ¬YF m (Q + BitVec.ofNat 64 j) := by
  have N := nq_of hpre hF
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have qW := N.qW
  have qG := N.qG
  have qnw := N.qnw
  have bnw := N.bnw
  have ha : (Q + BitVec.ofNat 64 j).toNat = Q.toNat + j := toNat_add_ofNat _ _ (by omega)
  intro h
  rcases h with h | h | h
  · have hn : nOf m ≠ 0 := by intro h0; rw [h0] at h; unfold InRange at h; omega
    have O := no_of hpre hF hn
    have pQ := O.pQ
    have pnw := O.pnw
    rw [inRange_iff (by omega), ha] at h
    omega
  · rw [inRange_iff (by omega), ha] at h; omega
  · rw [ha] at h; omega

variable [XHostV]

/-- **The old block freed**: from `w93`'s call leaf, `free`, `wF` and `fin` to the return. -/
theorem endFree {k : Nat} (hp : Placed code k)
    (hsl : Spec (Labels.label slotL) WordMapSlot.Pre WordMapSlot.Post)
    (hfr : Spec (Labels.label "free") FreePre FreePost) {m : MachineData} (hpre : Pre m) {Q : BitVec 64}
    {st : MachineState} (hR : RC m Q (nOf m) st.data) (hn : nOf m ≠ 0) {st1 : MachineState}
    (hm1 : Match (ER m st.data (Host.addrOf (k + 98)).toBitVec) w93.S1 st1.data)
    (hpc1 : st1.pc = Labels.label "free" ∧ retOf st1.data = Host.addrOf (k + 98)) :
    Eventually (stepX) (Ret m) st1 := by
  have N := nq_of hpre hR.fresh
  have O := no_of hpre hR.fresh hn
  have T := hpre.tbl hn
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have kG := N.kG
  have bnw := N.bnw
  have pW := O.pW
  have pG := O.pG
  have pQ := O.pQ
  have pnw := O.pnw
  have h63 := N.sz63
  have h16 := N.sz16
  have hk0 := hR.cf.kept
  have hwf := ER_wf hpre hk0 (ret := (Host.addrOf (k + 98)).toBitVec)
  ok_split w93_ok with c1 c2 c3 c4 d1 d2 d3 d4 d5
  have hf1' := frR hm1 hwf d4 (r := 0) rfl rfl
  have hf1 : SameOutside st.data.dmem st1.data.dmem (YF m) := hf1'.mono fun q ⟨pr, hpr, h1, h2⟩ => by
    simp only [List.mem_singleton] at hpr
    subst hpr
    exact .inr (.inr ⟨by dsimp only at h1; omega, by dsimp only at h2; omega⟩)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := (reg_of hm1 d2).trans (eval_ptr rfl 8)
  have hr1 : (rspOf st1.data).toNat = (rspOf m).toNat - 160 := by rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
  have hdi1 : reg st1.data .rdi = ptrW m := (reg_all hm1 d3 (by simp)).trans hR.rdi
  have hbx1 : reg st1.data .rbx = Q := (reg_of hm1 d1).trans hR.rsi
  have hPQ : ptrW m ≠ Q := fun h => by rw [h] at pQ; omega
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hf1' fun b hb ⟨pr, hpr, h1, h2⟩ => by
    simp only [List.mem_singleton] at hpr
    subst hpr
    dsimp only at h1 h2
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega
  have hlP : live st1.data.dmem (ptrW m) = some (24 * nOf m) := by
    rw [hlv1, hR.adds.2 _ hPQ]
    exact T.live
  have hwin : (win st1.data).toNat = (rspOf m).toNat - 160 - stack := by
    unfold win
    rw [toNat_below (by omega), hr1]
  have hpreF : FreePre st1.data := by
    refine ⟨⟨by omega, ?_, by unfold NoWrap; omega, by unfold Apart; omega,
      hm1.df.trans (hR.cf.df.trans hpre.stk.df)⟩, .inr ⟨24 * nOf m, ?_⟩⟩
    · exact (stk hpre (hk0.trans hk1) (b := win st1.data) (n := stack + 8) (by omega) (by omega)).1
    · rw [hdi1]
      exact ⟨hlP, T.map.of_kept (hk0.trans hk1), T.nw, T.tG, by unfold Apart; omega⟩
  refine call_leaf (env := ER m st.data (Host.addrOf (k + 98)).toBitVec) (k := k) (i := 98) hpc1 hfr hpreF
    fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨-, hq2⟩ := hq
  rw [hdi1] at hq2
  obtain ⟨hnone, hlPn, hlo, hafr, hsvo⟩ := hq2 _ hlP T.nz
  have hf2 : SameOutside st.data.dmem st2.data.dmem (YF m) := (hf1.trans hafr).mono fun q hq => by
    rcases hq with hq | hq | hq | hq
    · exact hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · rw [inRange_iff (by omega)] at hq
      exact .inr (.inr ⟨by omega, by omega⟩)
  have hko2 : ∀ q, ¬InRange (ptrW m) (24 * nOf m) q → (m.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome :=
    fun q hq hs => hsvo.2.1 q hq (hk1 q (hk0 q hs))
  have hsp2' : rspOf st2.data = G m + BitVec.ofNat 64 16 := by
    rw [hsp2, hsp1, BitVec.add_assoc]
    rfl
  have m0 : Mapped st2.data.dmem (G m) 176 := mapG hpre hko2
  have hwfF : (ER m st2.data (Host.addrOf (k + 111)).toBitVec).WF := by env_auto
  have hmF := ER_match hpre hsp2' (ret := (Host.addrOf (k + 111)).toBitVec)
  have hGw : ∀ o, 16 ≤ o → o + 8 ≤ 176 → word st2.data.dmem (G m + BitVec.ofNat 64 o) =
      word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o h1 h2 => hf2.word fun b hb => YF_G hpre h1 (by omega)
  have hL : ∀ o, 16 ≤ o → o + 8 ≤ 176 → (Sym.load 0 o 8).eval (ER m st2.data (Host.addrOf (k + 111)).toBitVec) =
      word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o h1 h2 => by
    rw [show (Sym.load 0 o 8).eval (ER m st2.data (Host.addrOf (k + 111)).toBitVec) = _ from
      load_eq (r := 0) rfl m0 h2, hGw o h1 h2]
  have hL4 : (Sym.load 0 20 4).eval (ER m st2.data (Host.addrOf (k + 111)).toBitVec) = valOf m := by
    rw [show (Sym.load 0 20 4).eval (ER m st2.data (Host.addrOf (k + 111)).toBitVec) = _ from
      load_eqN (r := 0) rfl m0 (by decide), hf2.wordN fun b hb => YF_G hpre (o := 20) (by decide) (by omega),
      hR.w20]
  have hbx2 : reg st2.data .rbx = Q := (hsvo.1 .rbx rfl).trans hbx1
  ok_split wF_ok with e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12
  walk_leaves hp wF hwfF hpc2 hmF []
  have hf3' := frR hm' hwfF e11 (r := 0) rfl rfl
  have hf3 : SameOutside st2.data.dmem st'.data.dmem (YF m) := hf3'.mono fun q ⟨pr, hpr, h1, h2⟩ => by
    simp only [List.mem_singleton] at hpr
    subst hpr
    exact .inr (.inr ⟨by dsimp only at h1; omega, by dsimp only at h2; omega⟩)
  have hlv3 : ∀ q, live st'.data.dmem q = live st2.data.dmem q := live_eq hf3' fun b hb ⟨pr, hpr, h1, h2⟩ => by
    simp only [List.mem_singleton] at hpr
    subst hpr
    dsimp only at h1 h2
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega
  have hk3 := hm'.kept hwfF
  have hf23 : SameOutside st.data.dmem st'.data.dmem (YF m) := (hf2.trans hf3).mono fun q hq => hq.elim id id
  refine fin hp hsl hpre (atFin_of hpre hR (hf23.mono fun q hq => YF_XE hpre hq)
    (fun q hq hs => hk3 q (hsvo.2.1 q hq (hk1 q hs))) (hm'.df.trans (hsvo.2.2.trans (hm1.df.trans hR.cf.df)))
    (fun p hp => ?_) ⟨?_, fun _ => ⟨?_, fun i hi => ?_⟩, fun q h1 h2 => ?_⟩
    ((reg_of hm' e4).trans hbx2) ((reg_of hm' e3).trans ((hL 24 (by decide) (by decide)).trans hR.w24))
    ((reg_of hm' e2).trans ((hL 48 (by decide) (by decide)).trans hR.w48))
    ((reg_of hm' e5).trans ((hL 48 (by decide) (by decide)).trans hR.w48)) ((reg_of hm' e7).trans hbx2)
    ((reg_of hm' e8).trans ((hL 24 (by decide) (by decide)).trans hR.w24)) ((reg_of hm' e1).trans hL4)
    ((reg_of hm' e9).trans ((hL 40 (by decide) (by decide)).trans hR.w40))
    ((reg_of hm' e10).trans ((hL 32 (by decide) (by decide)).trans hR.w32)) ((reg_of hm' e6).trans (eval_ptr rfl 8)))
    hpc'
  · have ho : 120 ≤ p.1 ∧ p.1 ≤ 168 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact (hf23.word fun b hb => YF_G hpre (by omega) (by omega)).trans (hR.cf.words p hp)
  · rw [hlv3, hlo _ hPQ.symm, hlv1]
    exact hR.adds.1
  · rw [hlv3]
    exact hlPn
  · refine (hf3' _ fun hx => ?_).trans (hnone i hi)
    obtain ⟨pr, hpr, h1, h2⟩ := hx
    simp only [List.mem_singleton] at hpr
    subst hpr
    dsimp only at h1 h2
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega
  · rw [hlv3, hlo q (h2.resolve_left hn), hlv1]
    exact hR.adds.2 q h1

end

end

end X86.Pilot.GetOrInsert
