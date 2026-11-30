module

public import X86.Pilot.StackOpenHead209Defs
public import X86.Pilot.StackOpenWalksJ

/-!
# `stack_open::open`'s head: a turn's image stored (`h268`)

Walk `StackOpenWalksJ.w268`: the image stored at frame `1264 + 16 w` (its own region), then the next turn
(`At159 (w + 1)`) or, after the 128th, the images' `memcpy` to frame 3320 (`At281`, `phi` the coordinate weights).
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksJ X86.Code.F.Stack_open_open

@[expose] public section

theorem coord_take {ch : List V} {w : Nat} (hw : w < 128) :
    (coordWeights ch).take (w + 1) = (coordWeights ch).take w ++ [applyMap ch (BitVec.ofNat 128 (2 ^ w))] := by
  rw [List.take_add_one]
  simp [coordWeights, List.getElem?_map, List.getElem?_range hw]

theorem coord_len (ch : List V) : (coordWeights ch).length = 128 := by simp [coordWeights]

section
variable [XHost] [AllocModel]

/-- **The image stored**, then the next turn or the copy. -/
theorem h268 {C : Callees} {K k : Nat} (hp : Placed code k)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : H268 C K k := by
  intro m hpre ch w st a
  have fx := a.fx
  have hw := a.lt
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨g0M, g0N, -⟩ := stackPartE hpre (b := G m) (n := 1296) (by omega) (by omega)
  have eS := atG hpre (o := 1264 + 16 * w) (by omega)
  obtain ⟨g1M, g1N, -⟩ := stackPartE hpre (b := at' (B m) (1264 + 16 * w)) (n := 16) (by rw [eS]; omega)
    (by rw [eS]; omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 1296), (at' (B m) (1264 + 16 * w), 16)] (fun _ => 0)
    (Host.addrOf (k + 281)).toBitVec
  have hwf : E.WF := by env_with [⟨g0M.of_kept hk, g0N⟩, ⟨g1M.of_kept hk, g1N⟩] [hG, h0, h8, eS, hw]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have h80 : E.load 0 80 8 = BitVec.ofNat 64 w := by
    rw [show E.load 0 80 8 = _ from load_eq (r := 0) rfl (g0M.of_kept hk) (by decide)]
    rw [show G m + BitVec.ofNat 64 80 = at' (B m) 48 from (aG hpre 48).symm]
    exact a.w48
  have hm : Match E S268 st.data := by
    match_with using [S268] [hrsp] [hG, hal, h0, h8, hGa, eS, hw]
    show G m + BitVec.ofInt 64 32 + BinOp.apply .shl .W64 (E.load 0 80 8) (BitVec.ofNat 64 4) =
      E.base 1 + BitVec.ofInt 64 (-1264)
    rw [h80, show E.base 1 = at' (B m) (1264 + 16 * w) from Env.base_eq rfl]
    apply BitVec.eq_of_toNat_eq
    have e1 : (BinOp.apply .shl .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 4)).toNat = 16 * w := by
      simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show w < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [BitVec.toNat_add, BitVec.toNat_add, e1, BitVec.toNat_add, eS, show (BitVec.ofInt 64 32).toNat = 32 from rfl,
      show (BitVec.ofInt 64 (-1264)).toNat = 2 ^ 64 - 1264 from rfl]
    omega
  have hcx : (BinOp.apply .add .W64 (E.load 0 80 8) 1#64).toNat = w + 1 := by
    rw [h80]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (show w < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  have eBo : ∀ o, o < 5424 → (at' (B m) o).toNat = (rspOf m).toNat - 5416 + o := fun o ho => by
    rw [atG hpre ho]; omega
  have svX : ∀ (Y : BitVec 64 → Prop), (∀ q, Y q → q.toNat < (rspOf m).toNat - 48) →
      ∀ p ∈ svWs m, ∀ j < 8, ¬Y (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := fun Y hY p hp j hj h => by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨o1, o2⟩ : 5368 ≤ p.1 ∧ p.1 ≤ 5416 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have := hY _ h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega), hB] at this
    omega
  have hx : ∀ {S : SState} {st1 : MachineState}, Match E S st1.data → S.regions = [1296, 16] →
      loadSym S.mem 1 8 8 = .reg .rdi → loadSym S.mem 1 0 8 = .reg .r8 →
      pair (word st1.data.dmem (B m + BitVec.ofNat 64 (16 * w) + BitVec.ofNat 64 1272))
        (word st1.data.dmem (B m + BitVec.ofNat 64 (16 * w) + BitVec.ofNat 64 1264)) =
        applyMap ch (BitVec.ofNat 128 (2 ^ w)) := fun hm' hr ha hb => by
    have e8 : B m + BitVec.ofNat 64 (16 * w) + BitVec.ofNat 64 1272 = at' (B m) (1264 + 16 *
      w) + BitVec.ofNat 64 8 := by
      show at' (B m) (16 * w) + _ = _
      rw [atAdd, atAdd, show 16 * w + 1272 = 1264 + 16 * w + 8 by omega]
    have e0 : B m + BitVec.ofNat 64 (16 * w) + BitVec.ofNat 64 1264 = at' (B m) (1264 + 16 *
      w) + BitVec.ofNat 64 0 := by
      show at' (B m) (16 * w) + _ = _
      rw [atAdd, atAdd, show 16 * w + 1264 = 1264 + 16 * w + 0 by omega]
    rw [e8, e0, hm'.word hwf (r := 1) (sz := 16) (by rw [hr]; rfl) rfl (by decide),
      hm'.word hwf (r := 1) (sz := 16) (by rw [hr]; rfl) rfl (by decide), ha, hb]
    exact a.img
  walk_keep hp w268 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  all_goals ok_split w268_ok with k0 cx0 sp0 a0 b0 ww0 rg0 k1 dx1 si1 di1 sp1 l24 a1 b1 ww1 rg1
  all_goals have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  all_goals rw [hcx] at hc1
  · -- the next turn
    have hw1 : w + 1 < 128 := by omega
    have hfa : SameOutside st.data.dmem st1.data.dmem
        (fun q => (rspOf m).toNat - 4152 + 16 * w ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 4136 + 16 * w) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp', b, sz, hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        subst hp'
        simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        dsimp only at h1 h2
        rw [eS] at h1 h2
        exact ⟨by omega, by omega⟩
    have hfS : SameOutside st.data.dmem st1.data.dmem (InStk K m) := hfa.mono fun q h => ⟨by omega, by omega⟩
    have kw : ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 1264 + 16 * w ∨ 1280 + 16 * w ≤ o) →
        word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o h1 h2 =>
      word_keepY hfa (by rw [eBo o (by omega)]; omega) fun q hq => by rw [eBo o (by omega)]; omega
    have hcf1 : CallFrame (mE m) (B m) (svWs m) st1.data :=
      fx.bd.cf.keep hfa (svX (fun q => (rspOf m).toNat - 4152 + 16 * w ≤ q.toNat ∧
        q.toNat < (rspOf m).toNat - 4136 + 16 * w) fun q h => by omega) hm1.df hk1
    have hsp1 : rspOf st1.data = B m := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp0]
      exact (eval_ptr rfl 32).trans (bG hpre).symm
    have fx1 := fx.move hpre hfS hk1 hsp1 hcf1 (fun o ho => kw o (by unfold KeepO at ho; omega)
      (by unfold KeepO at ho; omega)) (reg_all hm1 k0 (q := .rbx) (by simp))
      (reg_all hm1 k0 (q := .r14) (by simp))
    refine .done _ (.inl ⟨hpc1, fx1, hw1, ?_, (reg_all hm1 k0 (q := .rdx) (by simp)).trans a.rdx, ?_⟩)
    · show st1.data.regs.get64 .rcx = _
      rw [reg_of hm1 cx0]
      exact BitVec.eq_of_toNat_eq (hcx.trans (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))
    · rw [esAt_store (d := st.data.dmem) (d' := st1.data.dmem)
        (fun o ho => by rw [atAdd]; exact kw _ (by omega) (.inl (by omega))) (hx hm1 rg0 a0 b0), a.out, coord_take hw]
  · -- the copy
    have hw7 : w = 127 := by omega
    let Y : BitVec 64 → Prop := fun q => ((rspOf m).toNat - 5424 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 5416) ∨
      ((rspOf m).toNat - 4152 + 16 * w ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 4136 + 16 * w)
    have hfa : SameOutside st.data.dmem st1.data.dmem Y :=
      (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp', b, sz, hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          dsimp only at h1 h2
          exact .inl ⟨by omega, by omega⟩
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          dsimp only at h1 h2
          rw [eS] at h1 h2
          exact .inr ⟨by omega, by omega⟩
    have hcf1 : CallFrame (mE m) (B m) (svWs m) st1.data := fx.bd.cf.keep hfa (svX Y fun q h => by omega) hm1.df hk1
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp1]
      exact eval_ptr rfl 24
    have hs1 : (rspOf st1.data).toNat = (rspOf m).toNat - 5424 := by
      rw [hsp1, toNat_add_ofNat _ _ (by omega), hG]; omega
    have hdst : Memcpy.dst st1.data = at' (B m) 3320 := by
      show st1.data.regs.get64 .rdi = _
      rw [reg_of hm1 di1]
      exact (eval_ptr rfl 3352).trans (aG hpre 3320).symm
    have hsrc : Memcpy.src st1.data = at' (B m) 1264 := by
      show st1.data.regs.get64 .rsi = _
      rw [reg_of hm1 si1]
      exact (eval_ptr rfl 1296).trans (aG hpre 1264).symm
    have hlen : Memcpy.len st1.data = 2048 := by
      show (st1.data.regs.get64 .rdx).toNat = _
      rw [reg_of hm1 dx1]
      rfl
    have hz : (Memcpy.zone st1.data).toNat = (rspOf m).toNat - 5464 := by
      unfold Memcpy.zone; rw [toNat_below (by omega), hs1]; omega
    have hkm1 := hk.trans hk1
    obtain ⟨dM, dN, -⟩ := stackPartE hpre (b := at' (B m) 3320) (n := 2048) (by rw [eBo 3320 (by decide)]; omega)
      (by rw [eBo 3320 (by decide)]; omega)
    obtain ⟨sM, sN, -⟩ := stackPartE hpre (b := at' (B m) 1264) (n := 2048) (by rw [eBo 1264 (by decide)]; omega)
      (by rw [eBo 1264 (by decide)]; omega)
    obtain ⟨zM, zN, -⟩ := stackPartE hpre (b := Memcpy.zone st1.data) (n := 48) (by rw [hz]; omega)
      (by rw [hz]; omega)
    have hP : Memcpy.Pre st1.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, zM.of_kept hkm1, zN, ?_, ?_, by omega,
        hm1.df.trans (fx.bd.cf.df.trans hpre.stk.df)⟩
      all_goals try rw [hdst]
      all_goals try rw [hsrc]
      all_goals try rw [hlen]
      · exact dM.of_kept hkm1
      · exact dN
      · exact sM.of_kept hkm1
      · exact sN
      · unfold Apart; rw [eBo 3320 (by decide), eBo 1264 (by decide)]; omega
      · unfold Apart; rw [eBo 3320 (by decide), hz]; omega
      · unfold Apart; rw [eBo 1264 (by decide), hz]; omega
    refine CallFrame.step hcf1 hpc1 hmc hP
      (X := fun q => InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) q ∨ InRange (Memcpy.zone st1.data) 40 q)
      (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) ?_ fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ (.inr ?_)
    · refine svX (fun q => InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) q ∨
        InRange (Memcpy.zone st1.data) 40 q) fun q h => ?_
      rw [hdst, hlen] at h
      rcases h with h | h
      · rw [inRange_iff dN, eBo 3320 (by decide)] at h; omega
      · rw [inRange_iff (zN.mono (by decide)), hz] at h; omega
    let Z : BitVec 64 → Prop := fun q => Y q ∨
      ((rspOf m).toNat - 2096 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 48) ∨
      ((rspOf m).toNat - 5464 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 5424)
    have hfZ : SameOutside st.data.dmem st2.data.dmem Z := (hfa.trans hq.2.2.1).mono fun q h => by
      rcases h with h | h | h
      · exact .inl h
      · rw [hdst, hlen, inRange_iff dN, eBo 3320 (by decide)] at h; exact .inr (.inl ⟨by omega, by omega⟩)
      · rw [inRange_iff (zN.mono (by decide)), hz] at h; exact .inr (.inr ⟨by omega, by omega⟩)
    have hfS : SameOutside st.data.dmem st2.data.dmem (InStk K m) := hfZ.mono fun q h => by
      rcases h with (h | h) | h | h <;> exact ⟨by omega, by omega⟩
    have hk12 : Kept st.data.dmem st2.data.dmem := hk1.trans hq.2.2.2.2.1
    have hsp2' : rspOf st2.data = B m := by rw [hsp2, hsp1, BitVec.add_assoc, bG hpre]; rfl
    have kw : ∀ o, o + 8 ≤ 1264 → 32 ≤ o →
        word st2.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o h1 h2 =>
      word_keepY hfZ (by rw [eBo o (by omega)]; omega) fun q hq => by
        rw [eBo o (by omega)]
        rcases hq with (h | h) | h | h <;> omega
    have fx2 := fx.move hpre hfS hk12 hsp2' hcf2 (fun o ho => kw o (by unfold KeepO at ho; omega)
      (by unfold KeepO at ho; omega)) ((hcs2 .rbx rfl).trans (reg_all hm1 k1 (q := .rbx) (by simp)))
      ((hcs2 .r14 rfl).trans (reg_all hm1 k1 (q := .r14) (by simp)))
    have hes : esAt st1.data.dmem (at' (B m) 1264) (w + 1) = esAt st.data.dmem (at' (B m) 1264) w ++
        [applyMap ch (BitVec.ofNat 128 (2 ^ w))] :=
      esAt_store (d := st.data.dmem) (d' := st1.data.dmem) (fun o ho => by
        rw [atAdd]
        exact word_keepY hfa (by rw [eBo _ (by omega)]; omega) fun q hq => by
          rw [eBo _ (by omega)]; rcases hq with h | h <;> omega) (hx hm1 rg1 a1 b1)
    have hmv : esAt st2.data.dmem (at' (B m) 3320) 128 = esAt st1.data.dmem (at' (B m) 1264) 128 :=
      esAt_move fun o ho => by
        have hb := hq.1
        rw [hdst, hsrc, hlen] at hb
        exact word_of_bytesOf hb (sM.of_kept hkm1) (dM.of_kept (hkm1.trans hq.2.2.2.2.1)) (by omega)
    refine ⟨coordWeights ch, hpc2, fx2.bd, ?_, fx2.cfg, fx2.clv, fx2.sep, fx2.cont, fx2.fw⟩
    rw [hmv]
    subst hw7
    rw [show esAt st1.data.dmem (at' (B m) 1264) 128 = _ from hes, a.out, ← coord_take hw]
    exact List.take_of_length_le (by simp [coord_len])

end

end

end X86.Pilot.StackOpenHead
