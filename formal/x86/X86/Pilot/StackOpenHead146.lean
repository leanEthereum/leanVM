module

public import X86.Pilot.StackOpenHead143
public import X86.Pilot.StackOpenWalksH
public import X86.Pilot.Memcpy

/-!
# `stack_open::open`'s head: a challenge stored (`h146`, from cut 146)

Walk `StackOpenWalksH.w146`: the challenge stored at frame `1264 + 16 i`; then the next sample (`At143 (i + 1)`) or,
after the sixteenth, the challenges' `memcpy` to frame 304 (`At155`), the samples' program done.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksH X86.Code.F.Stack_open_open

@[expose] public section

section
variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
/-- The challenge `i` stored: the run of challenges one longer, the last `x`. -/
theorem esAt_store {d d' : DataMem} {b : BitVec 64} {i : Nat} {x : V}
    (hk : ∀ o, o + 8 ≤ 16 * i → word d' (at' b 1264 + BitVec.ofNat 64 o) = word d (at' b 1264 + BitVec.ofNat 64 o))
    (hx : pair (word d' (b + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 1272))
      (word d' (b + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 1264)) = x) :
    esAt d' (at' b 1264) (i + 1) = esAt d (at' b 1264) i ++ [x] := by
  rw [esAt_succ, esAt_congr hk]
  have e : eAt d' (at' b 1264) i = x := by
    rw [← hx]
    unfold eAt
    simp only [at']
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add, show 1264 + (16 * i + 8) = 16 * i + 1272 by omega,
      show 1264 + 16 * i = 16 * i + 1264 by omega]
  rw [e]

/-- **A challenge stored**, then the next sample or the copy. -/
theorem h146 {C : Callees} {K k : Nat} (hp : Placed code k) (hK : 368 ≤ K)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    ∀ m, Pre C K m → ∀ i x st, At146 C K k m i x st →
      Eventually stepX (fun st' => At143 C K k m (i + 1) st' ∨ At155 C K k m st') st := by
  intro m hpre i x st a
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  have hi := a.lt
  obtain ⟨g0M, g0N, -⟩ := stackPartE hpre (b := G m) (n := 32) (by omega) (by omega)
  have eB : (B m + BitVec.ofNat 64 (16 * i)).toNat = (rspOf m).toNat - 5416 + 16 * i := by
    rw [toNat_add_ofNat _ _ (by omega), hB]
  obtain ⟨g1M, g1N, -⟩ := stackPartE hpre (b := B m + BitVec.ofNat 64 (16 * i)) (n := 1280) (by rw [eB]; omega)
    (by rw [eB]; omega)
  have hk := a.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 32), (B m + BitVec.ofNat 64 (16 * i), 1280)] (fun _ => 0)
    (Host.addrOf (k + 155)).toBitVec
  have hwf : E.WF := by env_with [⟨g0M.of_kept hk, g0N⟩, ⟨g1M.of_kept hk, g1N⟩] [hG, h0, h8, eB, hB, hi]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := a.bd.rsp.trans (bG hpre)
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (16 * i) := a.rbx
  have hm : Match E S146 st.data := by
    match_with using [S146] [hrsp, hrbx] [hG, hal, h0, h8, hGa, eB, hB, hi]
  -- the challenge's words
  have hcx : ∀ {S : SState} {st1 : MachineState}, Match E S st1.data → S.regions = [32, 1280] →
      loadSym S.mem 1 1272 8 = .reg .rdx → loadSym S.mem 1 1264 8 = .reg .rax →
      pair (word st1.data.dmem (B m + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 1272))
        (word st1.data.dmem (B m + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 1264)) = x := fun hm' hr ha hb => by
    rw [hm'.word hwf (r := 1) (sz := 1280) (by rw [hr]; rfl) rfl (by decide),
      hm'.word hwf (r := 1) (sz := 1280) (by rw [hr]; rfl) rfl (by decide), ha, hb]
    exact a.val
  have eBo : ∀ o, o < 5424 → (at' (B m) o).toNat = (rspOf m).toNat - 5416 + o := fun o ho => by
    simp only [at']; rw [toNat_add_ofNat _ _ (by omega), hB]
  have eBj : ∀ o j, o + j < 5424 → (at' (B m) o + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 5416 + o + j :=
    fun o j h => by rw [toNat_add_ofNat _ _ (by rw [eBo o (by omega)]; omega), eBo o (by omega)]
  have e1264 : ∀ o, at' (B m) 1264 + BitVec.ofNat 64 o = at' (B m) (1264 + o) := fun o => by
    simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have svX : ∀ (Y : BitVec 64 → Prop), (∀ q, Y q → q.toNat < (rspOf m).toNat - 48) →
      ∀ p ∈ svWs m, ∀ j < 8, ¬Y (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := fun Y hY p hp j hj h => by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨o1, o2⟩ : 5368 ≤ p.1 ∧ p.1 ≤ 5416 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have := hY _ h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega), hB] at this
    omega
  obtain ⟨dg, hdg⟩ := a.sep
  walk_keep hp w146 hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  all_goals rw [show E.regs .rbx = BitVec.ofNat 64 (16 * i) from hrbx,
    show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addN, BitVec.toNat_ofNat] at hc1
  all_goals ok_split w146_ok with k0 bx0 sp0 a0 b0 ww0 rg0 k1 bx1 dx1 si1 di1 sp1 l24 a1 b1 ww1 rg1
  all_goals have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  · -- the next sample
    have hi1 : i + 1 < 16 := by
      refine Classical.byContradiction fun hc => hc1 ?_
      have : i = 15 := by omega
      subst this
      decide
    have hfa : SameOutside st.data.dmem st1.data.dmem
        (fun q => (rspOf m).toNat - 4152 + 16 * i ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 4136 + 16 * i) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp', b, sz, hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        subst hp'
        simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        dsimp only at h1 h2
        rw [eB] at h1 h2
        exact ⟨by omega, by omega⟩
    have hfS : SameOutside st.data.dmem st1.data.dmem (InStk K m) := hfa.mono fun q h => ⟨by omega, by omega⟩
    have kw : ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 1264 + 16 * i ∨ 1280 + 16 * i ≤ o) →
        word st1.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o h1 h2 =>
      hfa.word fun j hj h => by
        rw [eBj o j (by omega)] at h
        omega
    have hcf1 : CallFrame (mE m) (B m) (svWs m) st1.data :=
      a.bd.cf.keep hfa (svX (fun q => (rspOf m).toNat - 4152 + 16 * i ≤ q.toNat ∧
        q.toNat < (rspOf m).toNat - 4136 + 16 * i) fun q h => by omega) hm1.df hk1
    have hsp1 : rspOf st1.data = B m := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp0]
      exact (eval_ptr rfl 32).trans (bG hpre).symm
    have hl1 := live_stk hpre hfS
    have hps : psOf st1.data.dmem (psP m) = psOf st.data.dmem (psP m) :=
      hdg.psOf hpre (hfS.mono fun q h => inStk_stack hpre h)
    have hes : esAt st1.data.dmem (at' (B m) 1264) (i + 1) = esAt st.data.dmem (at' (B m) 1264) i ++ [x] :=
      esAt_store (fun o ho => by rw [e1264]; exact kw _ (by omega) (.inl (by omega))) (hcx hm1 rg0 a0 b0)
    have hc := a.cont
    rw [← hes, ← hps, show 15 - i = 16 - (i + 1) by omega] at hc
    refine .done _ (.inl ⟨hpc1, body_stk hpre a.bd hfS hk1 hsp1 hcf1, ?_, hi1, ?_,
      (reg_all hm1 k0 (q := .r14) (by simp)).trans a.r14,
      ⟨dg, hdg.keep hfS fun q h => .inr (inStk_stack hpre h)⟩, ?_, hc,
      fw_keep a.fw fun o ho => by have := fwO_le o ho; exact kw _ (by omega) (.inl (by omega))⟩)
    · refine CfgAt.move a.cfg (hfS.mono fun q h => inStk_wb hpre h) hk1 (fun q _ => hl1 q) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals exact kw _ (by decide) (.inl (by omega))
    · show st1.data.regs.get64 .rbx = _
      rw [reg_of hm1 bx0]
      simp only [Sym.eval]
      rw [show E.regs .rbx = BitVec.ofNat 64 (16 * i) from hrbx,
        show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addN]
      congr 1
      omega
    · refine ClV.keep a.clv (hfS.mono fun q h => inStk_wb hpre h) hk1 (fun q _ => hl1 q) ?_ ?_ ?_
      all_goals exact kw _ (by decide) (.inl (by omega))
  · -- the copy
    have hi15 : i = 15 := by
      have : (16 + 16 * i) % 2 ^ 64 = 16 + 16 * i := Nat.mod_eq_of_lt (by omega)
      omega
    subst hi15
    let Y : BitVec 64 → Prop := fun q => ((rspOf m).toNat - 5424 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 5416) ∨
      ((rspOf m).toNat - 3912 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 3896)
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
          rw [eB] at h1 h2
          exact .inr ⟨by omega, by omega⟩
    have hcf1 : CallFrame (mE m) (B m) (svWs m) st1.data := a.bd.cf.keep hfa (svX Y fun q h => by omega) hm1.df hk1
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := by
      show st1.data.regs.get64 .rsp = _
      rw [reg_of hm1 sp1]
      exact eval_ptr rfl 24
    have hs1 : (rspOf st1.data).toNat = (rspOf m).toNat - 5424 := by
      rw [hsp1, toNat_add_ofNat _ _ (by omega), hG]; omega
    have hdst : Memcpy.dst st1.data = at' (B m) 304 := by
      show st1.data.regs.get64 .rdi = _
      rw [reg_of hm1 di1]
      exact (eval_ptr rfl 336).trans (aG hpre 304).symm
    have hsrc : Memcpy.src st1.data = at' (B m) 1264 := by
      show st1.data.regs.get64 .rsi = _
      rw [reg_of hm1 si1]
      exact (eval_ptr rfl 1296).trans (aG hpre 1264).symm
    have hlen : Memcpy.len st1.data = 256 := by
      show (st1.data.regs.get64 .rdx).toNat = _
      rw [reg_of hm1 dx1]
      rfl
    have hz : (Memcpy.zone st1.data).toNat = (rspOf m).toNat - 5464 := by
      unfold Memcpy.zone; rw [toNat_below (by omega), hs1]; omega
    have hkm1 := hk.trans hk1
    obtain ⟨dM, dN, -⟩ := stackPartE hpre (b := at' (B m) 304) (n := 256) (by rw [eBo 304 (by decide)]; omega)
      (by rw [eBo 304 (by decide)]; omega)
    obtain ⟨sM, sN, -⟩ := stackPartE hpre (b := at' (B m) 1264) (n := 256) (by rw [eBo 1264 (by decide)]; omega)
      (by rw [eBo 1264 (by decide)]; omega)
    obtain ⟨zM, zN, -⟩ := stackPartE hpre (b := Memcpy.zone st1.data) (n := 48) (by rw [hz]; omega)
      (by rw [hz]; omega)
    have hP : Memcpy.Pre st1.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, zM.of_kept hkm1, zN, ?_, ?_, by omega,
        hm1.df.trans (a.bd.cf.df.trans hpre.stk.df)⟩
      all_goals try rw [hdst]
      all_goals try rw [hsrc]
      all_goals try rw [hlen]
      · exact dM.of_kept hkm1
      · exact dN
      · exact sM.of_kept hkm1
      · exact sN
      · unfold Apart; rw [eBo 304 (by decide), eBo 1264 (by decide)]; omega
      · unfold Apart; rw [eBo 304 (by decide), hz]; omega
      · unfold Apart; rw [eBo 1264 (by decide), hz]; omega
    refine CallFrame.step hcf1 hpc1 hmc hP
      (X := fun q => InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) q ∨ InRange (Memcpy.zone st1.data) 40 q)
      (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) ?_ fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ (.inr ?_)
    · refine svX (fun q => InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) q ∨
        InRange (Memcpy.zone st1.data) 40 q) fun q h => ?_
      rw [hdst, hlen] at h
      rcases h with h | h
      · rw [inRange_iff dN, eBo 304 (by decide)] at h; omega
      · rw [inRange_iff (zN.mono (by decide)), hz] at h; omega
    -- the copy's frame as numbers
    let Z : BitVec 64 → Prop := fun q => Y q ∨ ((rspOf m).toNat - 5112 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 4856) ∨
      ((rspOf m).toNat - 5464 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 5424)
    have hfZ : SameOutside st.data.dmem st2.data.dmem Z := (hfa.trans hq.2.2.1).mono fun q h => by
      rcases h with h | h | h
      · exact .inl h
      · rw [hdst, hlen, inRange_iff dN, eBo 304 (by decide)] at h; exact .inr (.inl ⟨by omega, by omega⟩)
      · rw [inRange_iff (zN.mono (by decide)), hz] at h; exact .inr (.inr ⟨by omega, by omega⟩)
    have hfS : SameOutside st.data.dmem st2.data.dmem (InStk K m) := hfZ.mono fun q h => by
      rcases h with (h | h) | h | h <;> exact ⟨by omega, by omega⟩
    have hk12 : Kept st.data.dmem st2.data.dmem := hk1.trans hq.2.2.2.2.1
    have hsp2 : rspOf st2.data = B m := by rw [hsp2, hsp1, BitVec.add_assoc, bG hpre]; rfl
    have hl2 := live_stk hpre hfS
    have kw : ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 304 ∨ 560 ≤ o ∧ o + 8 ≤ 1504) →
        word st2.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o h1 h2 =>
      hfZ.word fun j hj h => by
        simp only [Z, Y] at h
        rw [eBj o j (by omega)] at h
        omega
    have hps : psOf st2.data.dmem (psP m) = psOf st.data.dmem (psP m) :=
      hdg.psOf hpre (hfS.mono fun q h => inStk_stack hpre h)
    have hes : esAt st1.data.dmem (at' (B m) 1264) (15 + 1) = esAt st.data.dmem (at' (B m) 1264) 15 ++ [x] :=
      esAt_store (fun o ho => by
        rw [e1264]
        exact hfa.word fun j hj h => by simp only [Y] at h; rw [eBj _ j (by omega)] at h; omega) (hcx hm1 rg1 a1 b1)
    have hmv : esAt st2.data.dmem (at' (B m) 304) 16 = esAt st1.data.dmem (at' (B m) 1264) 16 :=
      esAt_move fun o ho => by
        have hb := hq.1
        rw [hdst, hsrc, hlen] at hb
        exact word_of_bytesOf hb (sM.of_kept hkm1) (dM.of_kept (hkm1.trans hq.2.2.2.2.1)) (by omega)
    have hc := a.cont
    rw [show 15 - 15 = 0 from rfl, restSamples_zero, ← hes, ← hmv, ← hps] at hc
    refine ⟨hpc2, body_stk hpre a.bd hfS hk12 hsp2 hcf2, ?_, ⟨dg, hdg.keep hfS fun q h => .inr (inStk_stack hpre h)⟩,
      ?_, hc, fw_keep a.fw fun o ho => by
        simp only [fwO, List.mem_cons, List.not_mem_nil, or_false] at ho; exact kw _ (by omega) (by omega)⟩
    · refine CfgAt.move a.cfg (hfS.mono fun q h => inStk_wb hpre h) hk12 (fun q _ => hl2 q) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals exact kw _ (by decide) (by decide)
    · refine ClV.keep a.clv (hfS.mono fun q h => inStk_wb hpre h) hk12 (fun q _ => hl2 q) ?_ ?_ ?_
      all_goals exact kw _ (by decide) (by decide)

/-- **A sample**: the next turn, or after the sixteenth the challenges' copy. -/
theorem h143 {C : Callees} {K k : Nat} (hp : Placed code k) (hK : 368 ≤ K)
    (hs : Spec (Labels.label sampL) Sample.Pre Sample.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : H143 C K k := fun m hpre i st a =>
  Eventually.bind (h143a hp hK hs m hpre i st a) fun _ ⟨x, a'⟩ => h146 hp hK hmc m hpre i x _ a'

end

end

end X86.Pilot.StackOpenHead
