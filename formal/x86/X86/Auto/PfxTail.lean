module

public import X86.Auto.PfxStep

/-!
# `path_fold`: the turn's end, the loop, the contract
-/

namespace X86.Auto.Pfx

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Code.F.Keccak256_path_fold_f50d39a1

@[expose] public section

/-- The return of the function. -/
def Ret [XHostV] [AllocModel] (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV m st.data

/-- **The return leaf's state**: it copies the leaf's block to the output. -/
structure ShapesR (S : SState) : Prop where
  lim : limOf S = [(2, 8, 16), (2, 0, 8)]
  o0 : loadSym S.mem 2 0 8 = .load 1 0 8
  o8 : loadSym S.mem 2 8 8 = .load 1 8 8

theorem cC_heap : cC.heap = [(.var 2, .lit 256)] := rfl

theorem shapesR : ShapesR wC.S1 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

section
variable [XHostV] [AllocModel] {k : Nat} {m d : MachineData} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- **The return**: the output holds the fold, the writes in the stack, the leaf's block and the output. -/
theorem retPost (hpre : PreV m) (hC : At2H k m 168 [(Wb m, 1288)] cC (InvC m) g st)
    (hz : (g 18).toNat + 1 = 16) {st' : MachineState} (hm : Match (cC.envAt k g st.data) wC.S1 st'.data)
    (h3 : Saved m st'.data)
    (h4 : SameOutside m.dmem st'.data.dmem (fun a => Foot m 168 [(Wb m, 1288)] (cC.H k g st.data) a ∨
      ∃ r ∈ [1, 2], ∃ b n, (cC.regions g)[r]? = some (b, n) ∧ InRange b n a)) :
    PostV m st'.data := by
  obtain ⟨hz0, hV, hc⟩ := id hC.p
  have e4 : g 4 = curOf m := Fixed.rsi hC.fixed
  have e5 : g 5 = outOf m := Fixed.rdi hC.fixed
  have e2 : g 2 = pathOf m := Fixed.rcx hC.fixed
  have hb2 : ((cC.envAt k g st.data).regions)[2]? = some (g 5, 16) := by
    show (cC.regions g)[2]? = _
    rw [Cut.regions_get, show cC.rs[2]? = some (5, 16) from rfl]
    rfl
  have hb1 : ((cC.envAt k g st.data).regions)[1]? = some (g 4, 16) := by
    show (cC.regions g)[1]? = _
    rw [Cut.regions_get, show cC.rs[1]? = some (4, 16) from rfl]
    rfl
  have hcm : Mapped st.data.dmem (g 4) 16 := by
    rw [e4]; exact hV.sep.map (curOf m, 16) (List.mem_append_left _ (by simp [ownP]))
  have hnwO : NoWrap (outOf m) 16 := hpre.sep.nw (outOf m, 16) (List.mem_append_left _ (by simp [ownP]))
  have hnwC : NoWrap (curOf m) 16 := hpre.sep.nw (curOf m, 16) (List.mem_append_left _ (by simp [ownP]))
  have hnwW : NoWrap (Wb m) 1464 := hpre.sep.nw (Wb m, 1464) (List.mem_append_left _ (by simp [ownP]))
  have hw0 : word st'.data.dmem (outOf m) = word st.data.dmem (curOf m) := by
    have := V.wordN_leaf hm hC.wf hb2 (o := 0) (n := 8) (by omega) (by omega)
    rw [shapesR.o0, V.ev_loadN (k := k) (c := cC.toCut) hb1 hcm (by omega), e5, e4,
      show BitVec.ofNat 64 0 = 0#64 from rfl] at this
    simp only [BitVec.add_zero] at this
    exact this
  have hw8 : word st'.data.dmem (outOf m + BitVec.ofNat 64 8) = word st.data.dmem (curOf m + BitVec.ofNat 64 8) := by
    have := V.wordN_leaf hm hC.wf hb2 (o := 8) (n := 8) (by omega) (by omega)
    rw [shapesR.o8, V.ev_loadN (k := k) (c := cC.toCut) hb1 hcm (by omega), e5, e4] at this
    exact this
  have hout : dgAt st'.data.dmem (outOf m) = rootOf m := by
    unfold rootOf
    rw [← hz, ← hc]
    exact Prod.ext hw0 hw8
  have hs : SameOutside st.data.dmem st'.data.dmem (fun a => ∃ c ∈ [(outOf m, 16)], In c a) := by
    refine (hm.sameOutside_within hC.wf (writesWithin_limOf _)).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
    rw [shapesR.lim] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    refine ⟨(outOf m, 16), List.mem_singleton_self _, ?_⟩
    show InRange (outOf m) 16 a
    rw [inRange_iff hnwO, ← e5]
    rcases hp with rfl | rfl
    all_goals
      rw [hb2] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      dsimp only at h1 h2
      omega
  have hV' := (Views.leaf hV ⟨hs.mono fun a h => .inl h, hm.kept hC.wf⟩ hs (I := [2])
    (All2.cons ⟨_, rfl, wi_refl _⟩ All2.nil)).1
  refine ⟨hout, ⟨fun a ha => ?_, h3.2.1⟩, h3⟩
  by_cases hp : InRange (pathOf m) 256 a
  · exact hV'.ro (pathOf m, 256) (by simp [roP]) a hp
  · refine h4 a fun hh => ha ?_
    rcases hh with (hf | ho | hH) | ⟨r, hr, b, n, hb, hin⟩
    · exact .inl ⟨(Wb m, 1456), List.mem_cons_self .., inFrame hpre hf⟩
    · obtain ⟨o, ho, h⟩ := ho
      rw [List.mem_singleton.mp ho] at h
      exact .inl ⟨(Wb m, 1456), List.mem_cons_self .., inWin hpre (by omega) h⟩
    · obtain ⟨o, ho, h⟩ := hH
      simp only [Cut2H.H, heapOf, cC_heap, List.map_cons, List.map_nil, List.mem_singleton, ev_var, ev_lit,
        vars_envAt] at ho
      rw [ho] at h
      exact absurd (by rw [← e2]; exact h) hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [show (cC.regions g)[1]? = some (g 4, 16) from hb1] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact .inl ⟨(curOf m, 16), by simp, by rw [← e4]; exact hin⟩
      · rw [show (cC.regions g)[2]? = some (g 5, 16) from hb2] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact .inl ⟨(outOf m, 16), by simp, by rw [← e5]; exact hin⟩

/-- The turn's end: the leaf's block holds the fold over `z + 1` entries; the next turn or the return. -/
theorem tailStep (hp : Placed code k) (hpre : PreV m) (hC : At2H k m 168 [(Wb m, 1288)] cC (InvC m) g st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ ∃ g', At2H k m 168 [(Wb m, 1288)] cH (Inv m) g' st' ∧
      (g' 18).toNat = (g 18).toNat + 1) st := by
  obtain ⟨hz, hV, hcur⟩ := id hC.p
  have hnwC : NoWrap (curOf m) 16 := hpre.sep.nw (curOf m, 16) (List.mem_append_left _ (by simp [ownP]))
  refine At2H.walkA hp hC rfl (halF hpre) wC (by walk_ret) ?_
  auto_leaves
    (auto_retW hC [1, 2]
     have h1' := hc.1
     simp only [sev_not, sev_cmp, ev_bin, ev_var, ev_lit, vars_envAt, ap_add, cmp_eq, Bool.not_eq_false',
       beq_iff_eq] at h1'
     have h2' := congrArg BitVec.toNat h1'
     rw [toNat_add_ofNat _ _ (by omega)] at h2'
     simp only [BitVec.toNat_ofNat] at h2'
     exact .inl ⟨h1, h2, retPost hpre hC (by omega) hm h3 h4⟩)
    (auto_toH hC cH (Inv m) [Inv, VP]
     pre (have hc1 := hc.1
          simp only [sev_not, sev_cmp, ev_bin, ev_var, ev_lit, vars_envAt, ap_add, cmp_eq, Bool.not_eq_true',
            beq_eq_false_iff_ne, ne_eq] at hc1
          have hne : (g 18).toNat + 2 ≠ 17 := fun h => hc1 (BitVec.eq_of_toNat_eq (by
            rw [toNat_add_ofNat _ _ (by omega)]
            simp only [BitVec.toNat_ofNat]
            omega))
          obtain ⟨hV', hk⟩ := At2H.leafV hC rfl hm (L := []) (by decide +kernel) (by decide) hV (I := [])
            All2.nil)
     · rw [dgAt_sameOn (hk 1 (curOf m, 16) rfl (by decide)) hnwC, hcur,
         show (g 18 + 1#64).toNat = (g 18).toNat + 1 from toNat_add_ofNat _ _ (by have := (g 18).isLt; omega)]
     · intro q hq
       rw [show cH.hregs = [] from rfl] at hq
       cases hq)
    (fail "no call")

/-- **The contract**: the entry, then sixteen turns (carve, call, end). -/
theorem spec (hp : Placed code k)
    (hth : Spec (Labels.label X86.Code.F.Hash_th_f3ef5305.sym) XmssTh.Pre XmssTh.Post) :
    Spec (Host.addrOf k) PreV PostV := fun m hpre =>
  (entry hp hpre).bind fun _ ⟨g, hH⟩ =>
  Sym.loop (Q := Ret m) (fun n st => ∃ g, n = 16 - (g 18).toNat ∧ At2H k m 168 [(Wb m, 1288)] cH (Inv m) g st)
    (fun _ _ ⟨g0, hn, hH⟩ => (callStep hp hth hpre (carveStep hpre hH)).bind fun _ ⟨g1, hC, hi⟩ =>
      (tailStep hp hpre hC).mono fun _ h => h.elim .inl fun ⟨g2, hH2, hi2⟩ =>
        .inr ⟨_, by
          have h1 := hH.p.1
          have h2 := hH2.p.1
          have h3 : (g1 18).toNat = (g0 18).toNat := hi
          have h4 : (g2 18).toNat = (g1 18).toNat + 1 := hi2
          omega, g2, rfl, hH2⟩)
    ⟨g, rfl, hH⟩

end

end

end X86.Auto.Pfx
