module

public import X86.Pilot.NodeAggPlan6

/-!
# `Node::__aggregate_with`: the second `Region::plan`'s call (431)

`AtP2`: the state at the call (RDI the slot at 384, RSI 1, RDX:RCX the raw leanSPHINCS claims, R8:R9 the lists), the
leanXMSS region's words saved in the frame (`xws`) and in RBP, R13. `plan2Pre`: `PlanH.Pre` there. `after_plan2`:
the state at 432 (`A432`): the leanSPHINCS region at 384, the leanXMSS one as it was at 398 (`d0`), its blocks kept.
-/

namespace X86.Pilot.NodeAggPlan

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw

@[expose] public section

variable [XHostV] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- The frame `wQ398` writes (region 0): the return address, the leanXMSS region's words, 560. -/
def limQ : List (Nat × Nat × Nat) :=
  [(0, 24, 32), (0, 72, 80), (0, 96, 104), (0, 144, 152), (0, 200, 208), (0, 248, 272), (0, 592, 600), (0, 648, 672)]

/-- The leanXMSS region's words (at 384 in `d0`) as the frame holds them from 431 on, and its claims' block `P`. -/
def xws (m : MachineData) (d0 : DataMem) (P : BitVec 64) : List (Nat × BitVec 64) :=
  [(40, word d0 (fa m 464)), (64, word d0 (fa m 408)), (112, word d0 (fa m 432)), (168, word d0 (fa m 440)),
    (216, word d0 (fa m 392)), (224, word d0 (fa m 416)), (232, word d0 (fa m 456)), (560, P),
    (616, word d0 (fa m 472)), (624, word d0 (fa m 448)), (632, word d0 (fa m 424))]

/-- **At the second plan's call**: `st` at 398 with `Body`, the call's machine `d`. -/
structure AtP2 (K : Nat) (m : MachineData) (st : MachineState) (d : MachineData) : Prop where
  bd : Body K m st
  f1 : SameOutside st.data.dmem d.dmem (InLim m limQ)
  k1 : Kept st.data.dmem d.dmem
  sp : rspOf d = R0 m + BitVec.ofNat 64 24
  df : d.df = st.data.df
  rdi : d.regs.get64 .rdi = fa m 384
  rsi : d.regs.get64 .rsi = 1
  rdx : d.regs.get64 .rdx = ptrAt d.dmem (fa m 928)
  rcx : d.regs.get64 .rcx = BitVec.ofNat 64 (nRs m)
  r8 : d.regs.get64 .r8 = word d.dmem (fa m 312)
  r9 : d.regs.get64 .r9 = reg m .rcx
  rbx : d.regs.get64 .rbx = reg m .rcx
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  r13 : d.regs.get64 .r13 = word st.data.dmem (fa m 400)
  r14 : d.regs.get64 .r14 = fa m 384
  r15 : d.regs.get64 .r15 = word d.dmem (fa m 312)
  rbp : d.regs.get64 .rbp = word st.data.dmem (fa m 384)
  ws : WordsAt d.dmem (G m) (xws m st.data.dmem (st.data.regs.get64 .rbp))
  srt : ∀ i < nC m, sorted (childOf m i).xmss && sorted (childOf m i).sphincs
  mp : MP m d.dmem (st.data.regs.get64 .rbp)
  rx : RegFresh m st.data.dmem (fa m 384) (rgX F m)

/-- The second plan's inputs are the model's. -/
theorem raw2 (hpre : Pre K Kc F m) {st : MachineState} {d : MachineData} (hA : AtP2 (F := F) K m st d) :
    PlanH.raw d = (inOf m).sphincs := by
  unfold PlanH.raw
  rw [show a3 d = _ from hA.rdx, show a4 d = _ from hA.rcx, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := nrs64 hpre; omega), raw_claims hA.mp.raw]
  rfl

omit [XHostV] in
theorem lists2 {st : MachineState} {d : MachineData} (hA : AtP2 (F := F) K m st d) :
    PlanH.lists d = (inOf m).children.map (·.sphincs) := by
  unfold PlanH.lists PlanH.lv
  rw [show a2 d = 1 from hA.rsi, show a5 d = _ from hA.r8, show a6 d = _ from hA.r9]
  exact (lists_eq hA.mp.mem.ls).2

/-- **`Region::plan`'s precondition** at the second call. -/
theorem plan2Pre (hpre : Pre K Kc F m) {st : MachineState} {d : MachineData} (hA : AtP2 (F := F) K m st d) :
    PlanH.Pre F Kc d := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hal := hpre.al
  have hk0 : Kept m.dmem d.dmem := hA.bd.ko.trans hA.k1
  obtain ⟨hsp, hW⟩ := w_kc (Kc := Kc) hpre hA.sp
  have h384 := fa_nat hpre (o := 384) (by omega)
  obtain ⟨wM, wN, wG⟩ := win_kept hpre hk0 (b := MallocKit.W Kc d) (n := stack + Kc + 8) (by omega) (by omega)
  obtain ⟨sM, sN, sG⟩ := win_kept hpre hk0 (b := fa m 384) (n := 96) (by omega) (by omega)
  have hM := hA.mp.mem
  have hdf : d.df = false := hA.df.trans (hA.bd.df.trans hpre.df)
  have ha1 : a1 d = fa m 384 := hA.rdi
  have hns := nrs64 hpre
  refine ⟨⟨by omega, wM, wN, wG, hdf⟩, by omega, hdf, ?_, ?_, hpre.x.lab, ?_, ?_, ?_⟩
  · refine img_of hpre (hA.bd.fr.trans hA.f1) fun q h => ?_
    rcases h with h | h
    · exact h
    · have := inLim_le (lo := 24) (hi := 672) (by decide) h
      exact .inl (r0_win hpre (by omega) (by omega))
  · rintro q hq ⟨r, hr, hin⟩
    simp only [PlanH.wr, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only at hin
    · rw [ha1] at hin; exact img_ap hpre hq hin (.inl ⟨by omega, by omega⟩)
    · exact img_ap hpre hq hin (.inl ⟨by omega, by omega⟩)
    · exact img_ap hpre hq hin (.inr ⟨rfl, rfl⟩)
  · refine ⟨by rw [show a2 d = 1 from hA.rsi]; decide, ?_⟩
    rw [raw2 hpre hA, lists2 hA]
    exact (ok_plans hpre.ok).2
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [show a3 d = _ from hA.rdx, show a4 d = _ from hA.rcx, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega)]
          by_cases h0 : nRs m = 0
          · rw [h0]; exact mz _ _
          · exact ⟨(hM.vblk h0).map, (hM.vblk h0).nw⟩
        · rw [show a5 d = _ from hA.r8, show a6 d = _ from hA.r9, show (reg m .rcx).toNat = nCh m from rfl]
          by_cases h0 : nCh m = 0
          · rw [h0]; exact mz _ _
          · exact ⟨(hM.blk h0).map, (hM.blk h0).nw⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
        rw [List.mem_range, show a6 d = _ from hA.r9] at hi
        unfold PlanH.lv
        rw [show a2 d = 1 from hA.rsi, show a5 d = _ from hA.r8]
        obtain ⟨hv, hcl⟩ := hM.ls.vec i hi 24 (by simp)
        have e : word d.dmem (fa m 312) + BitVec.ofNat 64 (48 * i + 24 * (1 : BitVec 64).toNat) =
            lvA (word d.dmem (fa m 312)) i 24 := rfl
        rw [e]
        by_cases h0 : lenAt d.dmem (lvA (word d.dmem (fa m 312)) i 24) = 0
        · rw [h0]; exact mz _ _
        · obtain ⟨-, -, hm', hn', -⟩ := hv.own (by omega)
          rw [hcl, Nat.mul_comm] at hm' hn'
          exact ⟨hm', hn'⟩
    · simp only [PlanH.wr, List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      rw [ha1]
      exact ⟨sM, sN⟩
  · simp only [ADCallees.Sep, PlanH.wr, ha1, List.cons_append, List.nil_append]
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => by simp at h)
      List.Pairwise.nil))
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · intro _ _; unfold Apart; dsimp only; omega
      · intro _ _; exact sG
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      intro _ _; exact wG

end

end X86.Pilot.NodeAggPlan
