module

public import X86.Pilot.NodeAggPlan1
public import X86.Pilot.PSumImg

/-!
# `Node::__aggregate_with`: the first `Region::plan`'s call

`AtP1`: the state at the call (RDI the slot at 384, RSI 0, RDX:RCX the raw leanXMSS claims, R8:R9 the lists), `MP`
there. `raw_claims`, `lists_x`: the claims it reads are the model's. `plan1Pre`: `PlanH.Pre` at the call.
-/

namespace X86.Pilot.NodeAggPlan

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw

@[expose] public section

variable [XHostV] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- The frame the walk to the call writes (region 0): the return address, 72, 160. -/
def limP : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 104, 112), (0, 192, 200)]

/-- **At the first plan's call**: a state `st` with `Body`, the call's machine `d` (its frame written by the walk),
RSP, the arguments, the registers 398 needs, `MP` on `d`. -/
structure AtP1 (K : Nat) (m : MachineData) (st : MachineState) (d : MachineData) : Prop where
  bd : Body K m st
  f1 : SameOutside st.data.dmem d.dmem (InLim m limP)
  k1 : Kept st.data.dmem d.dmem
  sp : rspOf d = R0 m + BitVec.ofNat 64 24
  df : d.df = st.data.df
  rdi : d.regs.get64 .rdi = fa m 384
  rsi : d.regs.get64 .rsi = 0
  rdx : d.regs.get64 .rdx = d.regs.get64 .rbp
  rcx : d.regs.get64 .rcx = BitVec.ofNat 64 (nRx m)
  r8 : d.regs.get64 .r8 = word d.dmem (fa m 312)
  r9 : d.regs.get64 .r9 = reg m .rcx
  rbx : d.regs.get64 .rbx = reg m .rcx
  r12 : d.regs.get64 .r12 = BitVec.ofNat 64 (daPick m)
  r14 : d.regs.get64 .r14 = fa m 384
  r15 : d.regs.get64 .r15 = word d.dmem (fa m 312)
  srt : ∀ i < nC m, sorted (childOf m i).xmss && sorted (childOf m i).sphincs
  mp : MP m d.dmem (d.regs.get64 .rbp)

omit [XHostV] [AllocModel] in
/-- Raw claims copied are the raw signers' first 64 bytes. -/
theorem raw_claims {d : DataMem} {P src : BitVec 64} {e n : Nat} (h : RawAt m d P src e n) :
    claimsB d P n = (List.range n).map fun j => bytesAt m.dmem (src + BitVec.ofNat 64 (e * j)) 64 := by
  unfold claimsB bytesAt
  refine List.map_congr_left fun j hj => List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hj hi
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, h j hj i hi]

omit [XHostV] [AllocModel] in
/-- The leanXMSS claims at the call are the model's. -/
theorem rawX_eq {d : DataMem} {P : BitVec 64} (h : RawAt m d P (ptrAt m.dmem (rxH m)) 2468 (nRx m)) :
    claimsB d P (nRx m) = (inOf m).xmss := by
  rw [raw_claims h]; rfl

omit [XHostV] in
/-- The children's lists of scheme `s` (0 leanXMSS, 24 leanSPHINCS) are the model's. -/
theorem lists_eq {d : DataMem} {L : BitVec 64} (h : ListsAt m d L (nCh m) (nCh m)) :
    ((List.range (nCh m)).map fun i => claimsV d (L + BitVec.ofNat 64 (48 * i + 24 * 0))) =
      (inOf m).children.map (·.xmss) ∧
    ((List.range (nCh m)).map fun i => claimsV d (L + BitVec.ofNat 64 (48 * i + 24 * 1))) =
      (inOf m).children.map (·.sphincs) := by
  refine ⟨?_, ?_⟩
  · show _ = ((List.range (nCh m)).map (childOf m)).map (·.xmss)
    rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    exact (h.val i hi).1
  · show _ = ((List.range (nCh m)).map (childOf m)).map (·.sphincs)
    rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    exact (h.val i hi).2

/-- No image byte in a range of the window or the registry. -/
theorem img_ap (hpre : Pre K Kc F m) {q : BitVec 64} (hq : ImgByte q) {b : BitVec 64} {n : Nat}
    (h : InRange b n q) (hr : ((W K m).toNat ≤ b.toNat ∧ b.toNat + n ≤ (rspOf m).toNat + 8) ∨ (b = base ∧ n = size)) :
    False := by
  obtain ⟨h1, -, h3, hw, -⟩ := geo hpre
  rcases hr with ⟨a, c⟩ | ⟨rfl, rfl⟩
  · have hn : NoWrap b n := by unfold NoWrap; omega
    rw [inRange_iff hn] at h
    refine hpre.x.imgA q hq ⟨(W K m, stack + K + 8), by simp [wrL], ?_⟩
    show InRange (W K m) (stack + K + 8) q
    rw [inRange_iff (by omega)]
    omega
  · exact hpre.x.imgA q hq ⟨(base, size), by simp [wrL], h⟩

/-- **The image at any later point**: through changes to the writable ranges or to bytes not data memory. -/
theorem img_of (hpre : Pre K Kc F m) {d : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside m.dmem d X)
    (hX : ∀ q, X q → InAny (wrL K m) q ∨ m.dmem.get? q = none) : Loaded X86.Code.image d :=
  Loaded.of_sameOutside hpre.x.img hf ((DataTree.All.and hpre.x.img (PSumImg.imgAll hpre.x.imgA)).imp
    fun _ _ _ ⟨hd, hs⟩ i hi hw => by
      rcases hX _ hw with h | h
      · exact hs i hi h
      · have := SOCImg.DirsAt.mapped hd i hi
        rw [h] at this
        exact absurd this (by decide))

omit [XHostV] [AllocModel] in
theorem mz (d : DataMem) (a : BitVec 64) : Mapped d a 0 ∧ NoWrap a 0 :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), by unfold NoWrap; have := a.isLt; omega⟩

/-- The callee's RSP and window at the call. -/
theorem w_kc (hpre : Pre K Kc F m) {d : MachineData} (hsp : rspOf d = R0 m + BitVec.ofNat 64 24) :
    (rspOf d).toNat = (G m).toNat - 8 ∧ (MallocKit.W Kc d).toNat = (G m).toNat - 8 - (stack + Kc) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have e : (rspOf d).toNat = (R0 m).toNat + 24 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  refine ⟨by omega, ?_⟩
  unfold MallocKit.W
  rw [toNat_below (by omega)]
  omega

/-- **`Region::plan`'s precondition** at the first call. -/
theorem plan1Pre (hpre : Pre K Kc F m) {st : MachineState} {d : MachineData} (hA : AtP1 K m st d) :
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
  refine ⟨⟨by omega, wM, wN, wG, hdf⟩, by omega, hdf, ?_, ?_, hpre.x.lab, ?_, ?_, ?_⟩
  · refine img_of hpre (hA.bd.fr.trans hA.f1) fun q h => ?_
    rcases h with h | h
    · exact h
    · have := inLim_le (lo := 24) (hi := 200) (by decide) h
      exact .inl (r0_win hpre (by omega) (by omega))
  · rintro q hq ⟨r, hr, hin⟩
    simp only [PlanH.wr, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only at hin
    · rw [ha1] at hin; exact img_ap hpre hq hin (.inl ⟨by omega, by omega⟩)
    · exact img_ap hpre hq hin (.inl ⟨by omega, by omega⟩)
    · exact img_ap hpre hq hin (.inr ⟨rfl, rfl⟩)
  · have hraw : PlanH.raw d = (inOf m).xmss := by
      unfold PlanH.raw
      rw [show a3 d = d.regs.get64 .rbp from hA.rdx, show a4 d = _ from hA.rcx, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := nrx_lt hpre; omega)]
      exact rawX_eq hM.xraw
    have hls : PlanH.lists d = (inOf m).children.map (·.xmss) := by
      unfold PlanH.lists PlanH.lv
      rw [show a2 d = 0 from hA.rsi, show a5 d = _ from hA.r8, show a6 d = _ from hA.r9]
      exact (lists_eq hM.ls).1
    refine ⟨by rw [show a2 d = 0 from hA.rsi]; decide, ?_⟩
    rw [hraw, hls]
    exact (ok_plans hpre.ok).1
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [show a3 d = d.regs.get64 .rbp from hA.rdx, show a4 d = _ from hA.rcx, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := nrx_lt hpre; omega)]
          by_cases h0 : nRx m = 0
          · rw [h0]; exact mz _ _
          · exact ⟨(hM.xblk h0).map, (hM.xblk h0).nw⟩
        · rw [show a5 d = _ from hA.r8, show a6 d = _ from hA.r9, show (reg m .rcx).toNat = nCh m from rfl]
          by_cases h0 : nCh m = 0
          · rw [h0]; exact mz _ _
          · exact ⟨(hM.blk h0).map, (hM.blk h0).nw⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
        rw [List.mem_range, show a6 d = _ from hA.r9] at hi
        unfold PlanH.lv
        rw [show a2 d = 0 from hA.rsi, show a5 d = _ from hA.r8]
        obtain ⟨hv, hcl⟩ := hM.ls.vec i hi 0 (by simp)
        have e : word d.dmem (fa m 312) + BitVec.ofNat 64 (48 * i + 24 * (0 : BitVec 64).toNat) =
            lvA (word d.dmem (fa m 312)) i 0 := rfl
        rw [e]
        by_cases h0 : lenAt d.dmem (lvA (word d.dmem (fa m 312)) i 0) = 0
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
