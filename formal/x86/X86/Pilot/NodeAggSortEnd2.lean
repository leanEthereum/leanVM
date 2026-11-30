module

public import X86.Pilot.NodeAggSortEnd1
public import X86.Pilot.NodeAggStepLists7

/-!
# `Node::__aggregate_with`: `reserve` of the raw leanXMSS claims' vector, to 273

`AtRes`: the state at the call (walks `wT257`, `wT252`), from a state with `Body` and `M174` and the vector's header
written (`toRes`). `after_reserve`: `reserve(928, nX)` does not grow (the capacity is `nX`, the length 0), so it keeps
everything but its stack (`l273_keep`), and 273's facts hold.
-/

namespace X86.Pilot.NodeAggSortEnd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- The frame walks `wT257` and `wT252` write (region 0): the return address, the words at 48 and 80, the header. -/
def limR : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 80, 88), (0, 112, 120), (0, 960, 984)]

/-- **At `reserve`'s call**: a state `st` with `Body`, the call's machine `d` (its frame written by the walk), RSP, the
arguments (the vector at 928, `nX`), 273's facts on `d`. -/
structure AtRes (K : Nat) (m : MachineData) (st : MachineState) (d : MachineData) : Prop where
  bd : Body K m st
  f1 : SameOutside st.data.dmem d.dmem (InLim m limR)
  k1 : Kept st.data.dmem d.dmem
  sp : rspOf d = R0 m + BitVec.ofNat 64 24
  df : d.df = st.data.df
  rdi : d.regs.get64 .rdi = fa m 928
  rsi : d.regs.get64 .rsi = BitVec.ofNat 64 (nRx m)
  inv : IResX m d

omit [XHost] in
theorem l_nw {d : DataMem} {L : BitVec 64} (hb : nCh m ≠ 0 → Blk m d L (48 * nCh m)) : NoWrap L (48 * nCh m) := by
  by_cases h0 : nCh m = 0
  · rw [h0, Nat.mul_zero]; unfold NoWrap; have := L.isLt; omega
  · exact (hb h0).nw

omit [XHost] in
theorem l_out {d : DataMem} {X : BitVec 64 → Prop} (hS : Safe m d X) {L : BitVec 64}
    (hb : nCh m ≠ 0 → Blk m d L (48 * nCh m)) {q : BitVec 64} (hx : X q) : ¬InRange L (48 * nCh m) q := fun hin => by
  by_cases h0 : nCh m = 0
  · rw [h0, Nat.mul_zero] at hin; unfold InRange at hin; omega
  · exact blk_out hS (hb h0) hx hin

/-- **273's facts through a change below `G`** that keeps the registry and the callee-saved registers. -/
theorem l273_keep (hpre : Pre K Kc F m) {d d' : MachineData} (h : L273 m d) {X : BitVec 64 → Prop}
    (hS : SafeLo m X) (hf : SameOutside d.dmem d'.dmem X) (hk : Kept d.dmem d'.dmem)
    (hlv : ∀ q, live d'.dmem q = live d.dmem q)
    (hr : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], d'.regs.get64 r = d.regs.get64 r) : L273 m d' := by
  have hL : word d'.dmem (fa m 312) = word d.dmem (fa m 312) := fwordLo hpre hS hf (by omega)
  have hp : ptrAt d'.dmem (fa m 928) = ptrAt d.dmem (fa m 928) := by
    unfold ptrAt; rw [fa_add]; exact fwordLo hpre hS hf (by omega)
  have hl : lBlks d'.dmem (word d.dmem (fa m 312)) (nCh m) = lBlks d.dmem (word d.dmem (fa m 312)) (nCh m) :=
    lBlks_keep (Nat.le_refl _) (l_nw h.mem.blk) hf fun q hx => l_out (safe_lo hS) h.mem.blk hx
  refine ⟨(hr _ (by simp)).trans h.rbx, (hr _ (by simp)).trans h.r12, (hr _ (by simp)).trans h.r13,
    (hr _ (by simp)).trans h.r14, (hr _ (by simp)).trans h.r15, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL]
    intro p hp'
    have ho : p.1 + 8 ≤ 1376 := by
      simp only [ws66, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only; omega)
    exact (fwordLo hpre hS hf ho).trans (h.mem.ws p hp')
  · unfold capAt; rw [fwordLo hpre hS hf (by omega)]; exact h.mem.cap
  · have := h.mem.len
    unfold lenAt at this ⊢
    rw [fa_add] at this ⊢
    rw [fwordLo hpre hS hf (by omega)]
    exact this
  · rw [hp]; exact fun h0 => blk_keep (h.mem.vblk h0) hk (hlv _)
  · rw [hp, hL, hl]; exact h.mem.vsep
  · rw [hf _ (fbyteLo hpre hS (by omega))]; exact h.mem.ne
  · rw [daFr_keep hf fun o ho => fbyteLo hpre hS (by omega)]; exact h.mem.da
  · rw [hL]; exact ls_keep (safe_lo hS) hf hk (fun q _ => hlv q) h.mem.ls h.mem.blk
  · rw [hL]; exact fun h0 => blk_keep (h.mem.blk h0) hk (hlv _)

/-- **To `reserve`'s call**: from `Body`, sortedness and `M174` at `st`, a walk writing `limR` with the header (`nX`,
`q`, 0) and the words at 48 and 80, the word at 32 the raw header's address; the block at `q` fresh and apart from the
lists when `nX ≠ 0`. -/
theorem toRes (hpre : Pre K Kc F m) {st : MachineState} {d : MachineData} (hB : Body K m st)
    (hs : ∀ i < nC m, sorted (childOf m i).xmss && sorted (childOf m i).sphincs) (hM : M174 m st.data.dmem)
    (hf : SameOutside st.data.dmem d.dmem (InLim m limR)) (hk : Kept st.data.dmem d.dmem)
    (hsp : rspOf d = R0 m + BitVec.ofNat 64 24) (hdf : d.df = st.data.df)
    (hdi : d.regs.get64 .rdi = fa m 928) (hsi : d.regs.get64 .rsi = BitVec.ofNat 64 (nRx m))
    (hbx : d.regs.get64 .rbx = BitVec.ofNat 64 (nRx m)) (h12 : d.regs.get64 .r12 = BitVec.ofNat 64 (daPick m))
    (h13 : d.regs.get64 .r13 = BitVec.ofNat 64 288230376151711743) (h14 : d.regs.get64 .r14 = fa m 928)
    (h15 : d.regs.get64 .r15 = ptrAt m.dmem (rxH m)) {q : BitVec 64}
    (w0 : word d.dmem (fa m 928) = BitVec.ofNat 64 (nRx m)) (w8 : word d.dmem (fa m 936) = q)
    (w16 : word d.dmem (fa m 944) = 0) (w32 : word d.dmem (fa m 32) = rxH m) (w48 : word d.dmem (fa m 48) = rsH m)
    (w80 : word d.dmem (fa m 80) = outOf m)
    (hq : nRx m ≠ 0 → Blk m st.data.dmem q (64 * nRx m))
    (hqs : nRx m ≠ 0 → Sep ((q, 64 * nRx m) :: (word st.data.dmem (fa m 312), 48 * nCh m) ::
      lBlks st.data.dmem (word st.data.dmem (fa m 312)) (nCh m))) : AtRes K m st d := by
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hn := nrx_lt hpre
  have hl : ∀ q, InLim m limR q → (R0 m).toNat + 24 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 984 :=
    fun q h => inLim_le (lo := 24) (hi := 984) (by decide) h
  have hS : Safe m st.data.dmem (InLim m limR) := fun q hx => by
    have := hl q hx
    refine .inl ⟨win_some hpre (by omega) (by omega), ?_⟩
    obtain ⟨p, hp, a, b⟩ := hx
    simp only [limR, List.mem_cons, List.not_mem_nil, or_false] at hp
    unfold OkW
    rcases hp with rfl | rfl | rfl | rfl <;> (dsimp only at a b; omega)
  have hlv : ∀ q, live d.dmem q = live st.data.dmem q :=
    live_eq hf fun i hi hx => win_reg hpre (by have := (hl _ hx).1; omega) (by have := (hl _ hx).2; omega) i hi rfl
  have M := m174_keep hpre hM hB.ko hS hf hk fun q _ => hlv q
  have hL : word d.dmem (fa m 312) = word st.data.dmem (fa m 312) := fword hpre hB.ko hS hf (by omega) (by omega)
  have hp : ptrAt d.dmem (fa m 928) = q := by unfold ptrAt; rw [fa_add]; exact w8
  have hlb : lBlks d.dmem (word st.data.dmem (fa m 312)) (nCh m) =
      lBlks st.data.dmem (word st.data.dmem (fa m 312)) (nCh m) :=
    lBlks_keep (Nat.le_refl _) (l_nw hM.blk) hf fun q hx => l_out hS hM.blk hx
  refine ⟨hB, hf, hk, hsp, hdf, hdi, hsi, hs, hbx, h12, h13, h14, h15, ?_, ?_, ?_, ?_, ?_, M.ne, M.da, M.ls, M.blk⟩
  · have hw : ∀ p ∈ ws174 m (word d.dmem (fa m 312)), word d.dmem (G m + BitVec.ofNat 64 p.1) = p.2 := M.ws
    intro p hp'
    simp only [List.mem_cons] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hp'
    · exact hw _ (by simp [ws174])
    · exact hw _ (by simp [ws174])
    · exact w32
    · exact w48
    · exact w80
    · exact hw _ (by simp [ws174])
    · exact hw _ (by simp [ws174])
    · exact hw p (by simp only [ws174, List.mem_cons]; exact .inr (.inr (.inr (.inr hp'))))
  · unfold capAt; rw [w0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · unfold lenAt; rw [fa_add, w16]; rfl
  · rw [hp]; exact fun h0 => blk_keep (hq h0) hk (hlv _)
  · rw [hp, hL, hlb]; exact hqs

omit [XHost] in
theorem cap_eq {st : MachineState} {d : MachineData} (hA : AtRes K m st d) : Reserve.capOf d = nRx m := by
  unfold Reserve.capOf; rw [show Reserve.selfOf d = fa m 928 from hA.rdi]; exact hA.inv.2.mem.cap

omit [XHost] in
theorem ptr_eq {st : MachineState} {d : MachineData} (hA : AtRes K m st d) :
    Reserve.ptrOf d = ptrAt d.dmem (fa m 928) := by
  unfold Reserve.ptrOf; rw [show Reserve.selfOf d = fa m 928 from hA.rdi]; rfl

/-- `reserve` does not grow: the capacity is `nX`, the length 0, `additional` `nX`. -/
theorem no_grow (hpre : Pre K Kc F m) {st : MachineState} {d : MachineData} (hA : AtRes K m st d) :
    ¬Reserve.grows d := by
  have hn := nrx_lt hpre
  have hlen : word d.dmem (fa m 928 + BitVec.ofNat 64 16) = 0#64 :=
    BitVec.eq_of_toNat_eq (by have := hA.inv.2.mem.len; unfold lenAt at this; rw [this]; rfl)
  unfold Reserve.grows Reserve.addOf
  rw [show Reserve.selfOf d = fa m 928 from hA.rdi, hlen, BitVec.sub_zero, show reg d .rsi = _ from hA.rsi]
  have := hA.inv.2.mem.cap
  unfold capAt at this
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- `reserve`'s precondition at the call. -/
theorem resPre (hc : Calls F Kc D) (hpre : Pre K Kc F m) {st : MachineState} {d : MachineData}
    (hA : AtRes K m st d) : Reserve.PreNN 1 64 d := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hkc := hc.kc
  have hal := hpre.al
  have hn := nrx_lt hpre
  have hk0 : Kept m.dmem d.dmem := hA.bd.ko.trans hA.k1
  have hself : Reserve.selfOf d = fa m 928 := hA.rdi
  have hsp : (rspOf d).toNat = (R0 m).toNat + 24 := by rw [hA.sp, toNat_add_ofNat _ _ (by omega)]
  have hW : (Reserve.W d).toNat = (R0 m).toNat + 24 - (stack + 216) := by
    unfold Reserve.W; rw [toNat_below (by rw [hsp]; omega), hsp]
  have h928 := fa_nat hpre (o := 928) (by omega)
  have hcap := cap_eq hA
  obtain ⟨wM, wN, wG⟩ := win_kept hpre hk0 (b := Reserve.W d) (n := stack + 224) (by rw [hW]; omega)
    (by rw [hW]; omega)
  obtain ⟨wM0, -, -⟩ := win_kept hpre (Kept.refl _) (b := Reserve.W d) (n := stack + 224) (by rw [hW]; omega)
    (by rw [hW]; omega)
  obtain ⟨sM, sN, sG⟩ := win_kept hpre hk0 (b := fa m 928) (n := 24) (by rw [h928]; omega) (by rw [h928]; omega)
  obtain ⟨sM0, -, -⟩ := win_kept hpre (Kept.refl _) (b := fa m 928) (n := 24) (by rw [h928]; omega)
    (by rw [h928]; omega)
  refine ⟨⟨by rw [hcap]; omega, by rw [hsp]; omega, by rw [hsp]; omega, wM, wN, wG, by rw [hself]; exact sM,
    by rw [hself]; exact sN, by rw [hself]; exact sG, by rw [hself]; unfold Apart; omega, fun h0 => ?_,
    hA.df.trans (hA.bd.df.trans hpre.df)⟩, fun h => absurd h (no_grow hpre hA)⟩
  rw [hcap] at h0 ⊢
  have hb := hA.inv.2.mem.vblk h0
  rw [ptr_eq hA, Nat.mul_comm]
  exact ⟨hb.nz, hb.live, hb.map, hb.nw, hb.ag, apart_fresh hb.fr wM0 hb.nw (by omega) (by omega),
    by rw [hself]; exact apart_fresh hb.fr sM0 hb.nw (by omega) (by omega)⟩

/-- **`reserve` returned** (273). -/
theorem after_reserve (hc : Calls F Kc D) (hpre : Pre K Kc F m) {st st1 : MachineState} {env : Env}
    (hA : AtRes K m st st1.data) (hpc : Stop.Ok env k st1 (.call X86.Code.F.Reserve.sym 273)) :
    Eventually stepX (At k K m 273 (IResX m)) st1 := by
  refine call_leaf hpc hc.rs1 (resPre hc hpre hA) fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hkc := hc.kc
  have hsp : (rspOf st1.data).toNat = (R0 m).toNat + 24 := by rw [hA.sp, toNat_add_ofNat _ _ (by omega)]
  have hW : (Reserve.W st1.data).toNat = (R0 m).toNat + 24 - (stack + 216) := by
    unfold Reserve.W; rw [toNat_below (by rw [hsp]; omega), hsp]
  obtain ⟨hsame, hfr⟩ := hq.1 (no_grow hpre hA)
  have hsv := hq.2.2
  have hS : SafeLo m (InRange (Reserve.W st1.data) (stack + 216)) := fun q h => by
    rw [inRange_iff (by rw [hW]; omega), hW] at h
    exact ⟨win_some hpre (by omega) (by omega), by omega⟩
  have hk2 : Kept st1.data.dmem st2.data.dmem := fun q hq' => by
    by_cases hb : InRange (Reserve.ptrOf st1.data) (Reserve.osz 64 st1.data) q
    · refine (hfr q fun hx => ?_).symm ▸ hq'
      have hs0 := (hS q hx).1
      unfold Reserve.osz at hb
      rw [cap_eq hA] at hb
      by_cases h0 : nRx m = 0
      · rw [ite_eq_left h0] at hb; unfold InRange at hb; omega
      · rw [ite_eq_right h0, ptr_eq hA, Nat.mul_comm] at hb
        rw [in_blk (P := fun q => m.dmem.get? q = none) (hA.inv.2.mem.vblk h0).fr hb] at hs0
        exact absurd hs0 (by decide)
    · exact hsv.2.1 q hb hq'
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hA.sp, BitVec.add_assoc, ← BitVec.ofNat_add, r0_g]
  have hB2 : Body K m st2 := body_lo hpre hA.bd (hA.f1.trans hfr) (fun q h => by
      rcases h with h | h
      · have := inLim_le (lo := 24) (hi := 984) (by decide) h; omega
      · rw [inRange_iff (by rw [hW]; omega), hW] at h; omega)
    (hA.k1.trans hk2) (hsv.2.2.trans hA.df) hsp2'
  refine ⟨hpc2, hB2, hA.inv.1, l273_keep hpre hA.inv.2 hS hfr hk2 (fun q => hsame q) fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact hsv.1 _ rfl

end

end X86.Pilot.NodeAggSortEnd
