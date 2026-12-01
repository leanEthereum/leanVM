module

public import X86.Pilot.ADX3

/-!
# `aggregate_deferred_claims`'s exit: the frees

`XF j hs EX` (at directive `j`): what the frees keep, `hs` the vectors left to free, the result in its slot and its
blocks `EX` (the hints' and the challenges'). `xf_pre`, `xf_free`: `free` of the first vector's block; `xf_same`,
`xf_drop`: a walk that writes nothing, a vector dropped.
-/

namespace X86.Pilot.ADX

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh X86.Pilot.STHPush
open X86.Pilot.ADEntry X86.Pilot.ADWt

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The frees** at directive `j`. -/
structure XF (k K : Nat) (m : MachineData) (n j : Nat) (hs : List (BitVec 64)) (EX : List (BitVec 64 × Nat))
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  bd : Body K m st
  nonce : IsNonce (f1 (inOf m)) lamBits n
  rbp : st.data.regs.get64 .rbp = sv m
  r14 : st.data.regs.get64 .r14 = ptrAt st.data.dmem (fa m 128)
  ws : WordsAt st.data.dmem (G m) [(16, ptrAt st.data.dmem (fa m 104)), (32, ptrAt st.data.dmem (fa m 208))]
  hp : Heap K m st.data.dmem hs EX
  exn : ∀ r ∈ EX, r.2 ≠ 0 → NoWrap r.1 r.2
  hh : ∀ v ∈ hs, v = sv m ∨ ∃ o, v = fa m o ∧ 40 ≤ o ∧ o + 24 ≤ 1000
  out : OutAt st.data.dmem (outOf m) (nmB m) (nsB m) (run gS (inOf m) n)
  ob : hBlksOf st.data.dmem (outOf m) (hOut (nmB m) (nsB m) (run gS (inOf m) n)) ++
    [blkR st.data.dmem (outOf m + 24#64) 16] = EX

omit [XHostV] in
/-- The extra blocks' first part, apart. -/
theorem ex_sep {d : DataMem} {hs : List (BitVec 64)} {L L' : List (BitVec 64 × Nat)} (hH : Heap K m d hs (L ++ L')) :
    ADCallees.Sep L := by
  have h := hH.sep
  unfold ADCallees.Sep at h ⊢
  exact h.sublist (((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans
    (List.sublist_append_left _ _))

omit [XHostV] [AllocModel] in
theorem lim8 {q : BitVec 64} (h : InLim m [(0, 0, 8)] q) : (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 := by
  obtain ⟨p, hp, x, y⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  dsimp only at x y
  omega

/-- The slot's bytes as numbers, below the window or above the stack arguments. -/
theorem out_nat (hpre : Pre K Kc m) {i : Nat} (hi : i < 64) :
    (outOf m + BitVec.ofNat 64 i).toNat = (outOf m).toNat + i ∧ ((outOf m).toNat + 64 ≤ (W K m).toNat ∨
      (rspOf m).toNat + 8 ≤ (outOf m).toNat) := by
  obtain ⟨h1, -, h3, hw, -⟩ := geo hpre
  have hon := hpre.oNw
  unfold NoWrap at hon
  have a1 : Apart (outOf m) 64 (W K m) (stack + K + 8) := Sep.ap hpre.wSep (i := 0) (j := 1)
    (by decide) (by simp [wrL]) (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega)
  unfold Apart at a1
  exact ⟨toNat_add_ofNat _ _ (by omega), by omega⟩

/-- **`free`'s precondition** for the first vector's block. -/
theorem xf_pre (hpre : Pre K Kc m) {k n j : Nat} {v : BitVec 64} {hs : List (BitVec 64)}
    {EX : List (BitVec 64 × Nat)} {st st1 : MachineState} (hA : XF k K m n j (v :: hs) EX st)
    (hc0 : capAt st.data.dmem v ≠ 0)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)])) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R0 m)
    (hdi1 : reg st1.data .rdi = ptrAt st.data.dmem v) : FreePre st1.data := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hv := hA.hp.vec v List.mem_cons_self
  have eb : blkR st.data.dmem v 16 = (ptrAt st.data.dmem v, capAt st.data.dmem v * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hc0]
  obtain ⟨-, -, hM, hN, -, -⟩ := hv.own hc0
  have hH : Heap K m st.data.dmem hs (blkR st.data.dmem v 16 :: EX) := heap_mv (a := []) hA.hp
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 :=
    fun q h => by have := lim8 h; omega
  have hH1 := heap_lo hpre hH hf1 hlim (fun u hu j hj hx => by
    have := lim8 hx
    rcases hA.hh u (List.mem_cons_of_mem _ hu) with rfl | ⟨o, rfl, ho, ho'⟩
    · exact sv_win hpre (hlim _ hx) j hj rfl
    · rw [faI_nat hpre (by omega)] at this; omega) hk1
  refine free_pre hpre hH1 ((win_map hpre hA.bd.ko).of_kept hk1) (hdf1.trans (hA.bd.df.trans hpre.df)) hsp1 hdi1
    (by rw [eb]; dsimp only; omega) (by rw [eb]; exact hN) (by rw [eb]; exact hM.of_kept hk1)

/-- **After `free` of the first vector's block**: the frees at the return, that vector gone. -/
theorem xf_free (hpre : Pre K Kc m) {k n j j' : Nat} {v : BitVec 64} {hs : List (BitVec 64)}
    {EX : List (BitVec 64 × Nat)} {st st1 st2 : MachineState} (hA : XF k K m n j (v :: hs) EX st)
    (hc0 : capAt st.data.dmem v ≠ 0)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)])) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R0 m)
    (hdi1 : reg st1.data .rdi = ptrAt st.data.dmem v)
    (hcs1 : ∀ r, calleeSaved r = true → reg st1.data r = reg st.data r)
    (hpc2 : st2.pc = Host.addrOf (k + j')) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hq : FreePost st1.data st2.data) : XF k K m n j' hs EX st2 := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hv := hA.hp.vec v List.mem_cons_self
  have eb : blkR st.data.dmem v 16 = (ptrAt st.data.dmem v, capAt st.data.dmem v * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hc0]
  obtain ⟨-, -, -, hN, -, -⟩ := hv.own hc0
  have hx0 : (blkR st.data.dmem v 16).2 ≠ 0 := by rw [eb]; dsimp only; omega
  have hxn : NoWrap (blkR st.data.dmem v 16).1 (blkR st.data.dmem v 16).2 := by rw [eb]; exact hN
  have hH : Heap K m st.data.dmem hs (blkR st.data.dmem v 16 :: EX) := heap_mv (a := []) hA.hp
  have hl : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 40 :=
    fun q h => by have := lim8 h; omega
  obtain ⟨hB2, hH2, -, hexk, hfrk, hsv2, -⟩ := free_gen2 hpre hA.bd hH
    (fun u hu => hA.hh u (List.mem_cons_of_mem _ hu)) hA.exn hx0 hxn hf1 hl hk1 hdf1 hsp1 hdi1 hsp2 hq
  -- What `free` writes, uniformly in the null case.
  have hxl : live st.data.dmem (blkR st.data.dmem v 16).1 = some (blkR st.data.dmem v 16).2 :=
    hH.exLive _ List.mem_cons_self hx0
  have hfr : SameOutside st1.data.dmem st2.data.dmem (fun q => InRange (blkR st.data.dmem v 16).1
      (blkR st.data.dmem v 16).2 q ∨ InRange base size q ∨ InRange (win st1.data) stack q) := by
    by_cases hz : reg st1.data .rdi = 0
    · exact (hq.1 hz).2.1.mono fun q h => h.elim (fun h => h.elim) .inr
    · have hl1 : live st1.data.dmem (reg st1.data .rdi) = some (blkR st.data.dmem v 16).2 := by
        rw [hdi1, live_eq hf1 (fun i hi hx => win_reg hpre (by have := lim8 hx; omega)
          (by have := lim8 hx; omega) i hi rfl)]
        exact hxl
      have := (hq.2 _ hl1 hz).2.2.2.1
      rw [hdi1] at this
      exact this
  have hW : (win st1.data).toNat = (R0 m).toNat - stack := by unfold win; rw [hsp1, toNat_below (by omega)]
  -- The slot kept.
  have hko : KB st.data.dmem st2.data.dmem (outOf m) 64 := fun i hi => by
    obtain ⟨e, ho⟩ := out_nat hpre hi
    have hxo := ex_fix hH List.mem_cons_self (r := (outOf m, 64)) (by simp [fixL]) hx0 (by simp)
    have hob : size ≠ 0 → Apart (outOf m) 64 base size := fun h0 => Sep.ap hpre.wSep (i := 0) (j := 5)
      (by decide) (by simp [wrL]) (by simp [wrL]) h0
    rw [hfr _ fun h => ?_]
    · exact hf1 _ fun hx => by have := lim8 hx; omega
    rcases h with h | h | h
    · exact not_inRange_of_apart hxo.symm hpre.oNw hxn hi h
    · have h0 : size ≠ 0 := fun e => by unfold InRange at h; rw [e] at h; omega
      exact not_inRange_of_apart (hob h0) hpre.oNw AllocModel.base_nw hi h
    · rw [inRange_iff (by omega), hW, e] at h; omega
  -- The frame kept.
  have hwd : ∀ o, o + 8 ≤ 1000 → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho =>
    word_congr fun j hj => by
      have e := faI_nat hpre (o := o) (i := j) (by omega)
      rw [hfrk _ (by omega_only [e, hr, h4, ho]) (by omega_only [e, hr, h4, ho, hj])]
      exact hf1 _ fun hx => by have := lim8 hx; omega_only [this, e, hr, h4, ho, hj]
  have hpt : ∀ o, o + 16 ≤ 1000 → ptrAt st2.data.dmem (fa m o) = ptrAt st.data.dmem (fa m o) := fun o ho => by
    unfold ptrAt; rw [fa_off]; exact hwd (o + 8) (by omega)
  have hsep := ex_sep (L' := [blkR st.data.dmem (outOf m + 24#64) 16]) (by rw [hA.ob]; exact hA.hp)
  have hmem : ∀ r ∈ hBlksOf st.data.dmem (outOf m) (hOut (nmB m) (nsB m) (run gS (inOf m) n)) ++
      [blkR st.data.dmem (outOf m + 24#64) 16], BK st.data.dmem st2.data.dmem r := fun r hr h0 => by
    rw [hA.ob] at hr
    exact ⟨fun i hi => hexk r hr i hi, by rw [hH2.exLive r hr h0, hA.hp.exLive r hr h0]⟩
  obtain ⟨ho1, ho2, ho3⟩ := out_keep hA.out hsep hko (fun r hr => hmem r (List.mem_append_left _ hr))
    (hmem _ (List.mem_append_right _ List.mem_cons_self))
  refine ⟨hpc2, hB2, hA.nonce, ?_, ?_, ?_, hH2, hA.exn, fun u hu => hA.hh u (List.mem_cons_of_mem _ hu), ho1,
    by rw [ho2, ho3]; exact hA.ob⟩
  · exact (hsv2 .rbp rfl).trans ((hcs1 .rbp rfl).trans hA.rbp)
  · rw [hpt 128 (by decide)]; exact (hsv2 .r14 rfl).trans ((hcs1 .r14 rfl).trans hA.r14)
  · rw [hpt 104 (by decide), hpt 208 (by decide)]
    intro p hp
    rw [← hA.ws p hp]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hwd 16 (by decide)
    · exact hwd 32 (by decide)

/-- **A walk that writes nothing.** -/
theorem xf_same (hpre : Pre K Kc m) {k n j j' : Nat} {hs : List (BitVec 64)} {EX : List (BitVec 64 × Nat)}
    {st st1 : MachineState} (hA : XF k K m n j hs EX st) (hd : st1.data.dmem = st.data.dmem)
    (hdf : st1.data.df = st.data.df) (hsp : rspOf st1.data = G m) (hbp : reg st1.data .rbp = reg st.data .rbp)
    (h14 : reg st1.data .r14 = reg st.data .r14) (hpc : st1.pc = Host.addrOf (k + j')) : XF k K m n j' hs EX st1 := by
  have hB : Body K m st1 := body_lo (pc := st1.pc) hpre hA.bd (X := fun _ => False) (fun q _ => by rw [hd])
    (fun _ h => h.elim) (by rw [hd]; exact Kept.refl _) hdf hsp
  refine ⟨hpc, hB, hA.nonce, hbp.trans hA.rbp, ?_, ?_, ?_, hA.exn, hA.hh, ?_, ?_⟩ <;> rw [hd]
  · exact h14.trans hA.r14
  · exact hA.ws
  · exact hA.hp
  · exact hA.out
  · exact hA.ob

/-- **A vector dropped**, its block left. -/
theorem xf_drop {k n j : Nat} {v : BitVec 64} {hs : List (BitVec 64)} {EX : List (BitVec 64 × Nat)}
    {st : MachineState} (hA : XF k K m n j (v :: hs) EX st) : XF k K m n j hs EX st :=
  ⟨hA.pc, hA.bd, hA.nonce, hA.rbp, hA.r14, hA.ws, heap_drop hA.hp, hA.exn,
    fun u hu => hA.hh u (List.mem_cons_of_mem _ hu), hA.out, hA.ob⟩

end

end

end X86.Pilot.ADX
