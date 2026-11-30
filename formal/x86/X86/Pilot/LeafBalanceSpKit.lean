module

public import X86.Pilot.LeafBalanceSpDefs
public import X86.Pilot.LeafBalanceFree

/-!
# `prove_balance`: the spare buffers' loop, frame steps

`frameStep`: `RC` and the owned blocks through a walk writing frame bytes outside `RC`'s. `fw1_word`, `fw1_ag`: a
frame range missed by a walk's single write range. `skipF`: a turn whose buffer is long enough (the length written
or already right).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

/-- **`RC` and the owned blocks through a frame walk** missing `RC`'s words. -/
theorem frameStep (hK : 32 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V}
    {st st1 : MachineState} (hrc : RC C I K m al be point ls lam j r L chi st) {Z : List (BitVec 64 × Nat)}
    (hown : Own K m st.data.dmem (rcBlks st.data.dmem m ++ Z)) {lim : List (Nat × Nat × Nat)}
    (hlim : limOk lim = true) (hlR : limR lim = true) (hf1 : SameOutside st.data.dmem st1.data.dmem (FW m lim))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hrsp1 : rspOf st1.data = B m)
    (hrbp1 : reg st1.data .rbp = reg st.data .rbp) (hdf1 : st1.data.df = st.data.df) :
    RC C I K m al be point ls lam j r L chi st1 ∧ rcBlks st1.data.dmem m = rcBlks st.data.dmem m ∧
      Own K m st1.data.dmem (rcBlks st.data.dmem m ++ Z) ∧
      ∀ r ∈ rcBlks st.data.dmem m ++ Z, Ag st.data.dmem st1.data.dmem r.1 r.2 ∧
        (r.2 ≠ 0 → live st1.data.dmem r.1 = live st.data.dmem r.1) := by
  have hbd := hrc.bd
  have hX : ∀ q, FW m lim q → InRange (Stack K m).1 (Stack K m).2 q := fun q hq => fw_stack hpre hK hlim hq
  have hb1 : Body K m st1 := LeafBalanceStepKit.Body.stackOnly hpre hbd hX hf1 hk1 (fw_sv hpre hK hlim)
    (fw_fix hpre hK hlim) hrsp1 (hrbp1.trans hbd.rbp) (hdf1.trans hbd.df)
  have hpsA : ∀ q, PsBytes st.data.dmem (psR m) q → st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf1 q fun hx => (hbd.psS q hq).2.1 (hX q hx)
  have hl : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    live_eq hf1 fun i hi hx => LeafBalanceStepKit.stack_notBase hpre (hX _ hx) (inRange_add base_nw hi)
  have hh : ∀ q, InRange (at' (psR m) 232) 48 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hf1 q fun hx => LeafBalanceStepKit.stack_notPs hpre (hX q hx) (StackOpenPs.inR_shift hq (by decide))
  obtain ⟨hrc1, hrcE, hagL⟩ := RC.keep hpre hrc hb1 hown hf1 (fun q hq => .inl (hX q hq))
    (fun q hq => fw_rc hpre hK hlim hlR hq) (LiveK.of_eq hl) (StackOpenPs.psOf_congr hpsA)
  exact ⟨hrc1, hrcE, Own.keep hown (fun r hr => (hagL r hr).2) (fun r hr => (hagL r hr).1)
    (fun q hq => (ConstraintsProvePs.psBytes_congr hpsA q).mp hq)
    (fun q hq => (LeafBalanceStepKit.psCap_congr hh q).mp hq), hagL⟩

/-- A frame range a single write range misses agrees. -/
theorem fw1_ag (hK : 32 ≤ K) (hpre : Pre C I K m) {d d' : DataMem} {a b : Nat}
    (hf : SameOutside d d' (FW m [(0, a, b)])) {o n : Nat} (ho : o + n ≤ 2400)
    (hab : o + n + 32 ≤ a ∨ b ≤ o + 32) :
    Ag d d' (fa m o) n := fun q hq => hf q fun ⟨w, hw, a1, a2⟩ => by
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  rw [inF_iff hpre (by omega)] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  subst hw
  simp only [] at a1 a2
  omega

/-- A frame word a single write range misses is kept. -/
theorem fw1_word (hK : 32 ≤ K) (hpre : Pre C I K m) {d d' : DataMem} {a b : Nat}
    (hf : SameOutside d d' (FW m [(0, a, b)])) {o : Nat} (ho : o + 8 ≤ 2400) (hab : o + 40 ≤ a ∨ b ≤ o + 32) :
    word d' (fa m o) = word d (fa m o) := by
  have := (fw1_ag hK hpre hf (n := 8) ho hab).word (o := 0) (by decide)
  rwa [at_fa, Nat.add_zero] at this

omit [XHost] in
/-- Tree `t`'s rows: their length the header's, below `2^59`. -/
theorem rows_len {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat}
    {r : Option V} {L : LSt} {chi : List V} {st : MachineState} (hrc : RC C I K m al be point ls lam j r L chi st)
    {t : Nat} (ht : t < 3) : (L.rows.getD t []).length = lenAt st.data.dmem (fa m (400 + 48 * t)) ∧
      lenAt st.data.dmem (fa m (400 + 48 * t)) < 2 ^ 59 := by
  obtain ⟨hv, he, -⟩ := hrc.rows t ht
  have h1 := hv.le
  have h2 := hv.capOk
  have he' : vecE st.data.dmem (fa m (400 + 48 * t)) = L.rows.getD t [] := he
  refine ⟨by rw [← he']; simp [vecE, esAt], by omega⟩

omit [XHost] in
/-- The length a pass needs, at most `2^58 + 127`. -/
theorem spLen_lt {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat}
    {r : Option V} {L : LSt} {chi : List V} {st : MachineState} (hrc : RC C I K m al be point ls lam j r L chi st)
    {t : Nat} (ht : t < 3) : spLen L t < 2 ^ 58 + 128 := by
  have := spLen_le L t
  have := rows_len hrc ht
  omega

omit [XHost] [AllocModel] in
theorem t3_cases {t : Nat} (ht : t < 3) : t = 0 ∨ t = 1 ∨ t = 2 := by omega

/-- The frame ranges a turn's steps keep: all but the value cell (160), the closure (672) and tree `t`'s header. -/
def KeepF (m : MachineData) (t : Nat) (d d' : DataMem) : Prop :=
  ∀ o n, o + n ≤ 2368 → (o + n ≤ 160 ∨ (176 ≤ o ∧ o + n ≤ 544 + 24 * t) ∨
    (568 + 24 * t ≤ o ∧ o + n ≤ 672) ∨ 688 ≤ o) → Ag d d' (fa m o) n

/-- `KeepF` through a walk writing in tree `t`'s header alone. -/
theorem keepF_fw1 (hK : 32 ≤ K) (hpre : Pre C I K m) {d d' : DataMem} {t a b : Nat} (ht : t < 3)
    (hab : 576 + 24 * t ≤ a ∧ b ≤ 600 + 24 * t) (hf : SameOutside d d' (FW m [(0, a, b)])) : KeepF m t d d' :=
  fun _ _ h1 h2 => fw1_ag hK hpre hf (by omega) (by omega)

omit [XHost] in
/-- **The loop's words, `eq` and the other trees' buffers** through steps keeping `KeepF`. -/
theorem keepRest {point : List V} {j : Nat} {st st1 : MachineState}
    {t : Nat} (ht : t < 3) (hA : KeepF m t st.data.dmem st1.data.dmem) {Z : List (BitVec 64 × Nat)}
    (hagL : ∀ r ∈ Z, Ag st.data.dmem st1.data.dmem r.1 r.2 ∧
      (r.2 ≠ 0 → live st1.data.dmem r.1 = live st.data.dmem r.1))
    (hws : WordsAt st.data.dmem (B m) (spWs st.data.dmem m point j))
    (heq : EqAt st.data.dmem m (eqOf point j)) (hZ : eqBlks st.data.dmem m (eqOf point j) ⊆ Z)
    (hsp : ∀ t' < 3, t' ≠ t → VecAt st.data.dmem (fa m (544 + 24 * t')) 16)
    (hspZ : ∀ t' < 3, t' ≠ t → blkR st.data.dmem (fa m (544 + 24 * t')) 16 ∈ Z) :
    WordsAt st1.data.dmem (B m) (spWs st1.data.dmem m point j) ∧ EqAt st1.data.dmem m (eqOf point j) ∧
      eqBlks st1.data.dmem m (eqOf point j) = eqBlks st.data.dmem m (eqOf point j) ∧
      ∀ t' < 3, t' ≠ t → VecAt st1.data.dmem (fa m (544 + 24 * t')) 16 ∧
        lenAt st1.data.dmem (fa m (544 + 24 * t')) = lenAt st.data.dmem (fa m (544 + 24 * t')) ∧
        blkR st1.data.dmem (fa m (544 + 24 * t')) 16 = blkR st.data.dmem (fa m (544 + 24 * t')) 16 := by
  have kw : ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 160 ∨ (176 ≤ o ∧ o + 8 ≤ 544 + 24 * t) ∨
      (568 + 24 * t ≤ o ∧ o + 8 ≤ 672) ∨ 688 ≤ o) →
      word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
    fun o h1 h2 => by
      have := (hA o 8 h1 h2).word (o := 0) (by decide)
      rwa [at_fa, Nat.add_zero] at this
  have h384 : ptrAt st1.data.dmem (fa m 376) = ptrAt st.data.dmem (fa m 376) := by
    unfold ptrAt; rw [fa_add]; exact kw 384 (by decide) (by omega)
  have hE : EqAt st1.data.dmem m (eqOf point j) ∧
      eqBlks st1.data.dmem m (eqOf point j) = eqBlks st.data.dmem m (eqOf point j) := by
    revert heq hZ
    cases eqOf point j with
    | none =>
      intro heq _
      exact ⟨show word _ _ = _ from (kw 1816 (by decide) (by omega)).trans heq, rfl⟩
    | some e =>
      intro heq hZ
      obtain ⟨l1, l2, h1, h2, w⟩ := heq
      have m1 : blkR st.data.dmem (fa m 1816) 16 ∈ Z := hZ (by simp [eqBlks])
      have m2 : blkR st.data.dmem (fa m 1840) 16 ∈ Z := hZ (by simp [eqBlks])
      have v1 := vec16_keep l1 (hA _ _ (by decide) (by omega)) (hagL _ m1).1 (hagL _ m1).2
      have v2 := vec16_keep h1 (hA _ _ (by decide) (by omega)) (hagL _ m2).1 (hagL _ m2).2
      exact ⟨⟨v1.1, v1.2.1.trans l2, v2.1, v2.2.1.trans h2, (kw 1864 (by decide) (by omega)).trans w⟩,
        by simp only [eqBlks, v1.2.2.1, v2.2.2.1]⟩
  refine ⟨fun p hp => ?_, hE.1, hE.2, fun t' ht' hne => ?_⟩
  · simp only [spWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (kw 16 (by decide) (by omega)).trans (hws (16, _) (by simp [spWs]))
    · rw [h384]; exact (kw 56 (by decide) (by omega)).trans (hws (56, _) (by simp [spWs]))
    · exact (kw 632 (by decide) (by omega)).trans (hws (632, _) (by simp [spWs]))
    · exact (kw 640 (by decide) (by omega)).trans (hws (640, _) (by simp [spWs]))
  have hh : Ag st.data.dmem st1.data.dmem (fa m (544 + 24 * t')) 24 := hA _ _ (by omega) (by omega)
  have mZ := hspZ t' ht' hne
  have v := vec16_keep (hsp t' ht' hne) hh (hagL _ mZ).1 (hagL _ mZ).2
  refine ⟨v.1, ?_, v.2.2.1⟩
  unfold lenAt
  rw [show fa m (544 + 24 * t') + BitVec.ofNat 64 16 = at' (fa m (544 + 24 * t')) 16 from rfl,
    hh.word (o := 16) (by decide)]

/-- **A turn whose buffer is long enough**: its length the one needed, written or already so. -/
theorem skipF (hK : 32 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V} {t : Nat}
    {st st1 : MachineState} (h : P911 C I k K m al be point ls lam j r L chi t st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 592 + 24 * t, 600 + 24 * t)]))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hrsp1 : rspOf st1.data = B m)
    (hrbp1 : reg st1.data .rbp = reg st.data .rbp) (hdf1 : st1.data.df = st.data.df)
    (h13 : reg st1.data .r13 = BitVec.ofNat 64 (184 + 24 * t))
    (h12 : reg st1.data .r12 = BitVec.ofNat 64 (grps L (t + 1))) (h14 : reg st1.data .r14 = reg st.data .r14)
    (hle : spLen L t ≤ lenAt st.data.dmem (fa m (544 + 24 * t)))
    (hw : lenAt st1.data.dmem (fa m (544 + 24 * t)) = spLen L t) :
    SpF C I K m al be point ls lam j r L chi t st1 := by
  have ht := h.lt
  have hlim : limOk [(0, 592 + 24 * t, 600 + 24 * t)] = true := by
    rcases t3_cases ht with rfl | rfl | rfl <;> decide
  have hlR : limR [(0, 592 + 24 * t, 600 + 24 * t)] = true := by
    rcases t3_cases ht with rfl | rfl | rfl <;> decide
  obtain ⟨hrc1, hrcE, hown1, hagL⟩ := frameStep hK hpre h.rc
    (Z := spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j))
    (by simpa only [List.append_assoc] using h.own) hlim hlR hf1 hk1 hrsp1 hrbp1 hdf1
  have hmemS : ∀ t' < 3, blkR st.data.dmem (fa m (544 + 24 * t')) 16 ∈ rcBlks st.data.dmem m ++
      (spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j)) := fun t' ht' =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨t', List.mem_range.mpr ht', rfl⟩))
  obtain ⟨hws1, heq1, heqE, hsp1⟩ := keepRest ht (keepF_fw1 hK hpre ht ⟨by omega, by omega⟩ hf1) hagL
    h.ws h.eq (fun x hx => List.mem_append_right _ (List.mem_append_right _ hx))
    (fun t' ht' _ => (h.sp t' ht').1) (fun t' ht' _ => hmemS t' ht')
  have hv := (h.sp t ht).1
  have mT := hmemS t ht
  have hhd : Ag st.data.dmem st1.data.dmem (fa m (544 + 24 * t)) 16 := fw1_ag hK hpre hf1 (by omega) (by omega)
  have w0 : word st1.data.dmem (fa m (544 + 24 * t)) = word st.data.dmem (fa m (544 + 24 * t)) := by
    have := hhd.word (o := 0) (by decide); rwa [at_zero] at this
  have w8 : ptrAt st1.data.dmem (fa m (544 + 24 * t)) = ptrAt st.data.dmem (fa m (544 + 24 * t)) :=
    hhd.word (o := 8) (by decide)
  have hvt : VecAt st1.data.dmem (fa m (544 + 24 * t)) 16 := vecAt_move hv (by decide) w0 w8
    (by rw [hw]; exact hle)
    (fun h0 => (hagL _ mT).2 (by simp only [blkR, blkAt_eq]; exact Nat.mul_ne_zero h0 (by decide)))
    (by simpa only [blkR, blkAt_eq] using (hagL _ mT).1) (fun h0 => (hv.own h0).2.2.2.2.2)
  have hblkT : blkR st1.data.dmem (fa m (544 + 24 * t)) 16 = blkR st.data.dmem (fa m (544 + 24 * t)) 16 := by
    unfold blkR blkAt capAt; rw [w8, w0]
  have hspE : spBlks st1.data.dmem m = spBlks st.data.dmem m := List.map_congr_left fun t' ht' => by
    have ht' := List.mem_range.mp ht'
    by_cases he : t' = t
    · subst he; exact hblkT
    · exact (hsp1 t' ht' he).2.2
  refine ⟨hrc1, h13, h12, h14.trans h.r14, hws1, heq1, fun t' ht' => ?_, ?_⟩
  · by_cases he : t' = t
    · subst he; exact ⟨hvt, fun _ => hw⟩
    · refine ⟨(hsp1 t' ht' he).1, fun hle' => ?_⟩
      rw [(hsp1 t' ht' he).2.1]
      exact (h.sp t' ht').2 (by omega)
  · rw [hrcE, hspE, heqE]
    simpa only [List.append_assoc] using hown1

end

end

end X86.Pilot.LeafBalanceRound
