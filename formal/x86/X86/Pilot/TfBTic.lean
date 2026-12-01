module

public import X86.Pilot.TfBTail

/-!
# `transform_block`: path A's call to `transform_in_cache`

From walk `w22`'s call leaf (the entry's environment `E0`): `transform_in_cache`'s contract on the whole block, to
`At33` (`tic33`). Its block is `tic` of the entry's words under the entry's twiddles (`tic_tw`, `twv_congr`).
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LeafHash X86.Code.F.Transform_block_d4d1c2fa

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **`transform_in_cache`'s call**, to 33. -/
theorem tic33 {k : Nat} (htic : Spec (Labels.label ticL) TransformCache.Pre TransformCache.Post)
    {m : MachineData} (hpre : Pre m) {st1 : MachineState} (hm1 : Match (E0 k m) w22.S2 st1.data)
    (hpc1 : Stop.Ok (E0 k m) k st1 (.call ticL 33)) : Eventually (stepX) (At33 k m) st1 := by
  have g := hpre.geo
  have gs := g.sp
  have gb := g.b
  have gw := g.w
  have gws := g.ws
  have gt := g.top
  obtain ⟨rM, rN, rG, rB, rO⟩ := hpre.win (b := Bm m) (k := 216) (by omega) (by unfold wN; omega)
  have hwf : (E0 k m).WF := Env.wf_of ⟨⟨rM, rN⟩, trivial⟩ (List.pairwise_singleton _ _)
  ok_split w22_c with c1 c2 c3 c4 c5 c9 c6 c7 c8 c10 c11 c12 c13 m104 m128 m136 m144 m152 m160 m168 m176 cw cr
  have hld : ∀ o, o + 8 ≤ 216 → (Sym.load 0 o 8).eval (E0 k m) = X86.word m.dmem (Bm m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl rM ho
  have hW1 : ∀ o, o + 8 ≤ 216 → X86.word st1.data.dmem (Bm m + BitVec.ofNat 64 o) =
      (loadSym w22.S2.mem 0 o 8).eval (E0 k m) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 216) (by rw [cr]; rfl) rfl ho
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hb32 : (Bm m + BitVec.ofNat 64 32).toNat = (rspOf m).toNat - 144 := by
    rw [bm_sub m 32 (by omega) (by omega), toNat_below (by omega)]
  have hf1' : SameOutside m.dmem st1.data.dmem (InRange (Bm m + BitVec.ofNat 64 32) 144) :=
    hm1.sameOutside_range hwf cw (r := 0) (sz := 216) (lo := 32) (hi := 176) rfl (rN.mono (by omega)) (by decide)
  have hf1 : SameOutside m.dmem st1.data.dmem (Fr m) := hf1'.mono fun _ h => fr32 hpre h
  have hdi : st1.data.regs.get64 .rdi = selfOf m := hm1.regs _ _ c3
  have hsi : st1.data.regs.get64 .rsi = blkOf m := hm1.regs _ _ c1
  have hdx : st1.data.regs.get64 .rdx = m.regs.get64 .rdx := hm1.regs _ _ c2
  have hcx : st1.data.regs.get64 .rcx = m.regs.get64 .r9 := hm1.regs _ _ c4
  have h8 : st1.data.regs.get64 .r8 = X86.word m.dmem (rspOf m + 8#64) :=
    (hm1.regs _ _ c5).trans ((hld 184 (by omega)).trans (by rw [bm_add m 8 184 rfl]))
  have h9 : st1.data.regs.get64 .r9 = idxOf m :=
    (hm1.regs _ _ c9).trans ((hld 192 (by omega)).trans (by rw [bm_add m 16 192 rfl]; rfl))
  have hsp1 : rspOf st1.data = Bm m + BitVec.ofNat 64 32 := (hm1.regs _ _ c6).trans (eval_ptr rfl 32)
  have hsp : rspOf st1.data = rspOf m - 144#64 := hsp1.trans (bm_sub m 32 (by omega) (by omega))
  have hpreT := ticPre hpre hf1 hk1 hdi hsi hdx hcx h8 hsp
  refine call_leaf (env := E0 k m) (k := k) (i := 33) hpc1 htic hpreT fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hT, hX, hsv⟩ := hq
  have hlen : TransformCache.lenOf st1.data = lenOf m := by unfold TransformCache.lenOf lenOf; rw [hdx]
  have hnn : TransformCache.nnOf st1.data = nnOf m := by unfold TransformCache.nnOf nnOf; rw [hcx]
  have hr : TransformCache.rOf st1.data = rOf m := by unfold TransformCache.rOf rOf; rw [hlen, hnn]
  have hF : (TransformCache.F st1.data).toNat = (rspOf m).toNat - 144 - (80 * rOf m + 88) := by
    unfold TransformCache.F; rw [hr, toNat_below (by rw [hsp1, hb32]; omega), hsp1, hb32]
  have hFn : NoWrap (TransformCache.F st1.data) (80 * rOf m + 88) := by unfold NoWrap; omega
  have hXm : ∀ q, TransformCache.Xm st1.data q → InRange (blkOf m) (8 * lenOf m) q ∨
      InRange (TransformCache.F st1.data) (80 * rOf m + 88) q := fun q h => by
    unfold TransformCache.Xm TransformCache.blkOf at h; rw [hsi, hlen, hr] at h; exact h
  have hf2 : SameOutside m.dmem st2.data.dmem (Fr m) := (hf1.trans hX).mono fun q h => h.elim id fun h => by
    rcases hXm q h with h | h
    · exact .inl h
    · exact .inr (.inr (.inl (inR_sub (hpre.wNw.mono (by unfold wN; omega)) hFn (by omega) (by omega) h)))
  have hkeep : ∀ o, 32 ≤ o → o + 8 ≤ 216 → X86.word st2.data.dmem (Bm m + BitVec.ofNat 64 o) =
      X86.word st1.data.dmem (Bm m + BitVec.ofNat 64 o) := fun o h1 h2 => hX.word fun i hi h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases hXm _ h with h | h
    · exact not_inRange_of_apart rB rN hpre.bNw (by omega) h
    · rw [inRange_iff hFn, toNat_add_ofNat _ _ (by omega)] at h
      omega
  have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q := fun q hq => hsv.1 q hq
  have hwp : ∀ (q : Reg64) (o : Nat) (s : Sym), 128 ≤ o → o + 8 ≤ 176 → loadSym w22.S2.mem 0 o 8 = s →
      X86.word st2.data.dmem (Bm m + BitVec.ofNat 64 o) = s.eval (E0 k m) := fun q o s h1 h2 hs => by
    rw [hkeep o (by omega) (by omega), hW1 o (by omega), hs]
  have hregB : ∀ i < size, ¬InRange (Bm m + BitVec.ofNat 64 32) 144 (base + BitVec.ofNat 64 i) := fun i hi h => by
    have hb := base_nw
    unfold NoWrap at hb
    rw [inRange_iff (by omega), toNat_add_ofNat base i (by omega), hb32] at h
    unfold Apart at rG
    omega
  have hFG : Apart (TransformCache.F st1.data) (80 * rOf m + 88) base size :=
    SpecExtend.apart_in hpre.wG (by omega) (by unfold wN; omega)
  refine .done _ ⟨hpc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p hp => ?_, ?_, hf2, hk1.trans hsv.2.1, hsv.2.2.trans hm1.df,
    fun i hi => ?_, fun i hi => ?_⟩
  · rw [hsp2, hsp1, BitVec.add_assoc]; rfl
  · rw [hcs _ rfl, hm1.regs _ _ c10, hld 200 (by omega), bm_add m 24 200 rfl]; rfl
  · rw [hcs _ rfl]; exact hm1.regs _ _ c12
  · rw [hcs _ rfl]; exact hm1.regs _ _ c11
  · rw [hcs _ rfl]; exact hm1.regs _ _ c7
  · rw [hcs _ rfl]; exact hm1.regs _ _ c8
  · rw [hkeep 104 (by omega) (by omega), hW1 104 (by omega), m104, hld 208 (by omega), bm_add m 32 208 rfl]; rfl
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hwp .rbx 128 _ (by omega) (by omega) m128
    · exact hwp .r12 136 _ (by omega) (by omega) m136
    · exact hwp .r13 144 _ (by omega) (by omega) m144
    · exact hwp .r14 152 _ (by omega) (by omega) m152
    · exact hwp .r15 160 _ (by omega) (by omega) m160
    · exact hwp .rbp 168 _ (by omega) (by omega) m168
  · rw [hkeep 176 (by omega) (by omega), hW1 176 (by omega), m176, hld 176 (by omega), bm_add m 0 176 rfl,
      BitVec.add_zero]
  · refine (hX _ fun h => ?_).trans (hf1' _ (hregB i hi))
    rcases hXm _ h with h | h
    · exact not_inRange_of_apart hpre.bG.symm base_nw hpre.bNw hi h
    · exact not_inRange_of_apart hFG.symm base_nw hFn hi h
  · have e := hT i (by rw [hlen]; exact hi)
    have hbk : ∀ t, TransformCache.blkAt st1.data t = blkAt m t := fun t => by
      unfold TransformCache.blkAt TransformCache.blkOf blkAt; rw [hsi]
    rw [hbk] at e
    rw [e]
    unfold TransformCache.T T
    have hly : TransformCache.layOf st1.data = layOf m := by unfold TransformCache.layOf layOf; rw [h8]
    have hid : TransformCache.idxOf st1.data = idxOf m := h9
    rw [hnn, hr, hly, hid]
    rw [TransformCache.tic_tw _ (tw m) (nnOf m) (rOf m) (layOf m) (fun j hj x => ?_)]
    · refine TransformCache.tic_congr _ _ _ _ _ _ _ (fun t ht => ?_) i (by rw [← hpre.shape]; exact hi)
      rw [hbk]
      refine hf1'.word fun j hj h => ?_
      have hbn := hpre.bNw
      unfold blkAt at h
      have hsh0 := hpre.shape
      unfold NoWrap at hbn
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega),
        toNat_add_ofNat (blkOf m) (8 * t + j) (by omega), hb32] at h
      unfold Apart at rB
      omega
    · unfold TransformCache.tw tw TransformCache.selfOf
      rw [hdi]
      exact TransformCache.twv_congr hf1 (fun i hi => hpre.self.notFr hpre hi)
        (fun i hi => (hpre.rows j hj).notFr hpre hi) x

end

end

end X86.Pilot.TfB
