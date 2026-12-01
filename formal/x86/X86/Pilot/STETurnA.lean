module

public import X86.Pilot.STESteps

/-!
# `Hints::extend`: a turn up to `Hints::stream`'s return

`turnA`: from the loop head, `w15` reads `other`'s entry `t`'s name and calls `Hints::stream`; `A20` is the point
after it returns: `AH` (`self` holds `hApp H name []`, RAX its stream `i`'s header).
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Model X86.Pilot.STHPush X86.Pilot.STKAt X86.Code.F.Extend_1a6ad599

@[expose] public section

def stL : Label := "_RNvMNtCs8qCRhfCNfKk_11aggregation5hintsNtB2_5Hints6stream"

variable [AllocModel] (K : Nat) (o : BitVec 64) (hs os : List Strm)

/-- **Back from turn `t`'s `Hints::stream`.** -/
structure A20 [XHostV] (k : Nat) (m : MachineData) (t i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 20)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbx : st.data.regs.get64 .rbx = opOf m
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (48 * t)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (48 * os.length)
  rax : st.data.regs.get64 .rax = sA st.data.dmem (selfOf m) i
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  ah : AH K o hs os m t i st.data.dmem

variable {K o hs os}

omit [AllocModel] in
theorem ws_bound {m : MachineData} {p : Nat × BitVec 64} (hp : p ∈ ws m) : 8 ≤ p.1 ∧ p.1 + 8 ≤ 72 := by
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> exact ⟨by omega, by omega⟩

omit [AllocModel] in
theorem fw_nat {B : BitVec 64} {o j : Nat} (hB : NoWrap B 72) (h : o + j < 72) :
    (B + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = B.toNat + o + j := by
  unfold NoWrap at hB
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]

omit [AllocModel] in
/-- The frame's words through a step that misses the frame from offset 8. -/
theorem words_keep {m : MachineData} {d d' : DataMem} {Y : BitVec 64 → Prop} (hN : NoWrap (B m) 72)
    (h : WordsAt d (B m) (ws m)) (hf : SameOutside d d' Y)
    (hY : ∀ q, (B m).toNat + 8 ≤ q.toNat → q.toNat < (B m).toNat + 72 → ¬Y q) : WordsAt d' (B m) (ws m) :=
  h.keep hf fun p hp j hj => by
    obtain ⟨o1, o2⟩ := ws_bound hp
    have e := fw_nat hN (o := p.1) (j := j) (by omega)
    exact hY _ (by omega) (by omega)

variable [XHostV]

/-- **A turn up to `Hints::stream`'s return.** -/
theorem turnA (hsz : 0 < size) (hK : 344 ≤ K) {k : Nat} (hp' : Placed code k)
    (hstr : Spec (Labels.label stL) STStream.Pre STStream.Post) {m : MachineData} (hp : Pre K o hs os m) {t : Nat}
    {st : MachineState} (hI : Inv K o hs os k m t st) :
    Eventually stepX (fun st' => ∃ i, A20 K o hs os k m t i st') st := by
  obtain ⟨g1, g2, g3, g4⟩ := geoW hK hp
  have hx := hI.hx
  have ht : t < (oAt os t).length := by rw [oAt_length]; exact hI.lt
  have F := hp.far hsz
  have mF := frame_ok hK hp hx
  have hB : (B m).toNat = (rspOf m).toNat - 64 := g4
  obtain ⟨-, -, hleO, hbO, mO, nO, gO, eZ⟩ := hgeo hx.oth ht
  have eE := (hEnt_nat hx.oth ht).1
  obtain ⟨mE, nE⟩ := sub_ok (b := hEnt st.data.dmem o t) (n := 24) mO nO (by omega) (by omega)
  have pO : ptrAt st.data.dmem o = opOf m := (hdr_at (x := o) (x' := o) hx.oh (Nat.le_refl _)).2.1.trans hp.op
  obtain ⟨-, -, -, -, h5⟩ := sepx hx.sep
  have oW := (h5 _ (List.mem_append_right _ mem_blk0)).2.2
  rw [hbO] at oW
  have oW' := oW (by dsimp only; omega) (by omega)
  unfold Apart at oW'
  dsimp only at oW'
  have aFE : (B m).toNat + 72 ≤ (hEnt st.data.dmem o t).toNat ∨
      (hEnt st.data.dmem o t).toNat + 24 ≤ (B m).toNat := by omega
  let E := Env.ofMachine st.data [(B m, 72), (hEnt st.data.dmem o t, 24)] (fun _ => 0)
    (Host.addrOf (k + 20)).toBitVec
  have hwf : E.WF := by env_with [mF, ⟨mE, nE⟩] [aFE]
  have hal : st.data.regs.get64 .rbx + st.data.regs.get64 .r14 = hEnt st.data.dmem o t := by
    rw [hI.rbx, hI.r14, ← pO]
    rfl
  have hm : Match E S15 st.data := by match_with using [S15] [hI.rsp, hal] []
  ok_split w15_ok with c0 kp dx si di sp ra ww rg
  walk_open hp' w15 hwf hI.pc hm [] [] as st1 hm1 hc1 hpc1
  have hF8 : NoWrap (B m) 8 := mF.2.mono (by decide)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) :=
    (frR hm1 hwf ww (r := 0) rfl rfl).mono fun q ⟨p, hp1, h1, h2⟩ => by
      rw [inRange_iff hF8]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp1
      subst hp1
      dsimp only at h1 h2
      omega
  have hfW : SameOutside st.data.dmem st1.data.dmem (InRange (W K m) (stack + K)) := hf1.mono fun q h => by
    rw [inRange_iff hF8] at h
    exact frame_win hK hp (lo := 0) (hi := 8) (by decide) (by omega) (by omega)
  have hk1 := hm1.kept hwf
  have hx1 := hsx_win hsz hp hx hfW hk1
  have mF1 := frame_ok hK hp hx1
  -- `other`'s entry `t` misses the call slot
  have eK : ∀ u < 24, st1.data.dmem.get? (hEnt st.data.dmem o t + BitVec.ofNat 64 u) =
      st.data.dmem.get? (hEnt st.data.dmem o t + BitVec.ofNat 64 u) := fun u hu => hf1 _ fun h => by
    rw [inRange_iff hF8, toNat_add_ofNat _ _ (by unfold NoWrap at nE; omega)] at h
    omega
  have pO1 : ptrAt st1.data.dmem o = ptrAt st.data.dmem o :=
    ((hdr_at (x := o) (x' := o) hx1.oh (Nat.le_refl _)).2.1).trans
      ((hdr_at (x := o) (x' := o) hx.oh (Nat.le_refl _)).2.1).symm
  have hE1 : hEnt st1.data.dmem o t = hEnt st.data.dmem o t := by unfold hEnt; rw [pO1]
  obtain ⟨-, pE, lE⟩ := hdr_at (x := hEnt st.data.dmem o t) (x' := hEnt st.data.dmem o t) eK (Nat.le_refl _)
  have hsp1 : rspOf st1.data = R 64 m := by
    rw [show rspOf st1.data = _ from reg_of hm1 sp]
    exact ptr0 rfl
  have hdi1 : reg st1.data .rdi = selfOf m := (reg_of hm1 di).trans
    ((load_eq (r := 0) (off := 8) rfl mF.1 (by decide)).trans (hI.words (8, selfOf m) (by simp [ws])))
  have hsi1 : reg st1.data .rsi = ptrAt st1.data.dmem (hEnt st1.data.dmem o t) := by
    rw [hE1, pE]
    exact (reg_of hm1 si).trans (load_eq (r := 1) (off := 8) rfl mE (by decide))
  have hdx1 : (reg st1.data .rdx).toNat = lenAt st1.data.dmem (hEnt st1.data.dmem o t) := by
    rw [hE1, lE]
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [reg_of hm1 dx]
    exact congrArg BitVec.toNat (load_eq (r := 1) (off := 16) rfl mE (by decide))
  have hA : AtS K o hs os m (hExt hs (os.take t)) (oAt os t) t st1.data :=
    ⟨hsp1, hdi1, hsi1, hdx1, hm1.df.trans hI.df, hx1, ht⟩
  have hl : (hExt hs (os.take t)).length < 2 ^ 32 := by
    have := hExt_len hs (os.take t)
    have := hp.fit.1
    simp only [List.length_take] at *
    omega
  have hn := oAt_names (t := t) fun s hs' => hp.fit.2.1 s (List.mem_append_right _ hs')
  refine call_leaf hpc1 hstr (sc_of hsz hK hp hA hl hn).pre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨i, hrax, hah, hso⟩ := ah_of hsz hK hp hA hq
  have W1 := words_keep mF.2 hI.words hf1 fun q h1 h2 h => by rw [inRange_iff hF8] at h; omega
  have hW1 : (STStream.W st1.data).toNat = (rspOf m).toNat - 64 - (stack + 280) := by
    show (rspOf st1.data - BitVec.ofNat 64 (stack + 280)).toNat = _
    rw [hsp1, toNat_below (by omega), g4]
  obtain ⟨-, -, -, -, h6⟩ := sepx hx1.sep
  have W2 := words_keep mF.2 W1 hso fun q h1 h2 h => by
    have hq : (W K m).toNat ≤ q.toNat ∧ q.toNat < (W K m).toNat + (stack + K + 8) := by
      unfold B at h1 h2
      omega
    have qW : InRange (W K m) (stack + K + 8) q := by rw [inRange_iff hp.stk.wNw]; omega
    rcases h with h | h | h | h | h
    · exact not_both hp.hMap.2 hp.stk.wNw F.sW h qW
    · obtain ⟨r, hr, hin⟩ := h
      have h0 : r.2 ≠ 0 := by unfold InRange at hin; omega
      obtain ⟨b1, b2, -, -⟩ := hsx_bk hx1 (List.mem_append_left _ hr)
      exact not_both (b1 h0).2.1 hp.stk.wNw (b2 h0 (by omega)) hin qW
    · exact not_both base_nw hp.stk.wNw hp.stk.wG.symm h qW
    · rw [inRange_iff (by omega_only [hW1, g2, g3, hK])] at h
      unfold B at h1
      omega_only [h, h1, hW1, g4, g2, hK]
    · have := mF1.1 (q.toNat - (B m).toNat) (by omega)
      rw [show B m + BitVec.ofNat 64 (q.toNat - (B m).toNat) = q from by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by have := mF.2; unfold NoWrap at this; omega)]
        omega, h] at this
      exact absurd this (by decide)
  have k1 : ∀ q, calleeSaved q = true → q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] := fun q hq => calleeSaved_mem hq
  exact ⟨i, hpc2, by rw [hsp2, hsp1]; rfl, (hq.1.1 .rbx rfl).trans ((reg_all hm1 w15_ks (by simp)).trans hI.rbx),
    (hq.1.1 .r14 rfl).trans ((reg_all hm1 w15_ks (by simp)).trans hI.r14),
    (hq.1.1 .rbp rfl).trans ((reg_all hm1 w15_ks (by simp)).trans hI.rbp), hrax, W2,
    hq.1.2.2.trans (hm1.df.trans hI.df), hah⟩

end

end X86.Pilot.STE
