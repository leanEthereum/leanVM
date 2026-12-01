module

public import X86.Pilot.ADLow5

/-!
# `aggregate_deferred_claims`'s low weights: after `axpy` (`A302`, `ax_after`)

From `A286` through writes in the return slot and frame word 0, `axpy`'s block of the low weights (claim `i`'s 1024
elements at `y`) and the stack below the call: `A302`, the low weights of claims `≤ i`.
-/

namespace X86.Pilot.ADLow

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind
open X86.Pilot.SampleVecModel

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **After `axpy`** (302) at claim `i`: RBX the table's block, frame word 0 one block less, the low weights of claims
`≤ i`. -/
structure A302 (k K : Nat) (m : MachineData) (n i : Nat) (P : BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 302)
  bd : Body K m st
  lt : i < nc m
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (40 * i)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (1024 * i)
  r15 : st.data.regs.get64 .r15 = P.1 + BitVec.ofNat 64 (16 * i)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (16 * (nc m - i))
  rbx : st.data.regs.get64 .rbx = ptrAt st.data.dmem (fa m 256)
  ws : WordsAt st.data.dmem (G m) ((0, BitVec.ofNat 64 (1024 * nc m + 1024 - 1024 * (i + 1))) ::
    (8, ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i)) :: wsR m P)
  fs : FsAt m st.data.dmem (gl (inOf m) n).1
  pw : nc m ≤ P.2 ∧ ∀ t < nc m,
    word128 st.data.dmem (P.1 + BitVec.ofNat 64 (16 * t)) = FieldPowers.powF gS (gl (inOf m) n).2 t
  hp : Heap K m st.data.dmem (hs3 m) [blkR st.data.dmem (fa m 256) 16, (P.1, 16 * P.2)]
  pnw : NoWrap P.1 (16 * P.2)
  pmap : Mapped st.data.dmem P.1 (16 * P.2)
  ms : vecV st.data.dmem (fa m 232) = [ofW (BitVec.ofNat 64 n)]
  cs : vecV st.data.dmem (fa m 56) = []
  lw : vecV st.data.dmem (fa m 104) = lowWTo gS (inOf m) (gl (inOf m) n).2 (i + 1)
  sm : SumsAt m st.data.dmem
  ev : VecAt st.data.dmem (fa m 256) 16
  ec : capAt st.data.dmem (fa m 256) ≠ 0

omit [XHostV] [AllocModel] in
theorem lowWTo_len (g : V) (I : In) (lam : V) (i : Nat) : (lowWTo g I lam i).length = I.sums.length := by
  simp [lowWTo]

theorem lw_len (hpre : Pre K Kc m) {d : DataMem} {lam : V} {i : Nat}
    (h : vecV d (fa m 104) = lowWTo gS (inOf m) lam i) : lenAt d (fa m 104) = 1024 * nc m := by
  have := congrArg List.length h
  rw [vecV_len, lowWTo_len, inOf_sums, vecV_len, hpre.s1024] at this
  exact this

/-- The low weights' block at a cut: `1024 nc` elements in a block outside the window and the stack arguments, not
data memory at the entry, not the registry's. -/
theorem lw_blk (hpre : Pre K Kc m) {d : DataMem} {ex : List (BitVec 64 × Nat)} (hH : Heap K m d (hs3 m) ex)
    (hsm : SumsAt m d) (hl : lenAt d (fa m 104) = 1024 * nc m) (hn : 0 < nc m) :
    Mapped d (ptrAt d (fa m 104)) (16384 * nc m) ∧ NoWrap (ptrAt d (fa m 104)) (16384 * nc m) ∧
      Apart (ptrAt d (fa m 104)) (16384 * nc m) base size ∧
      ((ptrAt d (fa m 104)).toNat + 16384 * nc m ≤ (W K m).toNat ∨
        (rspOf m).toNat + 24 ≤ (ptrAt d (fa m 104)).toNat) ∧
      (∀ j < 16384 * nc m, m.dmem.get? (ptrAt d (fa m 104) + BitVec.ofNat 64 j) = none) := by
  obtain ⟨h1, h2, h3, hw, -, -, -, h8⟩ := geo hpre
  have hv := hH.vec (fa m 104) (by simp [hs3])
  have hle := hv.le
  have hc : capAt d (fa m 104) ≠ 0 := by omega
  obtain ⟨-, -, hM, hN, hB, -⟩ := hv.own hc
  have eb : blkR d (fa m 104) 16 = (ptrAt d (fa m 104), capAt d (fa m 104) * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hc]
  have aW := heap_fix hH (v := fa m 104) (by simp [hs3]) (r := (W K m, stack + K + 8)) (by simp [fixL])
  have aA := heap_fix hH (v := fa m 104) (by simp [hs3]) (r := (rspOf m + 8#64, 16)) (by simp [fixL])
  rw [eb] at aW aA
  have aW' := aW (by dsimp only; omega) (by show stack + K + 8 ≠ 0; omega)
  have aA' := aA (by dsimp only; omega) (by simp)
  dsimp only at aW' aA'
  unfold Apart at aW' aA' hB
  unfold NoWrap at hN
  refine ⟨fun j hj => hM j (by omega), by unfold NoWrap; omega, by unfold Apart; omega, by omega, fun j hj => ?_⟩
  have := hd_none (hs := [fa m 232, fa m 56, fa m 104]) hpre hH hsm (v := fa m 104) (by simp)
    (by rw [eb]; unfold NoWrap; omega) (i := j) (by rw [eb]; dsimp only; omega)
  rwa [eb] at this

/-- **After `axpy`**: `A302` from `A286` through writes in the return slot and frame word 0, claim `i`'s block of the
low weights at `y`, and the stack below the call. -/
theorem ax_after (hpre : Pre K Kc m) {k n i : Nat} {P : BitVec 64 × Nat} {st st2 : MachineState}
    (hA : A286 k K m n i P st) {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st2.data.dmem Y)
    (hY : ∀ q, Y q → ((R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 16) ∨
      ((ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i)).toNat ≤ q.toNat ∧
        q.toNat < (ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i)).toNat + 16384) ∨
      ((R0 m).toNat - 64 ≤ q.toNat ∧ q.toNat < (R0 m).toNat))
    (hk : Kept st.data.dmem st2.data.dmem) (hdf : st2.data.df = st.data.df) (hsp : rspOf st2.data = G m)
    (hpc : st2.pc = Host.addrOf (k + 302)) (h13 : st2.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (hbp : st2.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (h15 : st2.data.regs.get64 .r15 = st.data.regs.get64 .r15)
    (h14 : st2.data.regs.get64 .r14 = st.data.regs.get64 .r14)
    (hbx : st2.data.regs.get64 .rbx = ptrAt st.data.dmem (fa m 256))
    (hw0 : word st2.data.dmem (G m + BitVec.ofNat 64 0) = BitVec.ofNat 64 (1024 * nc m + 1024 - 1024 * (i + 1)))
    (hin : ∀ t < 1024, word128 st2.data.dmem (ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i) +
      BitVec.ofNat 64 (16 * t)) = word128 st.data.dmem (ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i) +
        BitVec.ofNat 64 (16 * t)) ^^^ mulF128 gS (FieldPowers.powF gS (gl (inOf m) n).2 i)
          ((eqT gS (((inOf m).pt i).take 10)).getD t 0)) :
    A302 k K m n i P st2 := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hi := hA.lt
  have hlen := lw_len hpre hA.lw
  obtain ⟨hM, hN, hB, hWo, h0⟩ := lw_blk hpre hA.hp hA.sm hlen (by omega)
  generalize hpd : ptrAt st.data.dmem (fa m 104) = pd at hM hN hB hWo h0 hY hin
  have hN' := hN
  unfold NoWrap at hN'
  unfold Apart at hB
  have bn := AllocModel.base_nw
  unfold NoWrap at bn
  have eY : (pd + BitVec.ofNat 64 (16384 * i)).toNat = pd.toNat + 16384 * i := toNat_add_ofNat _ _ (by omega)
  rw [eY] at hY
  have hyM : ∀ q, pd.toNat + 16384 * i ≤ q.toNat → q.toNat < pd.toNat + 16384 * i + 16384 →
      m.dmem.get? q = none := fun q a b => by
    have e : q = pd + BitVec.ofNat 64 (q.toNat - pd.toNat) := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega
    rw [e]; exact h0 _ (by have : i + 1 ≤ nc m := hi; omega)
  have hYb : ∀ q, Y q → Lo K m q ∨ InRange base size q ∨ st.data.dmem.get? q = none ∨ m.dmem.get? q = none :=
    fun q h => by
    rcases hY q h with h | h | h
    · exact .inl (lo_nat hpre (by omega) (by omega))
    · exact .inr (.inr (.inr (hyM q h.1 h.2)))
    · exact .inl (lo_nat hpre (by omega) (by omega))
  have hlv : ∀ q, live st2.data.dmem q = live st.data.dmem q := live_eq hf fun j hj hx => by
    have e : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := toNat_add_ofNat _ _ (by omega)
    rcases hY _ hx with h | h | h
    · exact win_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by omega) j hj rfl
    · rw [e] at h; omega
    · exact win_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by omega) j hj rfl
  have hB2 : Body K m st2 := body_alloc (pc := st2.pc) hpre hA.bd hf hYb hk hdf hsp fun q _ => hlv q
  have hfr : ∀ q, (R0 m).toNat + 16 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q a b => hf q fun hy => by
    rcases hY q hy with h | h | h <;> omega
  have hwd : ∀ o, 8 ≤ o → o + 8 ≤ 1000 → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
    fun o a b => word_congr fun j hj =>
      hfr _ (by rw [faI_nat hpre (by omega)]; omega) (by rw [faI_nat hpre (by omega)]; omega)
  have hsvk : ∀ j < 24, st2.data.dmem.get? (sv m + BitVec.ofNat 64 j) = st.data.dmem.get? (sv m + BitVec.ofNat 64 j) :=
    fun j hj => hf _ fun hy => by
    have hvn := hpre.sNw
    unfold NoWrap at hvn
    have hin' : InRange (sv m) 24 (sv m + BitVec.ofNat 64 j) := by
      rw [inRange_iff hvn, toNat_add_ofNat _ _ (by omega)]; omega
    obtain ⟨hm0, hnl, hnb⟩ := sums_byte hpre (.inl hin')
    rcases hYb _ hy with h | h | h | h
    · exact hnl h
    · exact hnb h
    · rw [← hA.sm _ (.inl hin'), h] at hm0; exact absurd hm0 (by decide)
    · rw [h] at hm0; exact absurd hm0 (by decide)
  have hhw : ∀ v ∈ hs3 m, ∀ o, o ≤ 16 →
      word st2.data.dmem (v + BitVec.ofNat 64 o) = word st.data.dmem (v + BitVec.ofNat 64 o) := fun v hv o ho => by
    simp only [hs3, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact word_congr fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hsvk _ (by omega)
    · rw [fa_off]; exact hwd _ (by omega) (by omega)
    · rw [fa_off]; exact hwd _ (by omega) (by omega)
    · rw [fa_off]; exact hwd _ (by omega) (by omega)
  have hfrY : ∀ q, (R0 m).toNat + 16 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 → ¬Y q := fun q a b hy => by
    rcases hY q hy with h | h | h <;> omega
  have hH2 := heap_walk hA.hp hk hlv fun v hv => ⟨by have := hhw v hv 0 (by decide); rwa [BitVec.add_zero] at this,
    hhw v hv 8 (by decide), by unfold lenAt; rw [hhw v hv 16 (by decide)]; exact (hA.hp.vec v hv).le⟩
  have hp256 : ptrAt st2.data.dmem (fa m 256) = ptrAt st.data.dmem (fa m 256) := by
    unfold ptrAt; rw [fa_off]; exact hwd 264 (by decide) (by decide)
  have hblk256 : blkR st2.data.dmem (fa m 256) 16 = blkR st.data.dmem (fa m 256) 16 := by
    unfold blkR blkAt capAt; rw [hwd 256 (by decide) (by decide), hp256]
  have hplw : ptrAt st2.data.dmem (fa m 104) = pd := by
    rw [← hpd]; unfold ptrAt; rw [fa_off]; exact hwd 112 (by decide) (by decide)
  -- The low weights' block.
  have hv104 := hA.hp.vec (fa m 104) (by simp [hs3])
  have hle104 := hv104.le
  have hc104 : capAt st.data.dmem (fa m 104) ≠ 0 := by omega
  have eb104 : blkR st.data.dmem (fa m 104) 16 = (pd, capAt st.data.dmem (fa m 104) * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hc104, hpd]
  -- `powers`' block kept.
  have hPk : ∀ jj < 16 * P.2, st2.data.dmem.get? (P.1 + BitVec.ofNat 64 jj) =
      st.data.dmem.get? (P.1 + BitVec.ofNat 64 jj) := fun jj hjj => hf _ fun hy => by
    obtain ⟨-, hout⟩ := ex_ok hpre hA.hp (x := (P.1, 16 * P.2)) (by simp) hA.pnw hjj
    have ha := hs_ex hA.hp (v := fa m 104) (by simp [hs3]) (x := (P.1, 16 * P.2)) (by simp)
    rw [eb104] at ha
    have ha' := ha (by dsimp only; omega) (by dsimp only; omega)
    dsimp only at ha' hout
    unfold Apart at ha'
    have hPn := hA.pnw
    unfold NoWrap at hPn
    have e : (P.1 + BitVec.ofNat 64 jj).toNat = P.1.toNat + jj := toNat_add_ofNat _ _ (by omega)
    rw [e] at hout
    rcases hY _ hy with h | h | h <;> rw [e] at h <;> omega
  -- The messages' block apart from the low weights'.
  have a13 : (blkR st.data.dmem (fa m 232) 16).2 ≠ 0 → (blkR st.data.dmem (fa m 104) 16).2 ≠ 0 →
      Apart (blkR st.data.dmem (fa m 232) 16).1 (blkR st.data.dmem (fa m 232) 16).2
        (blkR st.data.dmem (fa m 104) 16).1 (blkR st.data.dmem (fa m 104) 16).2 :=
    Sep.ap hA.hp.sep (i := 1) (j := 3) (by decide) (by simp [hs3])
  rw [eb104] at a13
  have hms : vecV st2.data.dmem (fa m 232) = vecV st.data.dmem (fa m 232) := by
    refine vecV_keep hf (fun j hj => hfrY _ (by rw [faI_nat hpre (by omega)]; omega)
      (by rw [faI_nat hpre (by omega)]; omega)) fun j hj hy => ?_
    have hv := hA.hp.vec (fa m 232) (by simp [hs3])
    have hl := hv.le
    have hc : capAt st.data.dmem (fa m 232) ≠ 0 := by omega
    obtain ⟨-, -, -, hN2, -, -⟩ := hv.own hc
    obtain ⟨-, -, hout⟩ := elem_ok hpre hA.hp (v := fa m 232) (by simp [hs3]) hj
    have eb : blkR st.data.dmem (fa m 232) 16 =
        (ptrAt st.data.dmem (fa m 232), capAt st.data.dmem (fa m 232) * 16) := by
      unfold blkR blkAt; rw [ite_eq_right hc]
    rw [eb] at a13
    have ha := a13 (by dsimp only; omega) (by dsimp only; omega)
    dsimp only at ha
    unfold Apart at ha
    unfold NoWrap at hN2
    have e : (ptrAt st.data.dmem (fa m 232) + BitVec.ofNat 64 j).toNat = (ptrAt st.data.dmem (fa m 232)).toNat + j :=
      toNat_add_ofNat _ _ (by omega)
    rw [e] at hout
    rcases hY _ hy with h | h | h <;> rw [e] at h <;> omega
  have hcs : vecV st2.data.dmem (fa m 56) = vecV st.data.dmem (fa m 56) := by
    have hl0 : lenAt st.data.dmem (fa m 56) = 0 := by rw [← vecV_len, hA.cs]; rfl
    exact vecV_keep hf (fun j hj => hfrY _ (by rw [faI_nat hpre (by omega)]; omega)
      (by rw [faI_nat hpre (by omega)]; omega)) fun j hj => absurd hj (by rw [hl0]; omega)
  have hL : lenAt st.data.dmem (fa m 104) = (inOf m).sums.length := by
    rw [hlen, inOf_sums, vecV_len, hpre.s1024]
  have hlw : vecV st2.data.dmem (fa m 104) = lowWTo gS (inOf m) (gl (inOf m) n).2 (i + 1) := by
    refine lw_succ gS (inOf m) _ hL hA.lw (hplw.trans hpd.symm)
      (by unfold lenAt; rw [fa_off, hwd 120 (by decide) (by decide)]) (fun t ht => ?_) fun j hj hji => ?_
    · rw [hpd, show 16 * (blk * i + t) = 16384 * i + 16 * t by simp only [blk]; omega, BitVec.ofNat_add,
        ← BitVec.add_assoc]
      exact hin t (show t < 1024 from ht)
    · rw [hpd]
      rw [inOf_sums, vecV_len, hpre.s1024] at hj
      have hji' : j / 1024 ≠ i := hji
      refine word128_congr fun jj hjj => hf _ fun hy => ?_
      have e : (pd + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 jj).toNat = pd.toNat + 16 * j + jj := by
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      rcases hY _ hy with h | h | h <;> rw [e] at h <;> omega
  refine ⟨hpc, hB2, hi, by rw [h13]; exact hA.r13, by rw [hbp]; exact hA.rbp, by rw [h15]; exact hA.r15,
    by rw [h14]; exact hA.r14, by rw [hbx, hp256], fun q hq => ?_,
    fsAt_keep hA.fs hf fun j hj hx => hfrY _ (by rw [fs_nat hpre hj]; omega) (by rw [fs_nat hpre hj]; omega) hx,
    ⟨hA.pw.1, fun t ht => (word128_congr fun jj hjj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPk _ (by have := hA.pw.1; omega)).trans (hA.pw.2 t ht)⟩,
    by rw [hblk256]; exact hH2, hA.pnw, hA.pmap.of_kept hk, hms.trans hA.ms, hcs.trans hA.cs, hlw,
    sums_alloc hpre hA.sm hf hYb, VecAt.keep hA.ev (hwd 256 (by decide) (by decide)) hp256
      (by unfold lenAt; rw [fa_off, hwd 272 (by decide) (by decide)]) hlv hk, ?_⟩
  · simp only [List.mem_cons] at hq
    rcases hq with rfl | rfl | hq
    · exact hw0
    · have := hA.ws (8, ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i)) (by simp [ws3])
      show word _ (fa m 8) = _
      rw [hwd 8 (by decide) (by decide), hplw, ← hpd]
      exact this
    · have := wsR_le hq
      show word _ (fa m q.1) = q.2
      rw [hwd q.1 (by omega) (by omega)]
      exact hA.ws q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
  · have := hA.ev.le
    have := hA.el
    unfold capAt at *
    rw [hwd 256 (by decide) (by decide)]
    unfold lenAt at *
    omega


end

end

end X86.Pilot.ADLow
