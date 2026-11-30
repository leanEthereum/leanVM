module

public import X86.Pilot.SOCS81a

/-!
# `stack_open::commit`: the postcondition at the return, and the step `S81`

The `ProverData` moved from frame 96 to the result (`PDAt.move`), the point's header from frame 40 to the result's
64, everything else read from the cut (`post81`).
-/

namespace X86.Pilot.SOCS81

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.SOCKeep X86.Pilot.StackOpenPs X86.Cfg X86.Code.F.Stack_open_commit
open X86.Pilot.StackOpenDefs (at' PsBytes psOf vecE esAt)

@[expose] public section

section
variable [XHost] [AllocModel]

omit [XHost] in
/-- **A `ProverData` moved**: its eight header words copied. -/
theorem PDAt.move {a : WhirCommit.Args} {d0 d : DataMem} {o o' : BitVec 64} (h : PDAt a d0 d o)
    (hw : ∀ off, off < 64 → off % 8 = 0 → word d (at' o' off) = word d (at' o off)) : PDAt a d0 d o' := by
  have e0 := hw 0 (by decide) (by decide)
  simp only [at', add_ofNat_zero] at e0
  obtain ⟨rcap, rlen, rnlv, rrw, rlw, rcwB, rcw, rlcap, rlvB, rlv⟩ := h
  have e8 := hw 8 (by decide) (by decide)
  have e24 := hw 24 (by decide) (by decide)
  have e32 := hw 32 (by decide) (by decide)
  refine ⟨by rw [e0]; exact rcap, by rw [hw 16 (by decide) (by decide)]; exact rlen,
    by rw [hw 40 (by decide) (by decide)]; exact rnlv, by rw [hw 48 (by decide) (by decide)]; exact rrw,
    by rw [hw 56 (by decide) (by decide)]; exact rlw, by rw [e8]; exact rcwB, fun i hi => by rw [e8]; exact rcw i hi,
    by rw [e24]; exact rlcap, by rw [e32, e24]; exact rlvB, fun k hk => by rw [e32]; exact rlv k hk⟩

/-- **The postcondition at the return.** -/
theorem post81 {K k : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (a81 : A81 K k m st)
    {d : MachineData} (r : R81 m st d) : Post K m d := by
  have bd := a81.bd
  have oX : ∀ q, InRange (outP m) 112 q → (m.dmem.get? q).isSome ∧ ¬PsBlk m q := fun q hq =>
    ⟨mapped_q hpre.oM hq (Nat.le_refl _), SOCS77.o_notB hpre hq⟩
  have l7 := hpre.ln7
  have hle := a81.pt.vec.le
  rw [a81.ptN] at hle
  have hc : capAt st.data.dmem (at' (B m) 40) ≠ 0 := by omega
  obtain ⟨p0, pl, pM, pN, pG, -⟩ := a81.pt.vec.own hc
  have hv : ∀ o, o < 24 → o % 8 = 0 → word d.dmem (at' (outP m) 64 + BitVec.ofNat 64 o) =
      word st.data.dmem (at' (B m) 40 + BitVec.ofNat 64 o) := fun o h1 h2 => by
    have := r.p o h1 h2
    simp only [at', BitVec.add_assoc, BitVec.ofNat_add_ofNat] at this ⊢
    exact this
  have hcap' : capAt d.dmem (at' (outP m) 64) = capAt st.data.dmem (at' (B m) 40) := by
    have := hv 0 (by decide) (by decide)
    simp only [add_ofNat_zero] at this
    unfold capAt; rw [this]
  have hptr' : ptrAt d.dmem (at' (outP m) 64) = ptrAt st.data.dmem (at' (B m) 40) := hv 8 (by decide) (by decide)
  have hlen' : lenAt d.dmem (at' (outP m) 64) = lenAt st.data.dmem (at' (B m) 40) := by
    unfold lenAt; rw [hv 16 (by decide) (by decide)]
  have hblk : ∀ q, InRange (ptrAt st.data.dmem (at' (B m) 40)) (capAt st.data.dmem (at' (B m) 40) * 16) q →
      d.dmem.get? q = st.data.dmem.get? q := fun q hq => r.fr q fun ho => by
    have hb : blkAt st.data.dmem (at' (B m) 40) 16 = capAt st.data.dmem (at' (B m) 40) * 16 := by
      unfold blkAt; simp only [hc, ite_false]
    exact freshO_not a81.pt.fresh (by rw [hb]; exact hq) (oX q ho).1 (oX q ho).2
  have hvE : vecE d.dmem (at' (outP m) 64) = vecE st.data.dmem (at' (B m) 40) := by
    unfold vecE
    rw [hptr', hlen']
    exact StackOpenHead.esAt_congr fun o ho => word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hblk _ (inR (by rw [a81.ptN] at ho; omega))
  have h280 : ∀ q, InRange (psA m) 280 q → d.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    r.fr q fun ho => not_both hpre.oP hpre.oN hpre.psN ho hq
  have hps : psOf d.dmem (psA m) = psOf st.data.dmem (psA m) := StackOpenPs.psOf_congr fun q hq => r.fr q fun ho => by
    rcases hq with hq | hq | hq | hq
    · exact not_both hpre.oP hpre.oN hpre.psN ho hq
    · rcases bd.sOld q (SOCS55.el_sb bd hq) with h | h
      · exact (oX q ho).2 h
      · have := (oX q ho).1; rw [h] at this; exact absurd this (by decide)
    · exact (hpre.psR q (SOCKit.mk_sub ((SOCCall.mk_congr bd.mkE q).mp (.inr (.inl hq))))).2.2.2 ho
    · exact (hpre.psR q (SOCKit.mk_sub ((SOCCall.mk_congr bd.mkE q).mp (.inr (.inr hq))))).2.2.2 ho
  have hpos : 0 < (argsOf m).cwLen := by
    show 0 < stN m * 2 ^ rtOf m
    have := hpre.lanes; have := hpre.nl1
    exact Nat.mul_pos (by rw [hpre.lanes]; exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  have pd' := (PDAt.keep bd.pd hpos r.fr
    (fun q ho hq => not_both hpre.oS hpre.oN (stk_ok hpre).2.1 ho (frame_stk hpre (by decide) (by decide) hq))
    (fun q ho hq => by
      have := (oX q ho).1
      rw [(pdb_byte bd.pd hq).1] at this
      exact absurd this (by decide)) (fun q _ => r.lv q) (fun q _ => r.kept q)).1
  have pdO : PDAt (argsOf m) m.dmem d.dmem (outP m) := PDAt.move pd' fun off h1 h2 => by
    rw [r.w off h1 h2]
    refine (r.fr.word fun j hj ho => not_both hpre.oS hpre.oN (stk_ok hpre).2.1 ho
      (frame_stk hpre (o := 96 + off + j) (n := 1) (by omega) (by decide) ?_)).symm.trans ?_
    · simp only [at', BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact inR0 (by decide)
    · simp only [at', BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have nw64 : NoWrap (at' (outP m) 64) 24 := hpre.oN.shift (by decide) (by decide)
  refine ⟨by rw [hvE, hps]; exact a81.run, psOk_at bd.psOk h280 r.kept (fun q _ => r.lv q), pdO,
    ⟨by rw [hlen', hcap']; exact a81.pt.vec.le, by rw [hcap']; exact a81.pt.vec.capOk, fun h0 => ?_⟩,
    by rw [hlen']; exact a81.ptN, ?_, r.w88, r.w96, r.w104, fun q hq hb => (r.lv q).trans (bd.lv q hq hb),
    (bd.fr.trans r.fr).mono fun q h => h.elim id fun h => .inl h,
    ⟨r.cs, fun q hb hm => r.kept q (bd.cf.kept q hb hm), r.df.trans bd.cf.df⟩⟩
  · rw [hcap', hptr']
    exact ⟨p0, by rw [r.lv]; exact pl, pM.of_kept r.kept, pN, pG,
      newv_apart a81.pt hc nw64 (by decide) fun q hq => oX q (inR_shift hq (by decide))⟩
  · have hb' : blkAt d.dmem (at' (outP m) 64) 16 = blkAt st.data.dmem (at' (B m) 40) 16 := by
      unfold blkAt; rw [hcap']
    rw [hptr', hb']
    obtain ⟨f1, f2, f3, f4⟩ := a81.pt.fresh
    exact ⟨f1, f2, f3.of_kept r.kept, f4⟩

/-- **The result written, the return.** -/
theorem s81 {K k : Nat} (hp : Placed code k) : S81 K k := fun _ hpre _ a81 =>
  Eventually.mono (walk81 hp hpre a81) fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, post81 hpre a81 h3⟩

end

end

end X86.Pilot.SOCS81
