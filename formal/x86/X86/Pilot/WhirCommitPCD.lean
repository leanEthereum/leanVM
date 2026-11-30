module

public import X86.Pilot.WhirCommitPCT
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the inner loop, and a step of the outer loop

`pcTurn`: an inner turn (`v138`, `turnCore`), to the next head or, after the last turn, `A187 i`. `pcOk`: `PCOk`,
from `pcInv`, `pcEnter`, the inner loop by the turns left, and `pcClose`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPCWalks

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **An inner turn.** -/
theorem pcTurn {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m) {i t : Nat}
    {st : MachineState} (hI : I138 SX k m i t st) :
    Eventually stepX (fun st' => I138 SX k m i (t + 1) st' ∨ A187 SX k m i st') st := by
  have g := geo hpre (by omega)
  have hk := hI.fx.cf.kept
  have N := tnums hpre hSX hI
  have sn := N.sn
  have rn := N.rn
  have hlt := hI.lt
  have hld := (ld_le hpre).1
  obtain ⟨hR, hle, -⟩ := hI.nf.rows N.h0
  have hRn := hR.nw
  unfold NoWrap at hRn
  obtain ⟨sM, sN⟩ := part_ok hpre.wMap hpre.wNw hk (b := sE m (i + 1 + t)) (n := 8)
    (by omega_only [sn, g.hB, g.hW, g.sp, hSX]) (by omega_only [sn, g.hB, g.hW, g.sp, hSX, N.j55])
  have rM : Mapped st.data.dmem (rE m st.data.dmem (rowAt (argsOf m).ld i + t)) 8 :=
    mapped_sub hR.map hR.nw (by omega_only [rn]) (by omega_only [rn, N.idx, hle])
  have rN : NoWrap (rE m st.data.dmem (rowAt (argsOf m).ld i + t)) 8 := by
    unfold NoWrap; omega_only [rn, N.idx, hRn, hle]
  have pout := N.pout
  have idx := N.idx
  have hmo := rowAt_mono (dim := (argsOf m).ld) (i := i) (by omega)
  let E := envT m st.data (i + 1 + t) (rowAt (argsOf m).ld i + t) (F64Inv.invM (sSt (argsOf m).ld i i))
  have hwf : E.WF := by
    env_with [⟨sM, sN⟩, ⟨rM, rN⟩] [sn, rn, pout, N.idx, g.hB, g.hW, g.sp, hSX, N.j55] using [envT]
  have hm : Match E S138 st.data := by
    unfold S138
    refine Match.withVReg (Match.withAlias (Match.withAlias ?_ ?_) ?_) .mm0 ?_
    · exact match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial trivial
    · rw [Env.base_eq (r := 0) rfl, show ∀ x : BitVec 64, x + BitVec.ofInt 64 0 = x from fun x => by simp]
      simp only [sA, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show st.data.regs.get64 .r12 + st.data.regs.get64 .rax * _ = _
      rw [hI.r12, hI.rax, ← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 344 + 8 * i + t * 8 = 336 + 8 * (i + 1 + t) by omega]
      rfl
    · rw [Env.base_eq (r := 1) rfl, show ∀ x : BitVec 64, x + BitVec.ofInt 64 0 = x from fun x => by simp]
      simp only [rA, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show st.data.regs.get64 .rcx + st.data.regs.get64 .rax * _ = _
      rw [hI.rcx, hI.rax, ← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 8 * rowAt (argsOf m).ld i + t * 8 = 8 * (rowAt (argsOf m).ld i + t) by omega]
      rfl
    · rw [hI.mm0]; rfl
  have hadd : (Sym.bin .add .W64 (.reg .rax) (.lit 1)).eval E = BitVec.ofNat 64 (t + 1) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show st.data.regs.get64 .rax + _ = _
    rw [hI.rax, ← BitVec.ofNat_add]
  have hc := eqN_eval E (a := .reg .r14) hI.r14 hadd (by omega) (by omega)
  have hrl := rowAt_le (dim := (argsOf m).ld) (a := i) (i + 1) (by omega) (by omega)
  have hrs := rowAt_succ (dim := (argsOf m).ld) (i := i) (by omega)
  -- the rows below `i`, through the turn
  have rowsK : ∀ (d : MachineData), (∀ w, w < nRows (argsOf m).ld → w ≠ rowAt (argsOf m).ld i + t →
      word d.dmem (rE m st.data.dmem w) = word st.data.dmem (rE m st.data.dmem w)) →
      fw m d.dmem 24 = fw m st.data.dmem 24 → ∀ i' < i, RowsAt (argsOf m).ld d.dmem (fw m d.dmem 24) i' := by
    intro d hw h24 i' hi' jj h1 h2
    have := rowAt_le (dim := (argsOf m).ld) (a := i' + 1) i (by omega) (by omega)
    have := rowAt_succ (dim := (argsOf m).ld) (i := i') (by omega)
    rw [h24]
    have e := hw (rowAt (argsOf m).ld i' + (jj - i' - 1)) (by omega) (by omega)
    unfold rE at e
    rw [e]
    exact hI.rows i' hi' jj h1 h2
  ok_split v138_r0 with k0 rax0 vr0
  ok_split v138_r1 with k1 r151
  wc_open hp v138 hwf hI.pc hm [] as st1 hm1 hc1 hpc1
  · -- the next turn
    have h1 : (SBool.not (.cmp .eq .W64 (.reg .r14) (.bin .add .W64 (.reg .rax) (.lit 1)))).eval E = true := hc1.1
    rw [SBool.eval, hc] at h1
    have h1' : ¬((argsOf m).ld - 1 - i = t + 1) := by simpa using h1
    obtain ⟨hfx, hn, hkw, hs, hr, hrows⟩ := turnCore hpre hSX hI hm1 hwf v138_t0
    have hkp : ∀ r, r ∈ [Reg64.rbx, .rcx, .rsp, .rbp, .r10, .r12, .r13, .r14, .r15] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k0 hr
    have h24 := hkw 24 (by omega) (by omega)
    refine .done _ (.inl ⟨hpc1, hfx, hn, by omega, (hkp .rsp (by simp)).trans hI.rsp, ?_, ?_, fun j hj => ?_,
      rowsK _ hrows h24, fun t' ht' => ?_, (reg_of hm1 rax0).trans hadd, (hkp .rbx (by simp)).trans hI.rbx, ?_,
      (hm1.vregs .mm0 _ vr0).trans rfl, (hkp .r13 (by simp)).trans hI.r13, (hkp .r12 (by simp)).trans hI.r12,
      (hkp .rbp (by simp)).trans hI.rbp, (hkp .r14 (by simp)).trans hI.r14, (hkp .r15 (by simp)).trans hI.r15,
      (hkp .r10 (by simp)).trans hI.r10⟩)
    · rw [hkw 40 (by omega) (by omega), h24]; exact hI.rp
    · rw [hkw 104 (by omega) (by omega)]; exact hI.rn
    · by_cases hjj : j = i + 1 + t
      · subst hjj
        rw [hs]
        simp only [show i + 1 + t < i + 1 + (t + 1) by omega, ↓reduceIte]
      · rw [hkw _ (by omega) (by omega), hI.s j hj]
        by_cases h3 : j < i + 1 + t
        · simp only [h3, show j < i + 1 + (t + 1) by omega, ↓reduceIte]
        · simp only [h3, show ¬(j < i + 1 + (t + 1)) by omega, ↓reduceIte]
    · rw [h24]
      by_cases htt : t' = t
      · subst htt; exact hr
      · have e := hrows (rowAt (argsOf m).ld i + t') (by omega) (by omega)
        unfold rE at e
        rw [e]
        exact hI.row t' (by omega)
    · rw [hkp .rcx (by simp), hI.rcx, h24]
  · -- the last turn
    have h1 : (SBool.not (.cmp .eq .W64 (.reg .r14) (.bin .add .W64 (.reg .rax) (.lit 1)))).eval E = false := hc1.1
    rw [SBool.eval, hc] at h1
    have h1' : (argsOf m).ld - 1 - i = t + 1 := by simpa using h1
    obtain ⟨hfx, hn, hkw, hs, hr, hrows⟩ := turnCore hpre hSX hI hm1 hwf v138_t1
    have hkp : ∀ r, r ∈ [Reg64.rbx, .rcx, .rsp, .rbp, .r10, .r12, .r13, .r14] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k1 hr
    have h24 := hkw 24 (by omega) (by omega)
    refine .done _ (.inr ⟨hpc1, hfx, hn, by omega, (hkp .rsp (by simp)).trans hI.rsp, ?_, ?_, fun j hj => ?_,
      fun i' hi' => ?_, (hkp .r13 (by simp)).trans hI.r13, (hkp .r12 (by simp)).trans hI.r12,
      (hkp .rbp (by simp)).trans hI.rbp, (hkp .r14 (by simp)).trans hI.r14, ?_, (hkp .r10 (by simp)).trans hI.r10⟩)
    · rw [hkw 40 (by omega) (by omega), h24]; exact hI.rp
    · rw [hkw 104 (by omega) (by omega)]; exact hI.rn
    · by_cases hjj : j = i + 1 + t
      · subst hjj; exact hs
      · rw [hkw _ (by omega) (by omega), hI.s j hj]
        by_cases h3 : j < i + 1 + t
        · simp only [h3, ↓reduceIte]
        · simp only [h3, ↓reduceIte]; exact (sSt_succ_of (by omega)).symm
    · rcases Nat.lt_or_ge i' i with h | h
      · exact rowsK _ hrows h24 i' h
      · rw [show i' = i by omega]
        intro jj h2 h3
        rw [h24]
        by_cases htt : jj - i - 1 = t
        · rw [htt, show jj = i + 1 + t by omega]; exact hr
        · have e := hrows (rowAt (argsOf m).ld i + (jj - i - 1)) (by omega) (by omega)
          unfold rE at e
          have h4 := hI.row (jj - i - 1) (by omega)
          rw [show i + 1 + (jj - i - 1) = jj by omega] at h4
          rw [e]
          exact h4
    · rw [reg_of hm1 r151]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show st.data.regs.get64 .rax + _ + st.data.regs.get64 .r15 = _
      rw [hI.rax, hI.r15, ← BitVec.ofNat_add, ← BitVec.ofNat_add, hrs]
      congr 1
      omega

/-- The inner loop: from a head, to the step's end. -/
theorem loopI {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m) {i : Nat} :
    ∀ n t st, (argsOf m).ld - i - t = n → I138 SX k m i t st → Eventually stepX (A187 SX k m i) st := by
  intro n
  induction n with
  | zero => intro t st hn hI; exact absurd hI.lt (by omega)
  | succ n ih =>
    intro t st hn hI
    refine (pcTurn hp hSX hpre hI).bind fun s1 h1 => ?_
    rcases h1 with h1 | h1
    · exact ih (t + 1) s1 (by omega) h1
    · exact .done _ h1

/-- **`PCOk`**: a step of `standard`'s outer loop. -/
theorem pcOk {SX k : Nat} (hp : Placed code k) (hinv : Spec (Labels.label invL) F64Inv.Pre F64Inv.Post)
    (hSX : 296 ≤ SX) : PCOk SX k := fun m hpre i st hT =>
  (pcInv hp hinv hSX hpre hT).bind fun s1 hB => (pcEnter hp hSX hpre hB).bind fun s2 h2 => by
    have hA : Eventually stepX (A187 SX k m i) s2 := by
      rcases h2 with h2 | h2
      · exact .done _ h2
      · exact loopI hp hSX hpre _ 0 s2 rfl h2
    exact hA.bind fun s3 h3 => pcClose hp hSX hpre h3

end

end

end X86.Pilot.WhirCommit
