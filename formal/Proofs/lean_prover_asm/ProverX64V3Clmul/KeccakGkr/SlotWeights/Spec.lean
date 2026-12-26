module

public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Seg
public import ProverX64V3Clmul.KeccakGkr.SlotWeights.EqTab
public import ProverAsm.Model.KeccakGkr.Open.SlotWeights
public import ProverAsm.Heavy

/-!
# `slot_weights` meets its contract

- `zeros_spec`: the zeroing's loop (`edgeZ`) by `Cfg.spec2`.
- `edgeX`: the end, `out`'s `Vec` written, then the tail jump to `free` on `eq`'s buffer
  (`free_call`), which returns to the caller with `SwPost`.
- `sw_spec`: `SwSpec` from `eq_table`'s, `malloc`'s and `free`'s contracts, the edges in turn.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverAsm.Model.KeccakGkr (Shape slotWeights)
open ProverX64V3Clmul.Mle.FillTab (Disp)
open LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.Field.Powers (gOf_keep gOf_given)

set_option Elab.async false

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σc : RtState}
  {Sc : Nat} {X : Disp} {lines : Nat → BitVec 64 × Nat} {D : BitVec 64 → Prop}
  {sh : Shape} {c : KeccakClaim} {pp wp : BitVec 64} {first count : Nat} {m0 d d' : MachineData}

/-- **A byte of a range of the precondition is not the runtime's** at a later state of the run. -/
theorem Area.not_own {a : BitVec 64} {n : Nat} (h : Area S σ D m0 a n) {W : BitVec 64 → Prop}
    (hf : Frame rt σ σc W D m0 d) {i : Nat} (hi : i < n) : ¬ σc.own (a + BitVec.ofNat 64 i) :=
  fun ho ↦ by
    rcases hf.2.2.2.2.1 _ ho with h' | h' | h'
    · exact (h.2.2.2.2 i hi).1 h'
    · exact not_isNone_of_isSome (h.1 i hi) h'
    · exact (h.2.2.2.2 i hi).2 h'

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState}
  {Sc : Nat} {X : Disp} {lines : Nat → BitVec 64 × Nat} {D : BitVec 64 → Prop}
  {sh : Shape} {c : KeccakClaim} {pp wp : BitVec 64} {first count : Nat} {m0 : MachineData}

/-- **The zeroing's loop**: from its head, a stop, the first segment's head or the end. -/
theorem zeros_spec (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hp : Placed OpenSlotWeights.code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameBytes (Out S σ D m0) (Hb sh) zC (PZ rt S σ X lines D m0 sh c) g st (rtRel (SwRel σ X lines))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (∃ g', At2 k m0 frameBytes (Out S σ D m0) (Hb sh) oC
        (PO rt S σ X lines D m0 sh c wp first count) g' st' (rtRel (SwRel σ X lines))) ∨
      ∃ g', At2 k m0 frameBytes (Out S σ D m0) (Hb sh) xC
        (PX rt S σ X lines D m0 sh c first count) g' st' (rtRel (SwRel σ X lines)))
      st :=
  Cfg.spec2 (fun _ ↦ zC) (fun _ ↦ Hb sh) (fun _ ↦ PZ rt S σ X lines D m0 sh c)
    (fun _ g _ ↦ lenOf sh - (g 27).toNat)
    (fun _ _ _ h ↦ (edgeZ hpre hp h).mono fun _ h' ↦ by
      rcases h' with ⟨g', h', hlt⟩ | h' | h'
      · exact .inr ⟨0, g', h', hlt⟩
      · exact .inl (.inr (.inl h'))
      · exact .inl (.inr (.inr h'))) (j := 0) hA

/-- `slot_weights`' return: `SwPost` at the caller's return address. -/
@[expose] def Done (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop) (sh : Shape)
    (c : KeccakClaim) (first count : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ SwPost rt S σ X lines D sh c first count m0
    st.data

/-- **The end**: `out`'s `Vec` written, then the tail jump to `free` on `eq`'s buffer, which returns
to the caller with `SwPost`. -/
theorem edgeX (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hp : Placed OpenSlotWeights.code k) (hfree : FreeSpec rt (S + frameBytes))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameBytes (Out S σ D m0) (Hb sh) xC
      (PX rt S σ X lines D m0 sh c first count) g st (rtRel (SwRel σ X lines))) :
    Eventually (step1 Host.exe) (Done rt S σ X lines D sh c first count m0) st := by
  obtain ⟨hL, hO⟩ := hA.p
  have hvars : (xC.envAt k g st.data).vars = g := rfl
  have hT := hpre.rt.1.1
  have htop := hpre.rt.1.2.1
  have hT' : frameBytes ≤ (rspOf m0).toNat := by omega
  have hN := nOf_lt hpre
  have hlenL := lenOf_le hL.slotLe
  have hlen0 := lenOf_ge (sh := sh)
  have hst := hpre.rt.1
  have houtnw : (reg m0 .rdi).toNat + 24 ≤ 2 ^ 64 := hpre.out.2.1
  have houtst := hpre.out.2.2.1
  unfold Apart at houtst
  rw [stack_toNat hpre] at houtst
  obtain ⟨hrsp, hrdi, hcs, hw, hmem⟩ := ok_wX_free
  refine At2.walk hp hA wX ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · -- `eq`'s capacity is not zero.
    exfalso
    have hc1 : (SBool.cmp .eq .W64 (.var 21) (.lit 0)).eval (xC.envAt k g st.data) = true := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hvars, beq_iff_eq] at hc1
    rw [hL.cap] at hc1
    have h1 := congrArg BitVec.toNat hc1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
    have : 0 < nOf sh c := Nat.two_pow_pos _
    omega
  -- The tail jump to `free`.
  have hb0 : (xC.envAt k g st.data).base 0 = g 17 :=
    Env.base_eq (n := 136) (by show (xC.toCut.regions g)[0]? = _; rw [Cut.regions_get]; rfl)
  have hb1 : (xC.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
    show (xC.toCut.regions g)[1]? = _
    rw [Cut.regions_get]
    show some (g 5, 24) = _
    rw [show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
  have hrsp1 : rspOf st1.data = rspOf m0 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (xC.envAt k g st.data).base 0 + BitVec.ofInt 64 128 = _
    rw [hb0, show BitVec.ofInt 64 128 = BitVec.ofNat 64 frameBytes by decide]
    exact hA.fixed.base
  have hrdi1 : reg st1.data .rdi = g 22 := hm.regs .rdi _ hrdi
  have hcs' : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = m0.regs.get64 r := fun r hr ↦ by
    have hq := List.all_eq_true.mp hcs r (calleeSaved_mem hr)
    rw [hm.regs r _ (beq_iff_eq.mp hq)]
    exact hA.fixed.regs r
  have hk1 := hm.kept_ro hA.wf
  have hdf1 : st1.data.df = false := hm.df.trans hL.df
  -- The walk writes the frame and `out`.
  have hW1 : ∀ a, InLim (xC.envAt k g st.data) (lim0 ++ [(1, 0, 24)]) a →
      Fr m0 a ∨ InRange (reg m0 .rdi) 24 a := fun a h ↦ by
    rcases inLim_append.mp h with h | h
    · exact .inl (lim0_fr (A := xC) rfl hA.fixed hT' h)
    · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      rw [List.mem_singleton] at hq
      subst hq
      rw [hb1] at hb
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
      refine .inr ?_
      rw [inRange_num rfl houtnw]
      simp only at h1 h2
      omega
  have hs1 := hm.sameOutside_within hA.wf hw
  obtain ⟨σc, l', hR0⟩ := hL.run
  have hR1 := hR0.write hpre hk1 hs1 fun p hp ↦ (hW1 p hp).imp_right .inl
  obtain ⟨hf1, hbl1⟩ := hR1.byD
  have hpre1 : RtPre rt (S + frameBytes) σc st1.data :=
    RtPre.of_frame hpre.rt hf1 hrsp1 le_rfl hpre.dNotStack
  have heqb := hbl1 _ List.mem_cons_self
  have houtb := hbl1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hlive : (reg st1.data .rdi, 24 * nOf sh c) ∈ σc.live := by rw [hrdi1]; exact heqb.1
  -- The return address is the entry's.
  have hret : retOf st1.data = retOf m0 := retOf_congr hrsp1 fun j hj ↦ by
    have hp : (rspOf m0 + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat + j :=
      toNat_add_of_lt (by omega)
    have hsr : scratchRet m0 (S + frameBytes) (rspOf m0 + BitVec.ofNat 64 j) := by
      rw [scratchRet_iff hT htop, hp]; omega
    have hfr : ¬ Fr m0 (rspOf m0 + BitVec.ofNat 64 j) := fun h ↦ by
      unfold Fr at h
      rw [inRange_num (toNat_sub_of_le hT') (by unfold frameBytes at *; omega), hp] at h
      unfold frameBytes at *
      omega
    refine (hs1 _ fun h ↦ ?_).trans (hA.frame _ fun h ↦ ?_)
    · rcases hW1 _ h with h | h
      · exact hfr h
      · rw [inRange_num rfl houtnw, hp] at h
        unfold frameBytes at *
        omega
    · rcases h with h | h | h | h
      · exact hfr (lim0_fr (A := xC) rfl hA.fixed hT' h)
      · unfold Hb at h
        obtain ⟨-, hnwo, hborn⟩ := Run.block hL.run (List.mem_cons_of_mem _ List.mem_cons_self)
        exact born_not_scratchRet hpre (hborn _ h) hsr
      · exact frame_not_out hpre (by
          rw [inRange_num (toNat_sub_of_le hT') (by unfold frameBytes at *; omega), hp]
          unfold frameBytes at *
          omega) h
      · have := hst.2.2
        unfold scratchRet InRange at hsr
        have hm0 := this _ hsr
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hm0
        exact not_isNone_of_isSome hm0 h
  refine free_call_off (n := 24 * nOf sh c) hfree hpc hpre1 hdf1 hlive (fun i hi hs ↦ ?_)
    fun st2 σ' hpc2 hrsp2 hsv2 hdf2 hf2 hl2 _ ↦ .done _ ⟨hpc2.trans hret, by rw [hrsp2, hrsp1], ?_⟩
  · -- `eq`'s block is off the entry's stack.
    unfold scratchRet at hs
    rw [hrsp1, hrdi1] at hs
    exact born_not_scratchRet hpre (heqb.2 _ (inRange_add hi (by omega))) hs
  -- What `free` keeps: memory but the runtime's, its stack and `eq`'s block.
  have hkeep2 : ∀ p, (st1.data.dmem.get? p).isSome → ¬ σc.own p →
      ¬ scratchRet m0 (S + frameBytes) p →
      ¬ InRange (g 22) (24 * nOf sh c) p → st2.data.dmem.get? p = st1.data.dmem.get? p :=
    fun p hmap hno hns hne ↦ hf2.2.2.2.1 p fun h ↦ by
      rcases h with h | h | h | h
      · exact hno h
      · refine hns ?_
        unfold scratch at h
        rw [hrsp1] at h
        unfold scratchRet
        unfold InRange at h ⊢
        omega
      · rw [hrdi1] at h; exact hne h
      · exact not_isNone_of_isSome hmap h
  -- `out`'s bytes.
  have hout2 : ∀ i < 24, st2.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) =
      st1.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi ↦ by
    refine hkeep2 _ (hf1.1 _ (fun h ↦ h.elim (hpre.out.2.2.2.2 i hi).1 (hpre.out.2.2.2.2 i hi).2) (hpre.out.1 i hi)) (Area.not_own hpre.out hf1 hi) (fun hs ↦ ?_)
      fun hin ↦ ?_
    · rw [scratchRet_iff hT htop, toNat_add_of_lt (by omega)] at hs
      omega
    · obtain ⟨-, -, hborn⟩ := Run.block hL.run List.mem_cons_self
      rcases hborn _ hin with h | h | h
      · exact (hpre.out.2.2.2.2 i hi).1 h
      · exact not_isNone_of_isSome (hpre.out.1 i hi) h
      · exact (hpre.out.2.2.2.2 i hi).2 h
  have hfw : ∀ (o : Nat) (v : Sym), (∀ i < 8, findWrite 1 (o + i) wX.S1.mem = some (v, i)) →
      o + 8 ≤ 24 → WordAt st2.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8
        (v.eval (xC.envAt k g st.data)).toNat :=
    fun o v hf ho ↦ (ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf
      (hm.bytesAt_write (n := 8) hb1 ho hf)).of_agree fun i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hout2 _ (by omega)
  have hlenS : lenS.eval (xC.envAt k g st.data) = BitVec.ofNat 64 (lenOf sh) := by
    simp only [lenS, Sym.eval, hvars, hL.slot]
    exact (shl_table _ hL.slotLe).1
  have hlenN : (BitVec.ofNat 64 (lenOf sh)).toNat = lenOf sh := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have w0 := hfw 0 lenS (by rw [hmem]; decide) (by decide)
  have w8 := hfw 8 (.var 25) (by rw [hmem]; decide) (by decide)
  have w16 := hfw 16 lenS (by rw [hmem]; decide) (by decide)
  rw [hlenS, hlenN, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
  rw [hlenS, hlenN] at w16
  -- `free` touches none of the dispatch's shared memory.
  have hnS : ∀ q, X.Shared l' st1.data.dmem q → ¬ (σc.own q ∨
      scratch st1.data (S + frameBytes) q ∨ InRange (reg st1.data .rdi) (24 * nOf sh c) q ∨
      (st1.data.dmem.get? q).isNone) := fun q hs h ↦ by
    rcases h with h | h | h | h
    · exact (hR1.disp.own q hs).1 h
    · refine hR1.notStack hpre hs ?_
      unfold scratch at h
      rw [hrsp1] at h
      unfold scratchRet
      unfold InRange at h ⊢
      omega
    · rw [hrdi1] at h
      exact hR1.blOff _ List.mem_cons_self q h hs
    · exact not_isNone_of_isSome (hR1.disp.mapped q hs) h
  have hF : Frame rt σ σ' (W S D m0) (oldLine X lines) m0 st2.data :=
    Frame.drop_gift ((hR1.frame.trans hf2).mono (fun p hp ↦ hp.elim id fun h ↦ .inl (by
      unfold scratch at h ⊢; rw [hrsp1] at h; exact h)) fun _ h ↦ h) fun p hp ↦ by
        rw [hrdi1] at hp
        exact (hR1.blocks _ List.mem_cons_self).2 p hp
  refine ⟨⟨fun r hr ↦ (hsv2 r hr).trans (hcs' r hr), hF.1⟩, hdf2, σ', g 25, hF,
    w0, w8, w16, fun e he ↦ ?_, hL.bne, hL.bal, ?_, fun i hi ↦ ?_, fun b hb hpos hnl ↦ ?_, l', ?_, hR1.born,
    fun i hi p hp hin ↦ ?_, fun hT ↦ since_give (hR1.since hT) hf2
      (fun q hq ↦ .inl ((hR1.blocks _ List.mem_cons_self).2 q (by rw [hrdi1] at hq; exact hq)))
      (PoolAt.array (hR1.disp.pool hT).pool).2 fun q hq ↦ hf2.2.2.2.1 q (hnS q (Mle.FillTab.Disp.shared_of_workers hT hq))⟩
  · -- The entries: kept by the end's walk and by `free`.
    have he' : e < lenOf sh := he
    obtain ⟨hmapo, hnwo, hoa, hborno⟩ := hL.out_sub (e := e) (n := 24) (by omega) (by omega)
    rw [ProverAsm.Model.KeccakGkr.slotWeights_getD_flat sh c first count he]
    have hval := hO e he
    unfold swAt at hval
    rw [Nat.add_zero] at hval
    refine EAt.of_agree hval fun t ht ↦ ?_
    have hborn := hborno t ht
    have hns := born_not_scratchRet hpre hborn
    rw [hkeep2 _ (hk1 _ (hmapo t ht)) ?_ hns ?_]
    · refine hs1 _ fun h ↦ ?_
      rcases hW1 _ h with h | h
      · exact born_not_fr hpre hborn h
      · obtain ⟨i, hi, he'⟩ := Mle.EqTabSer.eq_add_of_inRange h
        rw [he'] at hborn
        rcases hborn with h | h | h
        · exact (hpre.out.2.2.2.2 i hi).1 h
        · exact not_isNone_of_isSome (hpre.out.1 i hi) h
        · exact (hpre.out.2.2.2.2 i hi).2 h
    · exact (Frame.live_off hf1 houtb.1 (by
        unfold NoWrap at hnwo
        rw [inRange_num rfl (Run.block hL.run (List.mem_cons_of_mem _ List.mem_cons_self)).2.1,
          toNat_add_of_lt (by omega), hoa]
        simp only
        omega)).1
    · intro hin
      have hap := hL.apart
      have hnwe : (g 22).toNat + 24 * nOf sh c ≤ 2 ^ 64 := (Run.block hL.run List.mem_cons_self).2.1
      unfold NoWrap at hnwo
      unfold Apart at hap
      rw [inRange_num rfl hnwe, toNat_add_of_lt (by omega), hoa] at hin
      omega
  · -- `buf`'s block is still live.
    rw [hl2, hrdi1]
    refine (List.mem_erase_of_ne fun h ↦ ?_).mpr houtb.1
    obtain ⟨h25, -⟩ := Prod.mk.inj h
    have hap := hL.apart
    unfold Apart at hap
    rw [h25] at hap
    have : 0 < nOf sh c := Nat.two_pow_pos _
    omega
  · -- `buf`'s bytes were the runtime's, unmapped or the old lines'.
    have hnw : (g 25).toNat + 24 * lenOf sh ≤ 2 ^ 64 :=
      (Run.block hL.run (List.mem_cons_of_mem _ List.mem_cons_self)).2.1
    exact (hR1.blocks _ (List.mem_cons_of_mem _ List.mem_cons_self)).2 _
      (inRange_add hi (by omega))
  · -- The entry's live blocks but the old lines: none is `eq`'s.
    rw [hl2, hrdi1]
    exact (List.mem_erase_of_ne (Ne.symm (hR1.fresh _ List.mem_cons_self b hb hpos hnl))).mpr
      (hR1.keep b hb hpos hnl)
  · -- The dispatch's shared memory.
    refine hR1.disp.of_run hf2 (fun q hq ↦ hf2.2.2.2.1 q (hnS q hq)) (fun q hg hs ↦ hnS q hs (.inr (.inr (.inl hg))))
      (fun i hi hpos ↦ ?_) fun b hb ↦ .inl (by rw [hl2] at hb; exact List.mem_of_mem_erase hb)
    · rw [hl2, hrdi1]
      refine (List.mem_erase_of_ne fun he ↦ ?_).mpr ((hR1.disp.tls i hi).2.1 hpos)
      have hp0 : 0 < (lineBlock (l' i)).2 := by
        rw [he]
        exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)
      have h1 := inRange_first hp0
      have key : ∀ b, b = (g 22, 24 * nOf sh c) → ∀ p, InRange b.1 b.2 p →
          ¬ X.Shared l' st1.data.dmem p := by
        rintro b rfl p hp
        exact hR1.blOff _ List.mem_cons_self p hp
      exact key _ he _ h1 (.inl (.inr (.inr ⟨i, hi, h1⟩)))
  · -- `buf`'s bytes are none of the new lines'.
    exact hR1.blOff _ (List.mem_cons_of_mem _ List.mem_cons_self) p hin
      (.inl (.inr (.inr ⟨i, hi, hp⟩)))

/-- **`slot_weights` meets its contract** or stops at a panic entry, given `eq_table`'s contract
(`EqTableSpec`, with the dispatch `X`), `malloc`'s at its call and `free`'s at its tail call. -/
theorem sw_spec (hp : Placed OpenSlotWeights.code k) (heq : Mle.EqTab.EqTableSpec rt Sc X)
    (hmal : MallocSpec rt S) (hfree : FreeSpec rt (S + frameBytes)) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop) (sh : Shape) (c : KeccakClaim)
    (pp wp : BitVec 64) (first count : Nat) :
    SwSpec rt S Sc σ X lines D sh c pp wp first count := by
  intro m0 hpre
  rw [hp.label OpenSlotWeights.entry_at, show OpenSlotWeights.entryOffset = 0 from rfl,
    Nat.add_zero]
  -- From the end.
  have hX : ∀ g st, At2 k m0 frameBytes (Out S σ D m0) (Hb sh) xC
      (PX rt S σ X lines D m0 sh c first count) g st (rtRel (SwRel σ X lines)) → Eventually (step1 Host.exe) (fun st ↦
        (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
          SwPost rt S σ X lines D sh c first count m0 st.data) ∨ AtStop st) st := fun _ _ h ↦
    (edgeX hpre hp hfree h).mono fun _ h ↦ .inl h
  -- From `malloc`'s return.
  have hM : ∀ g st, At2 k m0 frameBytes (Out S σ D m0) NoH mC (PM rt S σ X lines D m0 sh c) g st (rtRel (SwRel σ X lines)) →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
        SwPost rt S σ X lines D sh c first count m0 st.data) ∨ AtStop st) st := fun _ _ h ↦ by
    refine Eventually.bind (edgeM hpre hp h) fun _ h ↦ h.elim (fun h ↦ .done _ (.inr h))
      fun ⟨_, h⟩ ↦ ?_
    refine Eventually.bind (zeros_spec hpre hp h) fun _ h ↦ ?_
    rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact .done _ (.inr h)
    · exact Eventually.bind (segs_spec hpre hp h) fun _ h ↦ h.elim (fun h ↦ .done _ (.inr h))
        fun ⟨_, h⟩ ↦ hX _ _ h
    · exact hX _ _ h
  refine Eventually.bind (edgeEntry hpre hp (eqCall_of_spec heq hpre) (at_entry hpre))
    fun _ h ↦ h.elim (fun h ↦ .done _ (.inr h)) fun ⟨_, h⟩ ↦ ?_
  refine Eventually.bind (edgeE hpre hmal hp h) fun _ h ↦ h.elim (fun ⟨_, h⟩ ↦ ?_) fun ⟨_, h⟩ ↦
    hM _ _ h
  exact Eventually.bind (edgeD hpre hp h) fun _ ⟨_, h⟩ ↦
    Eventually.bind (edgeD1 hpre hmal hp h) fun _ ⟨_, h⟩ ↦ hM _ _ h

end

#guard_axioms sw_spec

end ProverX64V3Clmul.KeccakGkr.SlotWeights
