module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddSlotRoom
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.AddGrowRun
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanGrowG
public import ProverX64V3Clmul.KeccakGkr.Prove.TailLayerPre
public import Bridge.ProverAsm.Statement.TranscriptTier.Reserve

/-!
# `add_scalar`'s slot without room: `do_reserve_and_handle` (x86-64)

From `.LBB220_291` at the count `n` (`c1610k n`), the walk's leaf with fewer than `24` bytes free
calls `do_reserve_and_handle(&proof, len, 24)` (`ReserveSpec`), which stops or returns to
`2431` (`c2431`, `P2431`) with the proof in a block `pv` of room for the scalar's bytes
(`RunAt.grow`); the walk from there goes to `.LBB220_294` (`c1651`, `c2431_step`).

- `callEffTab`: a callee's effect from a table cut over `OutT`;
- `grow_leaf`: the call, `c1610k n → c2431`;
- `c2431_step`: `c2431 → c1651`, region `8` the `24` bytes after the proof's in `pv`;
- `add_slot`: `AddSlotStmt`, the leaves of `.LBB220_291` with room (`room_leaf`) and without.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement.Transcript (observed)
open ProverAsm.Statement.RawVec (ReservePreFor ReservePostFor)

/-! ## Facts -/

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d : MachineData}

/-- **A byte the run may hand out is none of an entry region's.** -/
theorem entry_not_prov (he : Entry c) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (entryC.regions (gE c))[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬Prov c (b + BitVec.ofNat 64 i) := by
  obtain ⟨-, hmap, hno⟩ := he.regions_clean hr
  rintro (h | h | h | h)
  · exact hno i hi (.inl h)
  · exact not_unm_of_isSome (hmap i hi) h
  · exact hno i hi (.inr (.inr (.inr (.inr h))))
  · exact entry_notProofB he hr hi h

/-- The ghosts at `c2431`: the scalar's limbs, the others kept. -/
theorem gCv_keep {S : SState} {env : Env} {j : Nat} (h64 : j ≠ 64) (h65 : j ≠ 65) (h66 : j ≠ 66) :
    gOf (σCv S) env j = env.vars j :=
  gOf_keep fun q hq ↦ by
    simp only [σCv, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only <;> omega

/-- The ghosts at `c1651` from `c2431`: the proof's slot and length, the others kept. -/
theorem gSlot2_keep {env : Env} {j : Nat} (h122 : j ≠ 122) (h123 : j ≠ 123) :
    gOf σSlot env j = env.vars j :=
  gOf_keep fun q hq ↦ by
    simp only [σSlot, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp only <;> omega

end

/-! ## A callee's effect from a table cut over `OutT` -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **A callee's effect, as `At2.call` takes it**, from the leaf `st1` of a cut `A` over `OutT` with
no born region whose regions hold neither outer memory nor bytes unmapped at the entry, RSP `2000`
below the entry's, the run before the proof grew (`RunAt`): memory changed only in the runtime's
memory, the callee's stack, `Wx` (in the ranges `clim`, with `cstk`, or `OutT`) and where it was
unmapped; the callee-saved registers kept. -/
theorem callEffTab (he : Entry c) {A B : Cut2} {PA : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 st2 : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH A PA g st (rtRel (RelC c))) (hAb : A.born = [])
    (hA0 : A.rs[0]? = some (17, 2016))
    {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {σc : RtState}
    (hrun : RunAt c lines bl sp σc st1.data)
    (hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000)
    {clim : List (Nat × Nat × Nat)} (hcl : cstk ∈ clim) {Wx : BitVec 64 → Prop}
    (hWx : ∀ p, Wx p → InLim (A.envAt k g st.data) clim p ∨ OutT c p)
    (hreg : ∀ p, InRegs (A.envAt k g st.data) p → ¬OutT c p ∧ (c.m0.dmem.get? p).isSome)
    {Gr : BitVec 64 → Prop} (hk : KeptOff (fun p ↦ σc.own p ∨ Gr p) st1.data.dmem st2.data.dmem)
    (hs : SameOutside st1.data.dmem st2.data.dmem
      (fun p ↦ σc.own p ∨ scratch st1.data c.S p ∨ Wx p ∨ (st1.data.dmem.get? p).isNone))
    (hsv : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r)
    (g' : Nat → BitVec 64) (p : Nat) (hGr : ∀ q, Gr q → Prov c q := by exact fun _ h ↦ h.elim) :
    CallEff (A.envAt k g st.data) (OutT c) c.m0 B g' p clim (RcOfT c (A.envAt k g st.data))
      st1.data st2.data (rtRel (RelC c)) := by
  let env := A.envAt k g st.data
  have hrel : ∀ q, σc.own q ∨ Gr q → RcOfT c env q ∧ (RelC c q ∨ Unm c.m0 q) := fun q hq ↦ by
    have hb : Prov c q := hq.elim (fun h ↦ prov_of_born (hrun.born (.inl h))) (hGr q)
    have ho := prov_outT hb
    refine ⟨⟨ho, fun hin ↦ ?_⟩, ?_⟩
    · obtain ⟨hno, hmap⟩ := hreg q hin
      exact ho.elim hno (not_unm_of_isSome hmap)
    · exact rel_of_prov hb
  have hcat : ∀ q, (σc.own q ∨ scratch st1.data c.S q ∨ Wx q ∨ (st1.data.dmem.get? q).isNone) →
      InLim env clim q ∨ OutT c q ∨ Unm c.m0 q := fun q hq ↦ by
    rcases hq with hq | hq | hq | hq
    · exact .inr (prov_outT (prov_of_born (hrun.born (.inl hq))))
    · rcases scratch_split he (at2_ofT hA hAb) hA0 hr1 hq with h | h
      · exact .inr (.inl (.inl (.inr (.inl h))))
      · exact .inl (inLim_mono (fun q' hq' ↦ by
          rw [List.mem_singleton] at hq'; rw [hq']; exact hcl) h)
    · rcases hWx q hq with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (prov_outT (prov_of_born (hrun.born (.inr hq))))
  refine ⟨fun q hq ↦ hs q fun hx ↦ hq ?_, fun q hq ↦ hq.1, fun r b n hr i hi hq ↦
    hq.2 ⟨r, b, n, hr, inRange_of_lt _ hi⟩, hk.map_rt hrel, hsv⟩
  by_cases hin : InRegs env q
  · left
    obtain ⟨hno, hmap⟩ := hreg q hin
    rcases hcat q hx with h | h | h
    · exact h
    · exact absurd h hno
    · exact absurd h (not_unm_of_isSome hmap)
  · rcases hcat q hx with h | h
    · exact .inl h
    · exact .inr (.inl ⟨h, hin⟩)

end

/-! ## The state after `do_reserve_and_handle` -/

public section

variable [Kraken.Labels]

/-- **After `do_reserve_and_handle`** (`c2431`): the scalar observed, the proof (`c.pf`) in a block
`pv` with room for its `24` bytes. -/
structure P2431 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  k : MidK c g d
  ai : AtI c g d
  cv : CvAt c g
  res : ∃ (lines : Nat → BitVec 64 × Nat) (pv : VecHdr) (σc : RtState),
    RunT c lines (blk1239 c g) (observed (sp1 c) (cvM c)) c.pf pv σc d ∧
    c.pf.length + 24 ≤ pv.cap.toNat ∧
    (∀ b ∈ blk1239 c g, 0 < b.2) ∧ (blk1239 c g).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2

end

/-! ## The call -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **Without room**: the leaf of `.LBB220_291` at the count `n` that calls
`do_reserve_and_handle(&proof, len, 24)`; the call stops, or returns to `c2431` with `P2431`. -/
theorem grow_leaf (he : Entry c) (hR : ReserveSpec c.rt c.S) {n : Nat} (hn4 : n < 4)
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH (c1610k n) (P1610 c) g st (rtRel (RelC c)))
    (hn : (preAbs (sp1 c)).pending.length = n)
    (hm : Match ((c1610k n).envAt k g st.data) (w1610S n 0) st1.data)
    (hpc : Stop.Ok ((c1610k n).envAt k g st.data) k st1 (.call reserveSym c2431.i)) :
    Eventually (step1 Host.exe) (fun st2 ↦ AtStop st2 ∨
      ∃ g', At2 k c.m0 2008 (OutT c) NoH c2431 (P2431 c) g' st2 (rtRel (RelC c))) st1 := by
  obtain ⟨hfw, h432, h440, hrbx, hW⟩ := w1610_store n hn4 0 (by decide)
  obtain ⟨r8, rdi8, rdx8, rsi8, -, -⟩ := w1610_ok n hn4
  have hpa := slot_state he hA hn hm hfw hW
  have hA' := at2_ofT hA rfl
  have hP := hA.p
  set env := (c1610k n).envAt k g st.data with henv
  set g' := gOf (σCv (w1610S n 0)) env with hg'
  have hpa' : PAcc c (observed (sp1 c) (cvM c)) g' st1.data := hpa.congrL fun i hi ↦
    gCv_keep (by omega) (by omega) (by omega)
  obtain ⟨⟨lines, σc, hr⟩, hpos, hpw⟩ := hpa'.run
  obtain ⟨e1, e2, e3, e4, en, eS⟩ := he.rsp_toNat
  have hb0 : env.regions[0]? = some (c.base, 2016) := region0 hA' rfl
  have h3 := base3 hA' tabRs_pre rfl
  set T := reg c.m0 .rdx with hTe
  have hnwT : NoWrap T psSize := he.apart3.2.1
  have hT240 : (T + BitVec.ofNat 64 240).toNat = T.toNat + 240 := by
    unfold NoWrap at hnwT; simp only [psSize] at hnwT
    exact toNat_add_ofNat _ _ (by omega)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel (RelC c)) c.m0.dmem st1.data.dmem := hA.kept.trans hk1
  -- the call's registers
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ r8]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hrs1 : (rspOf st1.data).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
  have hrdi : reg st1.data .rdi = T + BitVec.ofNat 64 proofOff := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi8]
    show env.base 3 + BitVec.ofInt 64 240 = _
    rw [Env.base_eq h3]
    rfl
  obtain ⟨⟨lines0, σ0, hr0⟩, -, -⟩ := hP.pa.run
  obtain ⟨-, -, hlen⟩ := proofVec_loads h3 hr0.ps
  have hle0 : c.pf.length ≤ c.h.proof.cap.toNat := hr0.ps.2.1.1.2.2.2
  have hlt : c.pf.length < 2 ^ 64 := Nat.lt_of_le_of_lt hle0 c.h.proof.cap.isLt
  have hrsi : (reg st1.data .rsi).toNat = c.pf.length := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rsi8, hlen]
    exact toNat_ofNat_lt hlt
  have hrdx : (reg st1.data .rdx).toNat = 24 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx8]
    rfl
  -- the `RawVecInner`'s bytes are the transcript's
  have hrdiIn : ∀ p, InRange (reg st1.data .rdi) 16 p → InRange T psSize p := fun p hp ↦
    (proofVec_off hnwT (by rw [← hrdi]; exact hp)).1
  -- the call's stack
  have hstkN : (rspOf st1.data - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - 2000 - c.S := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, hrs1]; omega),
      BitVec.toNat_ofNat, hrs1, Nat.mod_eq_of_lt (by omega)]
  have hstkS : ∀ p, InRange (rspOf st1.data - BitVec.ofNat 64 c.S) (c.S + 8) p →
      scratchRet c.m0 c.n p :=
    fun p hp ↦ scratchRet_of he (by rw [hstkN]; omega) (by rw [hstkN]; omega) hp
  -- `do_reserve_and_handle`'s precondition
  have hpre : ReservePreFor 1 1 false c.rt c.S σc c.h.proof st1.data := by
    refine ⟨hpa'.k.df, hr.rtPre he hr1, (by rw [hrdi]; exact ⟨hr.ps.2.1.1.1, hr.ps.2.1.1.2.1⟩),
      (by rw [hrsi]; exact hr.ps.2.1.1.2.2.2), hr.ps.2.1.2.1, (fun h ↦ nomatch h), ⟨fun x hx ↦ ?_, ?_⟩,
      fun p ⟨x, hx, hin⟩ ho ↦ ?_, fun l hl i hi hin ↦ he.gotApart.2 l hl i hi (hrdiIn _ hin)⟩
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · show (reg st1.data .rdi).toNat + 16 ≤ 2 ^ 64
        unfold NoWrap at hnwT; simp only [psSize] at hnwT
        rw [hrdi, hT240]; omega
      · show (rspOf st1.data - BitVec.ofNat 64 c.S).toNat + (c.S + 8) ≤ 2 ^ 64
        rw [hstkN]; omega
      · exact (hr.ps.2.1.2.1 x hx).2.2
    · have hblkPos : ∀ x ∈ c.h.proof.block 1, 0 < x.2 := fun x hx ↦ vecBlock_pos (by decide) hx
      refine List.Pairwise.cons (fun x hx ↦ ?_) (List.Pairwise.cons (fun x hx ↦ ?_)
        (by unfold VecHdr.block; split <;> simp))
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact apart_of_class (P := InRange T psSize) (r := (reg st1.data .rdi, 16))
            (s := stackRegion st1.data c.S) (show 0 < 16 by decide) (by unfold stackRegion; simp only; omega)
            (fun p hp ↦ hrdiIn p hp) fun p hp hT ↦ (he.psBytes_off (.inl hT)).1 (hstkS p hp)
        · exact apart_of_class (P := InRange T psSize) (r := (reg st1.data .rdi, 16)) (s := x)
            (show 0 < 16 by decide) (hblkPos x hx) (fun p hp ↦ hrdiIn p hp)
            fun p hp hT ↦ he.ps_not_prov hT (.inr (.inr (.inr ⟨x, hx, hp⟩)))
      · exact apart_of_class (P := scratchRet c.m0 c.n) (r := stackRegion st1.data c.S) (s := x)
          (by unfold stackRegion; simp only; omega) (hblkPos x hx) (fun p hp ↦ hstkS p hp)
          fun p hp hs ↦ he.prov_off (.inr (.inr (.inr ⟨x, hx, hp⟩))) hs
    · rw [List.mem_singleton] at hx
      subst hx
      exact he.ps_not_prov (hrdiIn p hin) (prov_of_born (hr.born (.inl ho)))
  have hcv := cvM_eq (env := env) hP.pa.acc hP.pa.ai.sumsLen.1
  refine (At2.callS (Stp := AtStop) (B := c2431) (P' := P2431 c) (H' := NoH) hA hm hpc
    (hR σc c.h.proof) hpre rfl (σ := σCv (w1610S n 0)) (res := []) (resM := []) (p := 8)
    (lim := limA) (clim := reserveLim) (cp := []) (Rc := RcOfT c env) (e2431 n hn4)
    fun st2 hpost ↦ ?_).mono fun st2 h ↦ h.elim (fun h ↦ .inr ⟨_, h⟩) .inl
  have hgC : gC (σCv (w1610S n 0)) [] [] env st2.data = g' := funext fun _ ↦ rfl
  obtain ⟨σ2, pv2, hrp, -, -, -, -, -, -, -, -, -, -, -, hdf2⟩ := id hpost
  have hf := Frame.of_postRel hrp fun _ h ↦ .inr h
  -- the blocks of the run and the first claim's `mu`, across the call
  have hag : AgreeBl (blk1239 c g') st1.data.dmem st2.data.dmem :=
    hr.agree_frame hf fun b hb p hp ↦ ⟨fun hw ↦ he.block_not_stack hr hb hp (he.scratch_call hr1 hw),
      fun hg ↦ hg.elim (fun h ↦ (hr.blOff b hb p hp).2 (.inl (hrdiIn p h)))
        fun h ↦ (hr.blOff b hb p hp).2 (proofB_ps h)⟩
  have hmu : AgreeOn st1.data.dmem st2.data.dmem (BitVec.ofNat 64 (fr c 1560))
      (24 * (firstM c).mu.length) := fun i hi ↦ by
    obtain ⟨e, hlt'⟩ := mu_addr he hi
    have hst := he.frame_stack (i := 1576 + i) (by omega)
    have hpn : (c.base + BitVec.ofNat 64 (1576 + i)).toNat = c.base.toNat + (1576 + i) :=
      code88_toNat he _ (by omega)
    rw [e]
    refine hf.get_eq (fun ho ↦ (he.born_off (hr.born (.inl ho))).1 hst) (fun hs ↦ ?_)
      (fun hg ↦ ?_) (hk01.getRt (he.stack_not_rel hst) (he.stack_mapped hst))
    · rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega), hrs1, hpn] at hs
      omega
    · rcases hg with hg | hg
      · exact (he.psBytes_off (.inl (hrdiIn _ hg))).1 hst
      · exact (he.psBytes_off (proofB_ps hg)).1 hst
  obtain ⟨σ', pv, hrunT, hcapT⟩ := hr.grow he hr1 hpos hrdi hrsi hpost
  rw [hgC]
  refine ⟨callEffTab he hA rfl rfl hr hr1 (by simp [reserveLim]) (fun p hp ↦ ?_)
      (fun p hin ↦ ?_) hrp.1.2 hrp.2.2.2.1 hrp.1.1 _ _ (fun _ h ↦ .inr (.inr (.inr h))),
    fun q hq ↦ (by cases hq), fresh2_none (by decide), fun q hq ↦ (by cases hq), fun q hq ↦ ?_,
    fun a h ↦ (covered_cov (gC_gok (σCv (w1610S n 0)) [] [] env st2.data) (e2431_cov n hn4)
      (H' := NoH _) (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h),
    ⟨hpa'.k.keep (hag.of_sub fun b hb ↦ by simp [blk1239, hb]) hmu hdf2, hpa'.ai.keep hag,
      ⟨?_, ?_, ?_⟩, lines, pv, σ', hrunT, (by rw [hrdx] at hcapT; exact hcapT), hpos, hpw⟩⟩
  · -- what the call writes: the proof's `RawVecInner` (transcript `240` to `256`), its old block
    rcases hp with hp | hp
    · left
      have hp' := hp
      rw [hrdi, ProverX64V3Clmul.Runtime.inRange_iff (by
        unfold NoWrap at hnwT; simp only [psSize] at hnwT; rw [hT240]; omega), hT240] at hp'
      exact ⟨(3, 240, 264), by simp [reserveLim], T, 288, h3, by simp only; omega,
        by simp only; omega⟩
    · exact .inr (.inr hp)
  · -- a byte of the cut's regions: the entry's or the table's
    have hrb := regByteTab he hA' rfl rfl hP.tab hin
    obtain ⟨r, b, sz, hr', hin'⟩ := hin
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin'
    exact ⟨fun h ↦ h.elim hrb.1 (tab_notProofB he hA' rfl rfl hP.tab r b sz hr' i hi), hrb.2⟩
  · rw [show c2431.bounds = [alignFact 0 16] from rfl, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (c2431.regions g')[0]? = _
    rw [Cut.regions_get]
    show some (g' 17, 2016) = _
    rw [hg', gCv_keep (by decide) (by decide) (by decide)]
    show some (g 17, 2016) = _
    rw [hA.fixed.base_eq]
  · show ((wOfA (w1610S n 0) 0 432).eval env).toNat = _
    rw [h432, hcv]; rfl
  · show ((wOfA (w1610S n 0) 0 440).eval env).toNat = _
    rw [h440, hcv]; rfl
  · show ((regOf (w1610S n 0) .rbx).eval env).toNat = _
    rw [hrbx, hcv]; rfl

end

/-! ## From `2431` to `.LBB220_294` -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **After `do_reserve_and_handle`** (`c2431`): the walk's leaf at `.LBB220_294` (`c1651`), region
`8` the `24` bytes after the proof's in its new block. -/
theorem c2431_leaf (he : Entry c) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c2431 (P2431 c) g st (rtRel (RelC c)))
    (hm : Match (c2431.envAt k g st.data) w2431.S0 st1.data)
    (hpc : st1.pc = Host.addrOf (k + c1651.i)) :
    At2 k c.m0 2008 (OutT c) NoH c1651 (P1651 c) (gOf σSlot (c2431.envAt k g st.data)) st1 (rtRel (RelC c)) := by
  obtain ⟨cW, cWm⟩ := w2431_ok
  have hP := hA.p
  have hA' := at2_ofT hA rfl
  set env := c2431.envAt k g st.data with henv
  set g' := gOf σSlot env with hg'
  have hE : OnEntry c2431 := ⟨rfl, rfl⟩
  have hb0 : env.regions[0]? = some (c.base, 2016) := region0 hA' rfl
  have hregs : env.regions = entryC.regions (gE c) := regions_onEntry hA' hE
  have h3 : env.regions[3]? = some (reg c.m0 .rdx, 288) := by rw [hregs, entry_regions]; rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf cW
  have hW : ∀ p, InLim env lim0 p → scratchRet c.m0 c.n p := fun p hp ↦ lim0_stack he hb0 hp
  obtain ⟨lines, pv, σc, hrun, hroom, hpos, hpw⟩ := hP.res
  have hrun1 := hrun.stackWrite he hk1 hs1 hW
  have hag : AgreeBl (blk1239 c g) st.data.dmem st1.data.dmem := fun b hb i hi ↦
    hs1 _ fun hw ↦ he.prov_off ((hrun.blocks b hb).2 _ (inRange_of_lt _ hi)) (hW _ hw)
  have hmuL : 24 * (firstM c).mu.length = 384 := by
    rw [show (firstM c).mu = muM c from rfl, muM_length he]
  have hk' : MidK c g st1.data := hP.k.keep (hag.of_sub fun b hb ↦ by simp [blk1239, hb])
    (by rw [hmuL]; exact mu_walk he hA' rfl hm cWm) (hm.df.trans hP.k.df)
  have hai' : AtI c g st1.data := hP.ai.keep hag
  -- the proof's `Vec`, as the walk loads it
  obtain ⟨hcap, hptr, hlen⟩ := proofVec_loads h3 hrun.ps
  have hle : c.pf.length ≤ pv.cap.toNat := hrun.ps.2.1.1.2.2.2
  have hlt : c.pf.length < 2 ^ 64 := Nat.lt_of_le_of_lt hle pv.cap.isLt
  have hk : ∀ j, j < 122 → g' j = g j := fun j hj ↦ gSlot2_keep (by omega) (by omega)
  have g122 : g' 122 = pv.ptr + BitVec.ofNat 64 c.pf.length := by
    show (Sym.load 3 248 8).eval env + (Sym.load 3 256 8).eval env = _
    rw [hptr, hlen]
    rfl
  have g123 : g' 123 = BitVec.ofNat 64 c.pf.length := hlen
  have hbl : blk1239 c g' = blk1239 c g := blk1239_congr hk
  -- the new block at `st1`
  have hcap0 : pv.cap ≠ 0 := fun h0 ↦ by rw [h0] at hroom; simp at hroom
  have hblk : pv.block 1 = [(pv.ptr, 1 * pv.cap.toNat)] := by
    unfold VecHdr.block; simp only [hcap0, ↓reduceIte]
  obtain ⟨-, hmapB, hnwB⟩ := hrun1.ps.2.1.2.1 (pv.ptr, 1 * pv.cap.toNat)
    (show _ ∈ pv.block 1 by rw [hblk]; exact List.mem_singleton_self _)
  simp only [Nat.one_mul] at hmapB hnwB
  unfold NoWrap at hnwB
  have hslot : ∀ i, g' 122 + BitVec.ofNat 64 i = pv.ptr + BitVec.ofNat 64 (c.pf.length + i) :=
    fun i ↦ by rw [g122, BitVec.add_assoc, BitVec.ofNat_add]
  have hprov : ∀ i < 24, Prov c (g' 122 + BitVec.ofNat 64 i) := fun i hi ↦
    hrun.pvFrom _ ⟨_, by rw [hblk]; exact List.mem_singleton_self _, by
      rw [hslot]; exact inRange_of_lt _ (by simp only [Nat.one_mul]; omega)⟩
  have hnw : NoWrap (g' 122) 24 := by
    unfold NoWrap
    rw [g122, toNat_add_ofNat _ _ (by omega)]
    omega
  have hpre : ∀ r < 8, (c1651.regions g')[r]? = (entryC.regions (gE c))[r]? := fun r hr ↦ by
    rw [← hregs, show env.regions = c2431.regions g from rfl, Cut.regions_get, Cut.regions_get,
      show c1651.rs = rs0 ++ [(122, 24)] from rfl, show c2431.rs = rs0 from rfl,
      List.getElem?_append_left (by rw [rs0_eq]; simp; omega)]
    have hsmall : ∀ p ∈ rs0, p.1 ≤ 20 := by rw [rs0_eq]; decide
    cases h : rs0[r]? with
    | none => rfl
    | some p => simp only [Option.map_some, hk p.1 (by have := hsmall p (List.mem_of_getElem? h); omega)]
  have hfr : Fresh2 c.m0 st1.data (OutT c) c1651 g' 8 := by
    refine fresh2_new (p := 8) rfl List.mem_cons_self rfl (fun i hi ↦ ?_) hnw
      (fun r2 b2 n2 hne hr2 _ ↦ ?_) fun i hi ↦ ?_
    · rw [hslot]; exact hmapB _ (by omega)
    · rcases Nat.lt_or_ge r2 8 with hlt8 | hge
      · rw [hpre r2 hlt8] at hr2
        have hn2 : 0 < n2 := by
          have h := hr2
          rw [entry_regions] at h
          match r2, h with
          | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h => cases h; decide
        exact apart_of_bytes (by decide) hn2 fun i hi hin ↦ by
          obtain ⟨j, hj, he'⟩ := eq_add_of_inRange hin
          exact entry_not_prov he hr2 hi (by rw [he']; exact hprov j hj)
      · rw [Cut.regions_get, List.getElem?_eq_none (by
          show (rs0 ++ [(122, 24)]).length ≤ r2; rw [rs0_eq]; simp; omega)] at hr2
        cases hr2
    · rcases prov_outT (hprov i hi) with h | h
      · exact .inl h
      · exact .inr (Option.isNone_iff_eq_none.mp h)
  have hb0' : (c1651.envAt k g' st1.data).regions[0]? = some (c.base, 2016) := by
    show (c1651.regions g')[0]? = _
    rw [hpre 0 (by decide), entry_regions]
    rfl
  refine At2.nextFO (H' := NoH) hA hm hpc e1651b hfr (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    (fun a h ↦ (covered_cov (fun _ _ ↦ rfl) e1651b_cov (H := NoH g) (H' := NoH g')
      (fun _ h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h))
    ⟨hk'.congr100 fun i hi ↦ hk i (by omega), hai'.congr fun i hi ↦ hk i hi,
      ⟨(congrArg BitVec.toNat (hk 64 (by decide))).trans hP.cv.1,
        (congrArg BitVec.toNat (hk 65 (by decide))).trans hP.cv.2.1,
        (congrArg BitVec.toNat (hk 66 (by decide))).trans hP.cv.2.2⟩,
      (congrArg BitVec.toNat g123).trans (toNat_ofNat_lt hlt),
      ⟨lines, pv, σc, (by rw [hbl]; exact hrun1), hroom, g122.trans (congrArg _ g123.symm),
        (by rw [hbl]; exact hpos), (by rw [hbl]; exact hpw)⟩⟩
  · -- the slot's alias: the proof's buffer plus its length
    rw [show c1651.aliases = [(.bin .add .W64 (.load 3 248 8) (.var 123), 8, 0)] from rfl,
      List.mem_singleton] at hq
    subst hq
    have hb3 : (c1651.envAt k g' st1.data).base 3 = reg c.m0 .rdx := by
      rw [Env.base_eq (b := g' 3) (n := 288) rfl, hk 3 (by decide)]
      exact hA.fixed.regs .rdx
    have hb8 : (c1651.envAt k g' st1.data).base 8 = g' 122 := Env.base_eq (n := 24) rfl
    have hld := load_of_wordAt (env := c1651.envAt k g' st1.data) (r := 3) (off := 248)
      (by rw [hb3, BitVec.add_assoc]; rfl) hrun1.ps.2.1.1.2.1
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (c1651.envAt k g' st1.data).load 3 248 8 = _ from hld, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hb8, g122, show (c1651.envAt k g' st1.data).vars 123 = g' 123 from rfl,
      g123]
    simp [hT]
  · rw [show c1651.bounds = [alignFact 0 16] from rfl, List.mem_singleton] at hq
    subst hq
    exact align0 he hb0'

/-- **After `do_reserve_and_handle`** (`c2431`): the walk to `.LBB220_294` (`c1651`). -/
theorem c2431_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH c2431 (P2431 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (OutT c) NoH c1651 (P1651 c) g' st' (rtRel (RelC c))) st :=
  At2.walk hp hA w2431 ⟨trivial, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, c2431_leaf he hA hm hpc⟩, trivial⟩

end

/-! ## The slot -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **`.LBB220_291` at the count `n`**: the slot's store, then the leaf with room (`room_leaf`) or
`do_reserve_and_handle` (`grow_leaf`, `c2431_step`), to `c1651`, or a stop. -/
theorem slot_k (hp : Placed WitnessProve.code k) (he : Entry c) (hR : ReserveSpec c.rt c.S)
    {n : Nat} (hn4 : n < 4) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH (c1610k n) (P1610 c) g st (rtRel (RelC c)))
    (hn : (preAbs (sp1 c)).pending.length = n) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (OutT c) NoH c1651 (P1651 c) g' st' (rtRel (RelC c))) st := by
  have L0 : ∀ st1, Match ((c1610k n).envAt k g st.data) (w1610S n 0) st1.data →
      Stop.Ok ((c1610k n).envAt k g st.data) k st1 (.call reserveSym c2431.i) →
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
        ∃ g', At2 k c.m0 2008 (OutT c) NoH c1651 (P1651 c) g' st' (rtRel (RelC c))) st1 := fun st1 hm hpc ↦
    (grow_leaf he hR hn4 hA hn hm hpc).bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h))
      fun ⟨_, h⟩ ↦ (c2431_step hp he h).mono fun _ h ↦ .inr h
  have L1 : ∀ st1, Match ((c1610k n).envAt k g st.data) (w1610S n 1) st1.data →
      roomC.eval ((c1610k n).envAt k g st.data) = false →
      st1.pc = Host.addrOf (k + c1651.i) →
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
        ∃ g', At2 k c.m0 2008 (OutT c) NoH c1651 (P1651 c) g' st' (rtRel (RelC c))) st1 := fun st1 hm hc hpc ↦
    .done _ (.inr ⟨_, room_leaf he hn4 hA hn hm hc hpc⟩)
  interval_cases n
  · exact At2.walk hp hA w1610a ⟨rfl, trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ L0 st1 hm hpc,
      fun st1 ⟨hm, hc, hpc⟩ ↦ L1 st1 hm hc.1 hpc, trivial⟩
  · exact At2.walk hp hA w1610b ⟨rfl, trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ L0 st1 hm hpc,
      fun st1 ⟨hm, hc, hpc⟩ ↦ L1 st1 hm hc.1 hpc, trivial⟩
  · exact At2.walk hp hA w1610c ⟨rfl, trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ L0 st1 hm hpc,
      fun st1 ⟨hm, hc, hpc⟩ ↦ L1 st1 hm hc.1 hpc, trivial⟩
  · exact At2.walk hp hA w1610d ⟨rfl, trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ L0 st1 hm hpc,
      fun st1 ⟨hm, hc, hpc⟩ ↦ L1 st1 hm hc.1 hpc, trivial⟩

/-- **The scalar reduced into the sponge's slot; `do_reserve_and_handle` without room**
(`1610 → 1651`), from `do_reserve_and_handle`'s contract. -/
theorem add_slot {H : Call → Prop} (hH : ∀ c, H c → ReserveSpec c.rt c.S) : AddSlotStmt H := by
  intro k c g st hp he hHc hA
  have hP := hA.p
  have h124 : g 124 = BitVec.ofNat 64 (preAbs (sp1 c)).pending.length :=
    BitVec.eq_of_toNat_eq (by rw [hP.count, toNat_ofNat_lt (by have := hP.lt; omega)])
  exact slot_k hp he (hH _ hHc) hP.lt (c1610_toK he hA hP.tab h124) rfl

end

#guard_axioms add_slot

end ProverX64V3Clmul.KeccakGkr.Prove
