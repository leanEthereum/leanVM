module

public import ProverX64V3Clmul.KeccakGkr.Prove.Copy

/-!
# `Witness::prove`'s steps, in general (x86-64)

The facts from the segment on with the values the run keeps in its blocks (`PV`), and the three
kinds of step between two cuts of `prove`, each from a leaf of a walk:

- `edge_step`: a leaf at a cut, the walk's writes in the frame;
- `malloc_step`: a call of `malloc`, its result a new block of the run or null;
- `edge_stepX`, `malloc_stepX`: the same for cuts with regions past the entry's (`rs0 ++ ex`), whose
  bytes are the entry's or a block of the run (`regByte_pre` for the first eight: `regions_pre`);
- `memcpy_stepG`: a call of `memcpy`, ghosts set at its return (`memcpy_step`: none).

`PV.write`, `PV.writeB`, `PV.call`: `PV` across the function's writes and a runtime call.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (ElemsAt F192At)

@[expose] public section

variable [Kraken.Labels]

/-- The bytes of the values `vs`: `24` per element from each one's address. -/
def ValByte (vs : List (Nat × List LeanVM.Parameters.E)) (p : BitVec 64) : Prop :=
  ∃ v ∈ vs, ∃ i < 24 * v.2.length, p = BitVec.ofNat 64 v.1 + BitVec.ofNat 64 i

/-- **The facts from the segment on, with values**: `PK` with the run's blocks `bl`, each of
positive size, and the values `vs` (an address and the elements there), in the blocks. -/
structure PV (c : Call) (bl : List Region) (vs : List (Nat × List LeanVM.Parameters.E))
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pk : PK c bl g d
  pos : ∀ b ∈ bl, 0 < b.2
  vals : ∀ v ∈ vs, ElemsAt 24 (F192At fun _ ↦ True) d.dmem v.1 v.2
  inBl : ∀ p, ValByte vs p → ∃ b ∈ bl, InRange b.1 b.2 p

end

public section

variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- Values whose bytes are kept. -/
theorem vals_agree {vs : List (Nat × List LeanVM.Parameters.E)} {d d' : DataMem}
    (h : ∀ v ∈ vs, ElemsAt 24 (F192At fun _ ↦ True) d v.1 v.2)
    (hag : ∀ p, ValByte vs p → d'.get? p = d.get? p) :
    ∀ v ∈ vs, ElemsAt 24 (F192At fun _ ↦ True) d' v.1 v.2 := fun v hv ↦
  elemsE_copy (h v hv) (h v hv).1 fun i hi ↦ hag _ ⟨v, hv, i, hi, rfl⟩

/-- `PV` with other ghosts, the same at `30`, `31` and `35` to `37`. -/
theorem PV.congr {bl : List Region} {vs : List (Nat × List LeanVM.Parameters.E)}
    {g g' : Nat → BitVec 64} {d : MachineData} (h : PV c bl vs g d)
    (hk : ∀ i ∈ [30, 31, 35, 36, 37], g' i = g i) : PV c bl vs g' d :=
  ⟨h.pk.congr (hk 30 (by simp)) (hk 31 (by simp)) (hk 35 (by simp)) (hk 36 (by simp))
    (hk 37 (by simp)), h.pos, h.vals, h.inBl⟩

/-- **`PV` survives writes on the stack or in the run's blocks** that miss the segment and the
values. -/
theorem PV.writeB (he : Entry c) {bl : List Region} {vs : List (Nat × List LeanVM.Parameters.E)}
    {g : Nat → BitVec 64} {d d' : MachineData} (h : PV c bl vs g d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p ∨ ∃ b ∈ bl, InRange b.1 b.2 p)
    (hseg : ∀ p, W p → (∀ b ∈ segBl c g, ¬InRange b.1 b.2 p) ∧ ¬ValByte vs p)
    (hdf : d'.df = d.df) : PV c bl vs g d' :=
  ⟨h.pk.writeB he hk hs hW (fun p hp ↦ (hseg p hp).1) hdf, h.pos,
    vals_agree h.vals fun p hp ↦ hs p fun hw ↦ (hseg p hw).2 hp, h.inBl⟩

/-- **`PV` survives writes on the stack.** -/
theorem PV.write (he : Entry c) {bl : List Region} {vs : List (Nat × List LeanVM.Parameters.E)}
    {g : Nat → BitVec 64} {d d' : MachineData} (h : PV c bl vs g d)
    (hsg : ∀ b ∈ segBl c g, b ∈ bl) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p) (hdf : d'.df = d.df) : PV c bl vs g d' := by
  obtain ⟨lines, σc, hr⟩ := h.pk.run
  refine h.writeB he hk hs (fun p hp ↦ .inl (hW p hp)) (fun p hp ↦ ⟨fun b hb hin ↦
    he.block_not_stack hr (hsg b hb) hin (hW p hp), fun hv ↦ ?_⟩) hdf
  obtain ⟨b, hb, hin⟩ := h.inBl p hv
  exact he.block_not_stack hr hb hin (hW p hp)

/-- **`PV` survives a runtime call** from the frame that gives none of the run's blocks: `PK.call`,
the values kept, the run's blocks among the new ones. -/
theorem PV.call (he : Entry c) {bl : List Region} {vs : List (Nat × List LeanVM.Parameters.E)}
    {g : Nat → BitVec 64} {d d' : MachineData} (h : PV c bl vs g d)
    {lines : Nat → BitVec 64 × Nat} {σc : RtState} (hr : RunAt c lines bl (sp1 c) σc d)
    (hsg : ∀ b ∈ segBl c g, b ∈ bl) (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000)
    {σ2 : RtState} {G' : BitVec 64 → Prop} (hf : Frame c.rt σc σ2 (scratch d c.S) G' d d')
    (hG' : ∀ p, G' p → (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) ∧ ¬c.X.Shared lines d.dmem p ∧
      ¬PsBytes c p)
    (hGb : ∀ b ∈ bl, ∀ p, InRange b.1 b.2 p → ¬G' p)
    (hlive : ∀ b ∈ σc.live, b ∈ σ2.live ∨ (b.2 ≠ 0 ∧ ∀ p, InRange b.1 b.2 p → G' p ∧
      (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p)))
    (hnew : ∀ b ∈ σ2.live, b ∈ σc.live ∨ ∀ p, InRange b.1 b.2 p → ¬c.X.Shared lines d.dmem p)
    {bl' : List Region}
    (hbl' : ∀ b ∈ bl', b ∈ σ2.live ∧ ∀ p, InRange b.1 b.2 p →
      (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) ∧ ¬c.X.Shared lines d.dmem p ∧ ¬PsBytes c p)
    (hdisj : bl'.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) (hdf : d'.df = false)
    (hsub : ∀ b ∈ bl, b ∈ bl') (hpos : ∀ b ∈ bl', 0 < b.2) : PV c bl' vs g d' := by
  refine ⟨h.pk.call he hr hsg hr1 hf hG' (fun b hb ↦ hGb b (hsg b hb)) hlive hnew hbl' hdisj hdf, hpos,
    vals_agree h.vals fun p hv ↦ ?_, fun p hv ↦ ?_⟩
  · obtain ⟨b, hb, hin⟩ := h.inBl p hv
    obtain ⟨hno, hmap⟩ := hr.block_off hb hin
    refine hf.2.2.2.1 p fun hx ↦ ?_
    rcases hx with hx | hx | hx | hx
    · exact hno hx
    · exact he.block_not_stack hr hb hin (he.scratch_call hr1 hx)
    · exact hGb b hb p hin hx
    · exact not_isNone_of_isSome hmap hx
  · obtain ⟨b, hb, hin⟩ := h.inBl p hv
    exact ⟨b, hsub b hb, hin⟩

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **A leaf at a cut** of a walk from a cut `A` over the entry's frame, its writes in the frame:
`B`'s facts from memory kept but on the stack. -/
theorem edge_step (he : Entry c) {A B : Cut2} {PA PB : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st (rtRel (RelC c))) (hA0 : A.rs[0]? = some (17, 2016))
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hW : writesWithin S lim0 = true) (hok : edgeOkF 18 σ A B 8 S lim0 = true)
    (hcv : (A.dirty ++ lim0).all (covered σ [] A B) = true)
    (h17 : ∀ q ∈ σ, q.1 ≠ 17)
    (hB0 : B.rs[0]? = some (17, 2016)) (hBlen : B.rs.length ≤ 8) (hBal : B.aliases = [])
    (hBbd : B.bounds = [alignFact 0 16])
    (hP : Kept st.data.dmem st'.data.dmem →
      SameOutside st.data.dmem st'.data.dmem (fun p ↦ scratchRet c.m0 c.n p) →
      st'.data.df = st.data.df → PB (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 2008 (Out c) NoH B PB (gOf σ (A.envAt k g st.data)) st' (rtRel (RelC c)) := by
  have hb0 := region0 hA hA0
  refine At2.nextF (H' := NoH) hA hm hpc hok (fresh2_none hBlen)
    (fun q hq ↦ by rw [hBal] at hq; cases hq) (fun q hq ↦ ?_)
    (covered_cov (fun _ _ ↦ rfl) hcv fun a h ↦ h)
    (hP (hm.kept_ro hA.wf) ((hm.sameOutside_within hA.wf hW).mono fun p hp ↦
      lim0_stack he hb0 hp) hm.df)
  rw [hBbd, List.mem_singleton] at hq
  subst hq
  refine align0 he ?_
  show (B.regions (gOf σ (A.envAt k g st.data)))[0]? = _
  rw [Cut.regions_get, hB0]
  show some (gOf σ (A.envAt k g st.data) 17, 2016) = _
  rw [gOf_keep h17]
  show some (g 17, 2016) = _
  rw [hA.fixed.base_eq]

/-- **A call of `malloc`** of `n ≥ 8` bytes from a leaf of a walk from a cut `A` over the entry's
regions, with `PV`: at `B`, with the result in ghost `j`, null and `PV` as before, or a new block
of the run, `8`-aligned, and `PV` with it. The run's blocks keep their bytes from `A`, and the
call's stack (`scratchRet` of the entry) off the callee's keeps its bytes from the leaf. -/
theorem malloc_step (he : Entry c) (hmal : MallocSpec c.rt c.S) {A B : Cut2}
    {PA PB : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st (rtRel (RelC c))) (hA0 : A.rs[0]? = some (17, 2016))
    (hE : OnEntry A) {bl : List Region} {vs : List (Nat × List LeanVM.Parameters.E)}
    (hP : PV c bl vs g st.data) (hsg : ∀ b ∈ segBl c g, b ∈ bl)
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i))
    (hW : writesWithin S lim0 = true) (hrsp : S.reg .rsp = some (.ptr 0 8))
    {σ' : List (Nat × Sym)} {j : Nat}
    (hok : callOk2 σ' [(.rax, j)] [] A B 8 S lim0 [cstk] [] = true)
    (hcv : (A.dirty ++ lim0 ++ [cstk]).all (covered σ' (exOf [(.rax, j)] []) A B) = true)
    (hB0 : B.rs[0]? = some (17, 2016)) (hBlen : B.rs.length ≤ 8) (hBal : B.aliases = [])
    (hBbd : B.bounds = [alignFact 0 16])
    (hkeep : ∀ i ∈ [17, 30, 31, 35, 36, 37], i ≠ j ∧ ∀ q ∈ σ', q.1 ≠ i)
    (hn8 : 8 ≤ (reg st1.data .rdi).toNat)
    (hPB : ∀ d : MachineData, d.df = false →
      (∀ b ∈ bl, ∀ i < b.2,
        d.dmem.get? (b.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (b.1 + BitVec.ofNat 64 i)) →
      (∀ p, scratchRet c.m0 c.n p → ¬scratch st1.data c.S p →
        d.dmem.get? p = st1.data.dmem.get? p) →
      ((gC σ' [(.rax, j)] [] (A.envAt k g st.data) d j = 0 ∧
          PV c bl vs (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d) d) ∨
        (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d j ≠ 0 ∧
          (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d j).toNat % 8 = 0 ∧
          PV c ((gC σ' [(.rax, j)] [] (A.envAt k g st.data) d j, (reg st1.data .rdi).toNat) :: bl)
            vs (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d) d)) →
      PB (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d) d) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 k c.m0 2008 (Out c) NoH B PB
      (gC σ' [(.rax, j)] [] (A.envAt k g st.data) st2.data) st2 (rtRel (RelC c))) st1 := by
  let env := A.envAt k g st.data
  have hb0 := region0 hA hA0
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hP1 : PV c bl vs g st1.data :=
    hP.write he hsg (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hW)
      (fun p hp ↦ lim0_stack he hb0 hp) hm.df
  obtain ⟨lines, σc, hrun1⟩ := hP1.pk.run
  have hpre : RtPre c.rt c.S σc st1.data := hrun1.rtPre he hr1
  refine At2.call hA hm hpc (hmal σc) ⟨hpre, by omega, hP1.pk.df⟩ rfl (σ := σ') (res := [(.rax, j)])
    (resM := []) (p := 8) (lim := lim0) (clim := [cstk]) (cp := []) (Rc := RcOf c env) hok
    fun st2 hq ↦ ?_
  obtain ⟨⟨σ2, hpost, hres⟩, hdf2⟩ := hq
  set g' := gC σ' [(.rax, j)] [] env st2.data with hgdef
  have hg : ∀ i ∈ [17, 30, 31, 35, 36, 37], g' i = g i := fun i hi ↦
    gC_keep (hkeep i hi).2 (fun q hq ↦ by
      simp only [List.mem_singleton] at hq; subst hq; exact Ne.symm (hkeep i hi).1)
      fun q hq ↦ by cases hq
  have hgj : gC σ' [(.rax, j)] [] (A.envAt k g st.data) st2.data j = reg st2.data .rax := by
    simp [gC]
  have hlive2 : ∀ b ∈ σc.live, b ∈ σ2.live := fun b hb ↦ by
    rcases hres with ⟨-, hl⟩ | ⟨-, -, -, hl⟩ <;> rw [hl]
    · exact hb
    · exact List.mem_cons_of_mem _ hb
  have hold : ∀ b ∈ bl, b ∈ σ2.live ∧ ∀ p, InRange b.1 b.2 p →
      (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) ∧ ¬c.X.Shared lines st1.data.dmem p ∧ ¬PsBytes c p :=
    fun b hb ↦ ⟨hlive2 b (hrun1.blocks b hb).1, fun p hp ↦
      ⟨(hrun1.blocks b hb).2 p hp, hrun1.blOff b hb p hp⟩⟩
  have hPV : ∀ {bl'}, (∀ b ∈ bl', b ∈ σ2.live ∧ ∀ p, InRange b.1 b.2 p →
      (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) ∧ ¬c.X.Shared lines st1.data.dmem p ∧ ¬PsBytes c p) →
      (bl'.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) → (∀ b ∈ bl, b ∈ bl') →
      (∀ b ∈ bl', 0 < b.2) → PV c bl' vs g' st2.data := fun hbl' hdj hsub hpos ↦
    (hP1.call he hrun1 hsg hr1 (Frame.of_post hpost) (fun _ h ↦ h.elim) (fun _ _ _ _ h ↦ h)
      (fun b hb ↦ .inl (hlive2 b hb)) (hrun1.disp.new_off ⟨hpost, hres⟩) hbl' hdj hdf2 hsub hpos).congr fun i hi ↦
        hg i (List.mem_cons_of_mem _ hi)
  have hf2 := Frame.of_post hpost
  -- The stack off the callee's, from the leaf: neither the runtime's nor unmapped.
  have hagS : ∀ p, scratchRet c.m0 c.n p → ¬scratch st1.data c.S p →
      st2.data.dmem.get? p = st1.data.dmem.get? p := fun p hp hns ↦
    hf2.2.2.2.1 p fun hx ↦ by
      rcases hx with hx | hx | hx | hx
      · rcases hrun1.frame.2.2.2.2.1 p hx with h | h | h
        · exact he.rt.2.2.2.1 p hp h
        · exact not_isNone_of_isSome (he.stack_mapped hp) h
        · exact (he.oldLine_off h).1 hp
      · exact hns hx
      · exact hx
      · exact not_isNone_of_isSome (hrun1.stackMapped he hp) hx
  -- The run's blocks: off the walk's writes (the stack) and the callee's frame.
  have hagB : ∀ b ∈ bl, ∀ i < b.2, st2.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦ by
    have hin := inRange_of_lt b.1 hi
    obtain ⟨hno, hmap⟩ := hrun1.block_off hb hin
    rw [hf2.2.2.2.1 _ fun hx ↦ ?_]
    · exact (hm.sameOutside_within hA.wf hW) _ fun hl ↦
        he.block_not_stack hrun1 hb hin (lim0_stack he hb0 hl)
    · rcases hx with hx | hx | hx | hx
      · exact hno hx
      · exact he.block_not_stack hrun1 hb hin (he.scratch_call hr1 hx)
      · exact hx
      · exact not_isNone_of_isSome hmap hx
  refine ⟨callEff_rt he hA hA0 hrun1 hr1
      (List.mem_singleton_self _) (Wx := fun _ ↦ False) (fun _ h ↦ h.elim)
      (fun p hp ↦ .inl (regByte he hA hE hp)) hpost.1.2
      hpost.2.2.2.1 hpost.1.1 _ _,
    fun q hq ↦ (by cases hq), fresh2_none hBlen, fun q hq ↦ (by rw [hBal] at hq; cases hq),
    fun q hq ↦ ?_, fun a h ↦ (covered_cov (gC_gok σ' [(.rax, j)] [] env st2.data) hcv
      (H' := NoH g') (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h),
    hPB _ hdf2 hagB hagS ?_⟩
  · rw [hBbd, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (B.regions g')[0]? = _
    rw [Cut.regions_get, hB0]
    show some (g' 17, 2016) = _
    rw [hg 17 (by simp), hA.fixed.base_eq]
  · rw [hgj]
    rcases hres with ⟨h0, hl⟩ | ⟨hne, hh, hal, hl⟩
    · exact .inl ⟨h0, hPV hold hP1.pk.disj (fun _ h ↦ h) hP1.pos⟩
    · set n := (reg st1.data .rdi).toNat
      have hnew : ∀ p, InRange (reg st2.data .rax) n p →
          (σc.own p ∨ (st1.data.dmem.get? p).isNone) := fun p hp ↦ by
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
        exact (hh.2.2 i hi).1.imp_right fun h ↦ h.elim id fun h ↦ h.elim
      refine .inr ⟨hne, by have := hal 3 (by decide) hn8; simpa using this,
        hPV (fun b hb ↦ ?_) (List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hP1.pk.disj⟩)
          (fun b hb ↦ List.mem_cons_of_mem _ hb) (fun b hb ↦ ?_)⟩
      · rcases List.mem_cons.mp hb with rfl | hb
        · refine ⟨by rw [hl]; exact List.mem_cons_self, fun p hp ↦ ?_⟩
          exact ⟨hrun1.born (hnew p hp), hrun1.off_of_born he (hnew p hp)⟩
        · exact hold b hb
      · -- the new block is apart from the run's: its bytes were the runtime's or unmapped.
        refine apart_of_bytes (by omega) (hP1.pos b hb) fun i hi hin ↦ ?_
        obtain ⟨hno, hmap⟩ := hrun1.block_off hb (inRange_of_lt _ hi)
        rcases hnew _ hin with h | h
        · exact hno h
        · exact not_isNone_of_isSome hmap h
      · rcases List.mem_cons.mp hb with rfl | hb
        · show 0 < n; omega
        · exact hP1.pos b hb

/-! ## Cuts with regions past the entry's -/

omit [Host] in
theorem lt_rs0_of_getElem? {r j n : Nat} (h : rs0[r]? = some (j, n)) : r < rs0.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-- **A cut whose regions start with the entry's** (`A.rs = rs0 ++ ex`, the entry's labels): its
first eight regions are the entry's. -/
theorem regions_pre {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) {ex : List (Nat × Nat)} (hrs : A.rs = rs0 ++ ex)
    (hlab : A.labels = entryC.labels) {r : Nat} (hr : r < 8) :
    (A.envAt k g st.data).regions[r]? = (entryC.regions (gE c))[r]? := by
  have hlab' : ∀ l r, entryC.labels.lookup l = some r →
      (A.envAt k g st.data).base r = (Kraken.Labels.label! l).toBitVec := fun l r h ↦
    hA.m.labels l r (by show A.labels.lookup l = _; rw [hlab]; exact h)
  have hreg : (A.envAt k g st.data).regions = A.regions g := rfl
  have hb : ∀ r j n, rs0[r]? = some (j, n) → (A.envAt k g st.data).base r = g j := fun r j n h ↦ by
    rw [Env.base_eq (b := g j) (n := n)]
    rw [hreg, Cut.regions_get, hrs, List.getElem?_append_left (lt_rs0_of_getElem? h), h]
    rfl
  have h18 := (hb 5 18 8 rfl).symm.trans (hlab' (gotLabel "malloc") 5 (by rw [entryLabels_eq]; rfl))
  have h19 := (hb 6 19 8 rfl).symm.trans (hlab' (gotLabel "memcpy") 6 (by rw [entryLabels_eq]; rfl))
  have h20 := (hb 7 20 8 rfl).symm.trans (hlab' (gotLabel "free") 7 (by rw [entryLabels_eq]; rfl))
  have hmap : (rs0.map fun p ↦ (g p.1, p.2)) = rs0.map fun p ↦ (gE c p.1, p.2) := by
    rw [rs0_eq]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hA.fixed.base_eq]; rfl
    · rw [hA.fixed.regs]; rfl
    · rw [hA.fixed.regs]; rfl
    · rw [hA.fixed.regs]; rfl
    · rw [hA.fixed.regs]; rfl
    · rw [h18]; rfl
    · rw [h19]; rfl
    · rw [h20]; rfl
  rw [hreg]
  show (A.rs.map fun p ↦ (g p.1, p.2))[r]? = (entryC.rs.map fun p ↦ (gE c p.1, p.2))[r]?
  rw [hrs, show entryC.rs = rs0 from rfl, List.map_append,
    List.getElem?_append_left (by rw [List.length_map, rs0_eq]; exact hr), hmap]

/-- **A byte of one of the entry's regions** of a cut whose regions start with the entry's: no outer
memory, data memory at the entry. -/
theorem regByte_pre (he : Entry c) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) {ex : List (Nat × Nat)} (hrs : A.rs = rs0 ++ ex)
    (hlab : A.labels = entryC.labels) {r : Nat} (hr : r < 8) {b : BitVec 64} {n : Nat}
    (hb : (A.envAt k g st.data).regions[r]? = some (b, n)) {p : BitVec 64} (hp : InRange b n p) :
    ¬Out c p ∧ (c.m0.dmem.get? p).isSome := by
  rw [regions_pre hA hrs hlab hr] at hb
  obtain ⟨-, hmap, hno⟩ := he.regions_clean hb
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
  exact ⟨hno i hi, hmap i hi⟩

/-- **A byte of a cut's regions**, the cut's regions starting with the entry's: the entry's (no outer
memory, data memory at the entry), or in a region from `8` on. -/
theorem regByte_split (he : Entry c) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) {ex : List (Nat × Nat)} (hrs : A.rs = rs0 ++ ex)
    (hlab : A.labels = entryC.labels) {p : BitVec 64} (hp : InRegs (A.envAt k g st.data) p) :
    (¬Out c p ∧ (c.m0.dmem.get? p).isSome) ∨ ∃ r b n, 8 ≤ r ∧
      (A.envAt k g st.data).regions[r]? = some (b, n) ∧ InRange b n p := by
  obtain ⟨r, b, n, hb, hin⟩ := hp
  by_cases hr : r < 8
  · exact .inl (regByte_pre he hA hrs hlab hr hb hin)
  · exact .inr ⟨r, b, n, by omega, hb, hin⟩

/-- **A leaf at a cut**, `edge_step` for cuts with regions past the entry's: the leaf's writes in
the ranges `lim`, `B`'s new regions from `p` on fresh (`hfr`), its aliases and bounds past the
frame's alignment given; `B`'s facts from memory kept but in `lim`. -/
theorem edge_stepX (he : Entry c) {A B : Cut2} {PA PB : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st (rtRel (RelC c)))
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat}
    {lim : List (Nat × Nat × Nat)}
    (hW : writesWithin S lim = true) (hok : edgeOkF 18 σ A B p S lim = true)
    (hcv : (A.dirty ++ lim).all (covered σ [] A B) = true)
    (h17 : ∀ q ∈ σ, q.1 ≠ 17) (hB0 : B.rs[0]? = some (17, 2016))
    (hfr : Fresh2 c.m0 st'.data (Out c) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    {bnds : List (Sym × Nat)} (hBbd : B.bounds = alignFact 0 16 :: bnds)
    (hbd : ∀ q ∈ bnds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : Kept st.data.dmem st'.data.dmem →
      SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) lim) →
      st'.data.df = st.data.df → PB (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 2008 (Out c) NoH B PB (gOf σ (A.envAt k g st.data)) st' (rtRel (RelC c)) := by
  refine At2.nextF (H' := NoH) hA hm hpc hok hfr hal (fun q hq ↦ ?_)
    (covered_cov (fun _ _ ↦ rfl) hcv fun a h ↦ h)
    (hP (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hW) hm.df)
  rw [hBbd] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · refine align0 he ?_
    show (B.regions (gOf σ (A.envAt k g st.data)))[0]? = _
    rw [Cut.regions_get, hB0]
    show some (gOf σ (A.envAt k g st.data) 17, 2016) = _
    rw [gOf_keep h17]
    show some (g 17, 2016) = _
    rw [hA.fixed.base_eq]
  · exact hbd q hq

/-- **A call of `malloc`**, `malloc_step` for cuts with regions past the entry's: each byte of `A`'s
regions the entry's or in a block of the run (`hreg`, from `regByte_split`); `B`'s regions from `pB`
on fresh (none, `hBlen`), its aliases given (`hal`). -/
theorem malloc_stepX (he : Entry c) (hmal : MallocSpec c.rt c.S) {A B : Cut2}
    {PA PB : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st (rtRel (RelC c))) (hA0 : A.rs[0]? = some (17, 2016))
    {bl : List Region} {vs : List (Nat × List LeanVM.Parameters.E)}
    (hP : PV c bl vs g st.data) (hsg : ∀ b ∈ segBl c g, b ∈ bl)
    (hreg : ∀ p, InRegs (A.envAt k g st.data) p → (¬Out c p ∧ (c.m0.dmem.get? p).isSome) ∨
      ∃ b ∈ bl, InRange b.1 b.2 p)
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i))
    (hW : writesWithin S lim0 = true) (hrsp : S.reg .rsp = some (.ptr 0 8))
    {σ' : List (Nat × Sym)} {j pB : Nat}
    (hok : callOk2 σ' [(.rax, j)] [] A B pB S lim0 [cstk] [] = true)
    (hcv : (A.dirty ++ lim0 ++ [cstk]).all (covered σ' (exOf [(.rax, j)] []) A B) = true)
    (hB0 : B.rs[0]? = some (17, 2016)) (hBlen : B.rs.length ≤ pB)
    (hal : ∀ st2 : MachineState, ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gC σ' [(.rax, j)] [] (A.envAt k g st.data) st2.data) st2.data) =
      (B.envAt k (gC σ' [(.rax, j)] [] (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
        BitVec.ofInt 64 q.2.2)
    (hBbd : B.bounds = [alignFact 0 16])
    (hkeep : ∀ i ∈ [17, 30, 31, 35, 36, 37], i ≠ j ∧ ∀ q ∈ σ', q.1 ≠ i)
    (hn8 : 8 ≤ (reg st1.data .rdi).toNat)
    (hPB : ∀ d : MachineData, d.df = false →
      (∀ b ∈ bl, ∀ i < b.2,
        d.dmem.get? (b.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (b.1 + BitVec.ofNat 64 i)) →
      (∀ p, scratchRet c.m0 c.n p → ¬scratch st1.data c.S p →
        d.dmem.get? p = st1.data.dmem.get? p) →
      ((gC σ' [(.rax, j)] [] (A.envAt k g st.data) d j = 0 ∧
          PV c bl vs (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d) d) ∨
        (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d j ≠ 0 ∧
          (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d j).toNat % 8 = 0 ∧
          PV c ((gC σ' [(.rax, j)] [] (A.envAt k g st.data) d j, (reg st1.data .rdi).toNat) :: bl)
            vs (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d) d)) →
      PB (gC σ' [(.rax, j)] [] (A.envAt k g st.data) d) d) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 k c.m0 2008 (Out c) NoH B PB
      (gC σ' [(.rax, j)] [] (A.envAt k g st.data) st2.data) st2 (rtRel (RelC c))) st1 := by
  let env := A.envAt k g st.data
  have hb0 := region0 hA hA0
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hP1 : PV c bl vs g st1.data :=
    hP.write he hsg (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hW)
      (fun p hp ↦ lim0_stack he hb0 hp) hm.df
  obtain ⟨lines, σc, hrun1⟩ := hP1.pk.run
  have hpre : RtPre c.rt c.S σc st1.data := hrun1.rtPre he hr1
  refine At2.call hA hm hpc (hmal σc) ⟨hpre, by omega, hP1.pk.df⟩ rfl (σ := σ') (res := [(.rax, j)])
    (resM := []) (p := pB) (lim := lim0) (clim := [cstk]) (cp := []) (Rc := RcOf c env) hok
    fun st2 hq ↦ ?_
  obtain ⟨⟨σ2, hpost, hres⟩, hdf2⟩ := hq
  set g' := gC σ' [(.rax, j)] [] env st2.data with hgdef
  have hg : ∀ i ∈ [17, 30, 31, 35, 36, 37], g' i = g i := fun i hi ↦
    gC_keep (hkeep i hi).2 (fun q hq ↦ by
      simp only [List.mem_singleton] at hq; subst hq; exact Ne.symm (hkeep i hi).1)
      fun q hq ↦ by cases hq
  have hgj : gC σ' [(.rax, j)] [] (A.envAt k g st.data) st2.data j = reg st2.data .rax := by
    simp [gC]
  have hlive2 : ∀ b ∈ σc.live, b ∈ σ2.live := fun b hb ↦ by
    rcases hres with ⟨-, hl⟩ | ⟨-, -, -, hl⟩ <;> rw [hl]
    · exact hb
    · exact List.mem_cons_of_mem _ hb
  have hold : ∀ b ∈ bl, b ∈ σ2.live ∧ ∀ p, InRange b.1 b.2 p →
      (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) ∧ ¬c.X.Shared lines st1.data.dmem p ∧ ¬PsBytes c p :=
    fun b hb ↦ ⟨hlive2 b (hrun1.blocks b hb).1, fun p hp ↦
      ⟨(hrun1.blocks b hb).2 p hp, hrun1.blOff b hb p hp⟩⟩
  have hPV : ∀ {bl'}, (∀ b ∈ bl', b ∈ σ2.live ∧ ∀ p, InRange b.1 b.2 p →
      (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) ∧ ¬c.X.Shared lines st1.data.dmem p ∧ ¬PsBytes c p) →
      (bl'.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) → (∀ b ∈ bl, b ∈ bl') →
      (∀ b ∈ bl', 0 < b.2) → PV c bl' vs g' st2.data := fun hbl' hdj hsub hpos ↦
    (hP1.call he hrun1 hsg hr1 (Frame.of_post hpost) (fun _ h ↦ h.elim) (fun _ _ _ _ h ↦ h)
      (fun b hb ↦ .inl (hlive2 b hb)) (hrun1.disp.new_off ⟨hpost, hres⟩) hbl' hdj hdf2 hsub hpos).congr fun i hi ↦
        hg i (List.mem_cons_of_mem _ hi)
  have hf2 := Frame.of_post hpost
  have hagS : ∀ p, scratchRet c.m0 c.n p → ¬scratch st1.data c.S p →
      st2.data.dmem.get? p = st1.data.dmem.get? p := fun p hp hns ↦
    hf2.2.2.2.1 p fun hx ↦ by
      rcases hx with hx | hx | hx | hx
      · rcases hrun1.frame.2.2.2.2.1 p hx with h | h | h
        · exact he.rt.2.2.2.1 p hp h
        · exact not_isNone_of_isSome (he.stack_mapped hp) h
        · exact (he.oldLine_off h).1 hp
      · exact hns hx
      · exact hx
      · exact not_isNone_of_isSome (hrun1.stackMapped he hp) hx
  have hagB : ∀ b ∈ bl, ∀ i < b.2, st2.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦ by
    have hin := inRange_of_lt b.1 hi
    obtain ⟨hno, hmap⟩ := hrun1.block_off hb hin
    rw [hf2.2.2.2.1 _ fun hx ↦ ?_]
    · exact (hm.sameOutside_within hA.wf hW) _ fun hl ↦
        he.block_not_stack hrun1 hb hin (lim0_stack he hb0 hl)
    · rcases hx with hx | hx | hx | hx
      · exact hno hx
      · exact he.block_not_stack hrun1 hb hin (he.scratch_call hr1 hx)
      · exact hx
      · exact not_isNone_of_isSome hmap hx
  refine ⟨callEff_rt he hA hA0 hrun1 hr1
      (List.mem_singleton_self _) (Wx := fun _ ↦ False) (fun _ h ↦ h.elim)
      (fun p hp ↦ (hreg p hp).imp_right fun h ↦ ⟨h, fun h' ↦ h'.elim⟩) hpost.1.2
      hpost.2.2.2.1 hpost.1.1 _ _,
    fun q hq ↦ (by cases hq), fresh2_none hBlen, hal st2,
    fun q hq ↦ ?_, fun a h ↦ (covered_cov (gC_gok σ' [(.rax, j)] [] env st2.data) hcv
      (H' := NoH g') (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h),
    hPB _ hdf2 hagB hagS ?_⟩
  · rw [hBbd, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (B.regions g')[0]? = _
    rw [Cut.regions_get, hB0]
    show some (g' 17, 2016) = _
    rw [hg 17 (by simp), hA.fixed.base_eq]
  · rw [hgj]
    rcases hres with ⟨h0, hl⟩ | ⟨hne, hh, hal8, hl⟩
    · exact .inl ⟨h0, hPV hold hP1.pk.disj (fun _ h ↦ h) hP1.pos⟩
    · set n := (reg st1.data .rdi).toNat
      have hnew : ∀ p, InRange (reg st2.data .rax) n p →
          (σc.own p ∨ (st1.data.dmem.get? p).isNone) := fun p hp ↦ by
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
        exact (hh.2.2 i hi).1.imp_right fun h ↦ h.elim id fun h ↦ h.elim
      refine .inr ⟨hne, by have := hal8 3 (by decide) hn8; simpa using this,
        hPV (fun b hb ↦ ?_) (List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hP1.pk.disj⟩)
          (fun b hb ↦ List.mem_cons_of_mem _ hb) (fun b hb ↦ ?_)⟩
      · rcases List.mem_cons.mp hb with rfl | hb
        · refine ⟨by rw [hl]; exact List.mem_cons_self, fun p hp ↦ ?_⟩
          exact ⟨hrun1.born (hnew p hp), hrun1.off_of_born he (hnew p hp)⟩
        · exact hold b hb
      · refine apart_of_bytes (by omega) (hP1.pos b hb) fun i hi hin ↦ ?_
        obtain ⟨hno, hmap⟩ := hrun1.block_off hb (inRange_of_lt _ hi)
        rcases hnew _ hin with h | h
        · exact hno h
        · exact not_isNone_of_isSome hmap h
      · rcases List.mem_cons.mp hb with rfl | hb
        · show 0 < n; omega
        · exact hP1.pos b hb

/-- **A call of `memcpy`** from a leaf `st1` of a cut `A` whose regions are the entry's or blocks of
the run, the destination in a block region only in `clim` (RSP `2000` below the entry's, the walk's
writes in the frame), with `PK` at `A`: the destination's bytes in the
frame above the callee's stack and in the ranges `clim`, or in a block of the run off the segment
and the values; to `B`, the cut of `memcpy`'s return, with `PB`, given `PV` after the call and the
copy. -/
theorem memcpy_stepG (he : Entry c) (hmc : MemcpySpec c.S) {A B : Cut2}
    {PA PB : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st (rtRel (RelC c))) (hA0 : A.rs[0]? = some (17, 2016))
    {bl : List Region} {vs : List (Nat × List LeanVM.Parameters.E)}
    (hP : PV c bl vs g st.data) (hsg : ∀ b ∈ segBl c g, b ∈ bl)
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" B.i))
    (hW : writesWithin S lim0 = true) (hrsp : S.reg .rsp = some (.ptr 0 8))
    {clim : List (Nat × Nat × Nat)} (hcl : cstk ∈ clim)
    (hreg : ∀ p, InRegs (A.envAt k g st.data) p → (¬Out c p ∧ (c.m0.dmem.get? p).isSome) ∨
      ((∃ b ∈ bl, InRange b.1 b.2 p) ∧
        (InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat p →
          InLim (A.envAt k g st.data) clim p)))
    {σ : List (Nat × Sym)} {pB : Nat} (hok : callOk2 σ [] [] A B pB S lim0 clim [] = true)
    (hcv : (A.dirty ++ lim0 ++ clim).all (covered σ (exOf [] []) A B) = true)
    (hkeep : ∀ i ∈ [17, 30, 31, 35, 36, 37], ∀ q ∈ σ, q.1 ≠ i)
    (hB0 : B.rs[0]? = some (17, 2016)) (hBlen : B.rs.length ≤ pB) (hBal : B.aliases = [])
    (hBbd : B.bounds = [alignFact 0 16]) (hpre : MemcpyPre st1.data)
    (hD : ∀ p, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat p →
      (InLim (A.envAt k g st.data) clim p ∧ InRange (c.base + BitVec.ofNat 64 16) 2000 p) ∨
      ((∃ b ∈ bl, InRange b.1 b.2 p) ∧ (∀ b ∈ segBl c g, ¬InRange b.1 b.2 p) ∧ ¬ValByte vs p))
    (hPB : ∀ d : MachineData, PV c bl vs (gC σ [] [] (A.envAt k g st.data) d) d →
      (∀ i < (reg st1.data .rdx).toNat, d.dmem.get? (reg st1.data .rdi + BitVec.ofNat 64 i) =
        st1.data.dmem.get? (reg st1.data .rsi + BitVec.ofNat 64 i)) →
      SameOutside st1.data.dmem d.dmem
        (fun p ↦ InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat p ∨ scratch st1.data c.S p) →
      PB (gC σ [] [] (A.envAt k g st.data) d) d) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k c.m0 2008 (Out c) NoH B PB (gC σ [] [] (A.envAt k g st.data) st2.data) st2 (rtRel (RelC c))) st1 := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  let env := A.envAt k g st.data
  have hb0 := region0 hA hA0
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hP1 : PV c bl vs g st1.data :=
    hP.write he hsg (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hW)
      (fun p hp ↦ lim0_stack he hb0 hp) hm.df
  obtain ⟨lines, σc, hrun1⟩ := hP1.pk.run
  have hg : ∀ d2, ∀ i ∈ [17, 30, 31, 35, 36, 37], gC σ [] [] env d2 i = g i := fun _ i hi ↦
    gC_keep (hkeep i hi) (fun _ h ↦ by cases h) fun _ h ↦ by cases h
  have hrs1 : (rspOf st1.data).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
  have hb16 : (c.base + BitVec.ofNat 64 16).toNat = c.base.toNat + 16 :=
    toNat_add_ofNat _ _ (by omega)
  -- The destination: on the call's stack above the callee's, or in a block of the run.
  have hdst : ∀ p, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat p →
      (scratchRet c.m0 c.n p ∨ ∃ b ∈ bl, InRange b.1 b.2 p) ∧
        ((∀ b ∈ segBl c g, ¬InRange b.1 b.2 p) ∧ ¬ValByte vs p) ∧ ¬scratch st1.data c.S p :=
      fun p hp ↦ by
    rcases hD p hp with ⟨-, hf⟩ | ⟨⟨b, hb, hin⟩, hseg⟩
    · rw [inRange_iff (by rw [hb16]; omega), hb16] at hf
      have hst : scratchRet c.m0 c.n p := by rw [he.stack_iff]; omega
      refine ⟨.inl hst, ⟨fun b hb hin ↦ he.block_not_stack hrun1 (hsg b hb) hin hst, fun hv ↦ ?_⟩,
        fun hs ↦ ?_⟩
      · obtain ⟨b, hb, hin⟩ := hP1.inBl p hv
        exact he.block_not_stack hrun1 hb hin hst
      rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)] at hs
      omega
    · exact ⟨.inr ⟨b, hb, hin⟩, hseg, fun hs ↦
        he.block_not_stack hrun1 hb hin (he.scratch_call hr1 hs)⟩
  refine At2.call hA hm hpc hmc ⟨hpre, (hrun1.rtPre he hr1).1, hP1.pk.df⟩ rfl (σ := σ)
    (res := []) (resM := []) (p := pB) (lim := lim0) (clim := clim) (cp := []) (Rc := RcOf c env)
    hok fun st2 hq ↦ ?_
  obtain ⟨hpost, hdf2⟩ := hq
  obtain ⟨hsame, hcopy, hsv, hk⟩ := memcpy_post hpost
  refine ⟨callEff_rt he hA hA0 hrun1 hr1 hcl
      (Wx := InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat) (fun p hp ↦ ?_) hreg
      (Gr := fun _ ↦ False) (fun p _ h ↦ hk p h) (hsame.mono fun p hp ↦ hp.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inl h)) hsv _ _,
    fun q hq ↦ (by cases hq), fresh2_none hBlen, fun q hq ↦ (by rw [hBal] at hq; cases hq),
    fun q hq ↦ ?_, fun a h ↦ (covered_cov (gC_gok σ [] [] env st2.data) hcv
      (H' := NoH (gC σ [] [] env st2.data)) (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h),
    ?_⟩
  · rcases hD p hp with h | h
    · exact .inl h.1
    · exact .inr (.inl h.1)
  · rw [hBbd, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (B.regions (gC σ [] [] env st2.data))[0]? = _
    rw [Cut.regions_get, hB0]
    show some (gC σ [] [] env st2.data 17, 2016) = _
    rw [hg _ 17 (by simp), hA.fixed.base_eq]
  · refine hPB st2.data ((hP1.writeB he hk hsame (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      (hdf2.trans hP1.pk.df.symm)).congr fun i hi ↦ hg _ i (List.mem_cons_of_mem _ hi)) (fun i hi ↦ hcopy i hi (hdst _ (inRange_of_lt _ hi)).2.2
        (hpre.2.2.1 i hi)) hsame
    · rcases hp with hp | hp
      · exact (hdst p hp).1
      · exact .inl (he.scratch_call hr1 hp)
    · rcases hp with hp | hp
      · exact (hdst p hp).2.1
      · refine ⟨fun b hb hin ↦ he.block_not_stack hrun1 (hsg b hb) hin (he.scratch_call hr1 hp),
          fun hv ↦ ?_⟩
        obtain ⟨b, hb, hin⟩ := hP1.inBl p hv
        exact he.block_not_stack hrun1 hb hin (he.scratch_call hr1 hp)


/-- **`memcpy_stepG` with no ghost set**: the ghosts kept, `B`'s new regions from `8` on. -/
theorem memcpy_step (he : Entry c) (hmc : MemcpySpec c.S) {A B : Cut2}
    {PA PB : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st (rtRel (RelC c))) (hA0 : A.rs[0]? = some (17, 2016))
    {bl : List Region} {vs : List (Nat × List LeanVM.Parameters.E)}
    (hP : PV c bl vs g st.data) (hsg : ∀ b ∈ segBl c g, b ∈ bl)
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" B.i))
    (hW : writesWithin S lim0 = true) (hrsp : S.reg .rsp = some (.ptr 0 8))
    {clim : List (Nat × Nat × Nat)} (hcl : cstk ∈ clim)
    (hreg : ∀ p, InRegs (A.envAt k g st.data) p → (¬Out c p ∧ (c.m0.dmem.get? p).isSome) ∨
      ((∃ b ∈ bl, InRange b.1 b.2 p) ∧
        (InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat p →
          InLim (A.envAt k g st.data) clim p)))
    (hok : callOk2 [] [] [] A B 8 S lim0 clim [] = true)
    (hcv : (A.dirty ++ lim0 ++ clim).all (covered [] (exOf [] []) A B) = true)
    (hB0 : B.rs[0]? = some (17, 2016)) (hBlen : B.rs.length ≤ 8) (hBal : B.aliases = [])
    (hBbd : B.bounds = [alignFact 0 16]) (hpre : MemcpyPre st1.data)
    (hD : ∀ p, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat p →
      (InLim (A.envAt k g st.data) clim p ∧ InRange (c.base + BitVec.ofNat 64 16) 2000 p) ∨
      ((∃ b ∈ bl, InRange b.1 b.2 p) ∧ (∀ b ∈ segBl c g, ¬InRange b.1 b.2 p) ∧ ¬ValByte vs p))
    (hPB : ∀ d : MachineData, PV c bl vs g d →
      (∀ i < (reg st1.data .rdx).toNat, d.dmem.get? (reg st1.data .rdi + BitVec.ofNat 64 i) =
        st1.data.dmem.get? (reg st1.data .rsi + BitVec.ofNat 64 i)) →
      SameOutside st1.data.dmem d.dmem
        (fun p ↦ InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat p ∨ scratch st1.data c.S p) →
      PB g d) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 k c.m0 2008 (Out c) NoH B PB g st2 (rtRel (RelC c))) st1 := by
  have hg : ∀ d, gC [] [] [] (A.envAt k g st.data) d = g := fun _ ↦ funext fun _ ↦ rfl
  refine (memcpy_stepG he hmc hA hA0 hP hsg hm hpc hW hrsp hcl hreg hok hcv
    (fun _ _ _ h ↦ by cases h) hB0 hBlen hBal hBbd hpre hD fun d hV hc hs ↦ ?_).mono
    fun st2 h ↦ by rwa [hg] at h
  rw [hg] at hV ⊢
  exact hPB d hV hc hs

end

end ProverX64V3Clmul.KeccakGkr.Prove
