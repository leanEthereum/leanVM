module

public import ProverAsm.Transcript.X64Tier.SampleVec.Loop
public import ProverAsm.Heavy

/-!
# `ProverState::sample_vec` on x86-64

**`sampleVec_spec`**: `sample_vec`, placed anywhere in the program, with `malloc` and `duplex`
meeting their contracts, meets `CallSpec`: it returns as `CallPost` or stops, and only on an
allocation failure (`sampleVec_run`). `capacity_overflow` is dead below `CallPre`'s `n < 2^58` (`edgeE`); the
only other stop is `handle_error` after a null `malloc` (`edgeM`).

The loop's edges: `edgeS` (setup to the head), `edgeH` (the head: a waiting challenge copied, or
`duplex` called), `edgeD` (after `duplex`: its challenge copied), and `loop_spec`.
-/

namespace ProverAsm.Transcript.X64Tier.SampleVec

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Transcript.ProverStateSampleVec
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverAsm.Statement.Commit.X64 (sampledN)

set_option Elab.async false

public section

variable [Host] {k : Nat} {rt : Runtime} {Sm N : Nat} {σ : RtState} {sp : Sponge}
  {pf : List UInt8} {os : List (List UInt8)} {ph : PsHeap} {m0 : MachineData}

omit [Host] in
theorem σC_keep {j : Nat} (hj : j < 28 ∨ 31 < j) : ∀ q ∈ σC, q.1 ≠ j := by
  intro q hq
  simp only [σC, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp only <;> omega

omit [Host] in
theorem σD_keep {j : Nat} (hj : j < 28 ∨ 31 < j) : ∀ q ∈ σD, q.1 ≠ j := by
  intro q hq
  simp only [σD, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp only <;> omega

omit [Host] in
theorem σS_keep {j : Nat} (hj : j < 28 ∨ 31 < j) : ∀ q ∈ σS, q.1 ≠ j := by
  intro q hq
  simp only [σS, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp only <;> omega

/-! ## The setup -/

/-- **To the loop's head**: `n` elements left, the first next, the transcript's tag in RAX. -/
theorem edgeS (h : CallPre rt N σ sp pf os ph m0) (hN : frameSize ≤ N) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out N σ m0) NoH sC (PS rt Sm N σ sp m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k m0 frameSize (Out N σ m0) (Hh m0) hC (PH rt Sm N σ sp m0) g' st' (rtRel σ.own)) st := by
  obtain ⟨hlab, hmal, hne, hfs⟩ := hA.p
  have hvars : (sC.envAt k g st.data).vars = g := rfl
  refine At2.walk hp hA wS ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hreg : (sC.envAt k g st.data).regions = _ := regions_base (c := sC.toCut) rfl
  have hso := hm.sameOutside_within hA.wf (edgeOkF_writes ok_wS.1)
  have hk := hm.kept_ro hA.wf
  have hfr : ∀ a, InLim (sC.envAt k g st.data) lim0 a → Frame m0 a :=
    fun a h' ↦ lim0_frame (by rw [hreg]; rfl) hA.fixed.base h'
  have hmal' := hmal.step hk hm.df hso fun a h' ↦ .inl (hfr a h')
  have hkeep : ∀ j, j < 28 ∨ 31 < j → gOf σS (sC.envAt k g st.data) j = g j :=
    fun j hj ↦ gOf_keep (σS_keep hj)
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have h28 : gOf σS (sC.envAt k g st.data) 28 = reg m0 .rdx :=
    ((gOf_given (σ := σS) (j := 28) rfl).trans rfl).trans h3
  have h29 : gOf σS (sC.envAt k g st.data) 29 = BitVec.ofNat 64 0 :=
    (gOf_given (σ := σS) (j := 29) rfl).trans rfl
  have h30 : gOf σS (sC.envAt k g st.data) 30 = g 21 := (gOf_given (σ := σS) (j := 30) rfl).trans rfl
  have h31 : gOf σS (sC.envAt k g st.data) 31 = (sC.envAt k g st.data).load 2 0 8 :=
    (gOf_given (σ := σS) (j := 31) rfl).trans rfl
  have hb2 : (sC.envAt k g st.data).base 2 = reg m0 .rsi := by
    simp only [Env.base, hreg]; exact hA.fixed.regs .rsi
  have hn := hmal.1
  have hidx : idx m0 (gOf σS (sC.envAt k g st.data)) = 0 := by
    unfold idx nOf; rw [h28]; omega
  have hfs' : FsAt st'.data.dmem (reg m0 .rsi) sp :=
    FsAt.keep hfs hso fun i hi hx ↦ ps_not_frame h hN hi (hfr _ hx)
  have hlab' : Labs (gOf σS (sC.envAt k g st.data)) := by
    unfold Labs; rw [hkeep 18 (by omega)]; exact hlab
  have h21 : gOf σS (sC.envAt k g st.data) 21 = g 21 := hkeep 21 (by omega)
  have h17 : gOf σS (sC.envAt k g st.data) 17 + BitVec.ofNat 64 frameSize = rspOf m0 := by
    rw [hkeep 17 (by omega)]; exact hA.fixed.base
  have hf : (gOf σS (sC.envAt k g st.data) 17).toNat = (rspOf m0).toNat - frameSize := by
    have hfb : rspOf m0 - BitVec.ofNat 64 frameSize = g 17 := by
      rw [← hA.fixed.base, BitVec.add_sub_cancel]
    rw [hkeep 17 (by omega), ← hfb]
    exact frame_toNat h hN
  refine .done _ ⟨gOf σS (sC.envAt k g st.data), ?_⟩
  refine hA.nextF (H' := Hh m0) (P' := PH rt Sm N σ sp m0) (B := hC) hm hpc ok_wS.1
    (elem_fresh h hN (by rw [h21]; exact hmal') (by rw [h21]; exact hne) hlab' h17
      (by rw [hkeep _ (by decide)]; exact hA.fixed.regs .rdi)
      (by rw [hkeep _ (by decide)]; exact hA.fixed.regs .rsi) (j := 0) hn
      (by rw [h30, h21]; simp)) (alias_loop (c := hC) rfl rfl)
    (bounds_loop h (c := hC) rfl rfl hf (by have := (Pre.nums h).hN; omega)) ?_ ?_
  · intro a ha
    exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wS.2 (ha.elim id False.elim))
  · refine ⟨hlab', by rw [h21]; exact hmal', by rw [h21]; exact hne,
      ⟨by rw [h28]; exact hn, by rw [h28], by rw [h29, hidx], by rw [h30, h21, hidx]; simp,
        by rw [hidx]; intro j hj; omega⟩, ?_, by rw [hidx]; exact hfs'⟩
    rw [h31, hidx, load_tagOf (by rw [hb2]; exact hfs)]
    rfl

/-! ## The head -/

/-- **From the head**: a waiting challenge copied, then the head again or the return; or none
waiting, and `duplex` called, to `dC`. -/
theorem edgeH (h : CallPre rt N σ sp pf os ph m0) (hSm : Sm + frameSize ≤ N)
    (hD : DuplexSpec) (hND : duplexStack + frameSize ≤ N) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out N σ m0) (Hh m0) hC (PH rt Sm N σ sp m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ Done rt N σ sp pf os ph m0 st' ∨
      (∃ g', At2 k m0 frameSize (Out N σ m0) (Hh m0) hC (PH rt Sm N σ sp m0) g' st' (rtRel σ.own) ∧
        (g' 28).toNat < (g 28).toNat) ∨
      ∃ g', At2 k m0 frameSize (Out N σ m0) (Hh m0) dC (PD rt Sm N σ sp m0) g' st' (rtRel σ.own) ∧
        g' 28 = g 28) st := by
  have hN : frameSize ≤ N := by omega
  obtain ⟨hlab, hmal, hne, hit, htag, hfs⟩ := hA.p
  obtain ⟨s, hs⟩ : ∃ s, (sampledN sp (idx m0 g)).2 = s := ⟨_, rfl⟩
  rw [hs] at htag hfs
  have hvars : (hC.envAt k g st.data).vars = g := rfl
  have hreg : (hC.envAt k g st.data).regions = _ := regions_loop (c := hC.toCut) rfl
  have hdi : g Reg64.rdi.idx = reg m0 .rdi := hA.fixed.regs .rdi
  have hsi : g Reg64.rsi.idx = reg m0 .rsi := hA.fixed.regs .rsi
  have hl := lnums h hN hmal hne hit hA.fixed.base
  have hb0 : (hC.envAt k g st.data).regions[0]? = some (g 17, 120) := by rw [hreg]; rfl
  have hb1 : (hC.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg, hdi]; rfl
  have hb2 : (hC.envAt k g st.data).regions[2]? = some (reg m0 .rsi, 240) := by
    rw [hreg, hsi]; rfl
  have hb4 : (hC.envAt k g st.data).regions[4]? = some (g 30, 24) := by rw [hreg]; rfl
  have hbase2 : (hC.envAt k g st.data).base 2 = reg m0 .rsi := Env.base_eq hb2
  have hpos := hit.pos
  have hle := hit.le
  refine At2.walk hp hA wH ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- A waiting challenge, the last element: the return.
    have hcT := hc.2.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hvars, beq_iff_eq] at hcT
    obtain ⟨c, hgr⟩ : ∃ c, s.ground = some c := by
      cases hg : s.ground with
      | none => rw [htag] at hcT; simp [tagOf, hg] at hcT
      | some c => exact ⟨c, rfl⟩
    have hc2 := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hvars, beq_iff_eq] at hc2
    have h1 : (g 28).toNat = 1 := by
      have := congrArg BitVec.toNat hc2
      rw [toNat_sub_one hpos] at this
      simp at this
      omega
    have hn1 : nOf m0 = idx m0 g + 1 := by unfold idx; omega
    obtain ⟨h1', h2', hsv, -⟩ := hA.exit hm hpc (lim := limCX) ok_wH_ret.1
    have hw : writesWithin wH.S0 limCX = true := by
      have := ok_wH_ret.1
      simp only [exitOk, Bool.and_eq_true] at this
      exact this.2
    have hso := hm.sameOutside_within hA.wf hw
    have hk := hm.kept_ro hA.wf
    have hLW : ∀ a, InLim (hC.envAt k g st.data) limCX a → LoopW N m0 g a := fun a h' ↦
      loopW_of_inLim hl hdi hsi (inLim_loop (c := hC.toCut) rfl (by decide) h')
    have hmal' := hmal.step hk hm.df hso fun a h' ↦ W_of_loopW hl (hLW a h')
    obtain ⟨B, hB, hat⟩ := hfs
    have hBl := NativeProver.Transcript.length_stateBytes hB
    obtain ⟨-, hchal, -⟩ := NativeProver.Transcript.stateBytes_ground hB hgr
    have hsrc : BytesAt (hC.envAt k g st.data).mem0 ((hC.envAt k g st.data).base 2 +
        BitVec.ofNat 64 8) ((B.drop 8).take 24) := by
      rw [hbase2]; exact BytesAt.take (BytesAt.drop hat 8) 24
    have hel : BytesAt st'.data.dmem (g 30) (chal sp (idx m0 g)).toBytes := by
      have := copy24 hm hb4 le_rfl (by simp [hBl, stateSize]) hsrc ok_wH_ret.2.2.2.2.1
      rw [hchal] at this
      rw [chal, hs]
      exact this
    have h0 := hm.bytesAt_write (n := 8) hb2 (o := 0) (by omega) ok_wH_ret.2.2.2.2.2.1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    have hs232 : ∀ j < 232, st'.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 (8 + j)) =
        st.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 (8 + j)) := fun j hj ↦ by
      rw [hm.mem 2 _ 240 hb2 (8 + j) (by omega)]
      unfold memByte
      rw [ok_wH_ret.2.2.2.2.2.2 j hj]
      rfl
    obtain ⟨B', hB', -, hat'⟩ := fsAt_cleared ⟨B, hB, hat⟩ h0 hs232
    have hfs' : FsAt st'.data.dmem (reg m0 .rsi) (sampledN sp (nOf m0)).2 := by
      rw [hn1, sampledN_snd_succ, hs]
      exact ⟨_, (NativeProver.Transcript.stateBytes_ground hB' hgr).2.2, hat'⟩
    have hE : Elems sp st'.data.dmem (g 21) (nOf m0) := by
      rw [hn1]
      exact elems_snoc (elems_keep hl le_rfl hit.elems hso hLW) (by rw [← hit.base]; exact hel)
    have o0 := hm.bytesAt_write (n := 8) hb1 (o := 0) (by omega) ok_wH_ret.2.1
    have o8 := hm.bytesAt_write (n := 8) hb1 (o := 8) (by omega) ok_wH_ret.2.2.1
    have o16 := hm.bytesAt_write (n := 8) hb1 (o := 16) (by omega) ok_wH_ret.2.2.2.1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at o0
    have e3 : nS.eval (hC.envAt k g st.data) = reg m0 .rdx := hA.fixed.regs .rdx
    have e21 : bufS.eval (hC.envAt k g st.data) = g 21 := rfl
    rw [e3] at o0 o16
    rw [e21] at o8
    exact .done _ (.inl ⟨h1', h2', post_alloc h hSm hmal' hne (rtPost_saved hsv fun _ h => h) hfs'
      (fun j hj ↦ by rw [getElem_sampledN]; exact hE j (by rwa [length_sampledN] at hj))
      (bytes_byteOf o0) (bytes_byteOf o8) (bytes_byteOf o16)⟩)
  · -- A waiting challenge, more elements: the head.
    have hcT := hc.2.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hvars, beq_iff_eq] at hcT
    obtain ⟨c, hgr⟩ : ∃ c, s.ground = some c := by
      cases hg : s.ground with
      | none => rw [htag] at hcT; simp [tagOf, hg] at hcT
      | some c => exact ⟨c, rfl⟩
    have hc2 := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hvars, beq_eq_false_iff_ne] at hc2
    have h2 : 2 ≤ (g 28).toNat := by
      by_contra hlt
      apply hc2
      apply BitVec.eq_of_toNat_eq
      rw [toNat_sub_one hpos]
      simp
      omega
    have hso := hm.sameOutside_within hA.wf (edgeOkF_writes ok_wH.1)
    have hk := hm.kept_ro hA.wf
    have hLW : ∀ a, InLim (hC.envAt k g st.data) limC a → LoopW N m0 g a := fun a h' ↦
      loopW_of_inLim hl hdi hsi (inLim_loop (c := hC.toCut) rfl (by decide) h')
    have hmal' := hmal.step hk hm.df hso fun a h' ↦ W_of_loopW hl (hLW a h')
    obtain ⟨B, hB, hat⟩ := hfs
    have hBl := NativeProver.Transcript.length_stateBytes hB
    obtain ⟨-, hchal, -⟩ := NativeProver.Transcript.stateBytes_ground hB hgr
    have hsrc : BytesAt (hC.envAt k g st.data).mem0 ((hC.envAt k g st.data).base 2 +
        BitVec.ofNat 64 8) ((B.drop 8).take 24) := by
      rw [hbase2]; exact BytesAt.take (BytesAt.drop hat 8) 24
    have hel : BytesAt st'.data.dmem (g 30) (chal sp (idx m0 g)).toBytes := by
      have := copy24 hm hb4 le_rfl (by simp [hBl, stateSize]) hsrc ok_wH.2.2.1
      rw [hchal] at this
      rw [chal, hs]
      exact this
    have h0 := hm.bytesAt_write (n := 8) hb2 (o := 0) (by omega) ok_wH.2.2.2.1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    have hs232 : ∀ j < 232, st'.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 (8 + j)) =
        st.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 (8 + j)) := fun j hj ↦ by
      rw [hm.mem 2 _ 240 hb2 (8 + j) (by omega)]
      unfold memByte
      rw [ok_wH.2.2.2.2 j hj]
      rfl
    obtain ⟨B', hB', -, hat'⟩ := fsAt_cleared ⟨B, hB, hat⟩ h0 hs232
    have hfs' : FsAt st'.data.dmem (reg m0 .rsi) (sampled s).2 :=
      ⟨_, (NativeProver.Transcript.stateBytes_ground hB' hgr).2.2, hat'⟩
    have hkeep : ∀ j, j < 28 ∨ 31 < j → gOf σC (hC.envAt k g st.data) j = g j :=
      fun j hj ↦ gOf_keep (σC_keep hj)
    have h28 : gOf σC (hC.envAt k g st.data) 28 = g 28 - 1#64 := by
      rw [gOf_given (σ := σC) (j := 28) rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hvars]
    have h29 : gOf σC (hC.envAt k g st.data) 29 = BitVec.ofNat 64 24 + g 29 := by
      rw [gOf_given (σ := σC) (j := 29) rfl]
      simp only [i24S, Sym.eval, BinOp.apply, low_W64, ext_W64, hvars]
    have h30 : gOf σC (hC.envAt k g st.data) 30 = g 30 + BitVec.ofNat 64 24 := by
      rw [gOf_given (σ := σC) (j := 30) rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hvars]
    have h31 : gOf σC (hC.envAt k g st.data) 31 = BitVec.ofNat 64 0 :=
      (gOf_given (σ := σC) (j := 31) rfl).trans rfl
    have h21 : gOf σC (hC.envAt k g st.data) 21 = g 21 := hkeep 21 (by omega)
    obtain ⟨hit', hidx'⟩ := iter_next hit h2 h21 h28 h29 h30
      (elems_snoc (elems_keep hl le_rfl hit.elems hso hLW) (by rw [← hit.base]; exact hel))
    have hlab' : Labs (gOf σC (hC.envAt k g st.data)) := by
      unfold Labs; rw [hkeep 18 (by omega)]; exact hlab
    have h17 : gOf σC (hC.envAt k g st.data) 17 + BitVec.ofNat 64 frameSize = rspOf m0 := by
      rw [hkeep 17 (by omega)]; exact hA.fixed.base
    refine .done _ (.inr (.inl ⟨gOf σC (hC.envAt k g st.data), ?_,
      by rw [h28, toNat_sub_one hpos]; omega⟩))
    refine hA.nextF (H' := Hh m0) (P' := PH rt Sm N σ sp m0) (B := hC) hm hpc ok_wH.1
      (elem_fresh h hN (by rw [h21]; exact hmal') (by rw [h21]; exact hne) hlab' h17
        (by rw [hkeep _ (by decide)]; exact hdi) (by rw [hkeep _ (by decide)]; exact hsi)
        (j := idx m0 g + 1) (by unfold idx; omega) (by rw [← hidx']; exact hit'.base))
      (alias_loop (c := hC) rfl rfl)
      (bounds_loop h (c := hC) rfl rfl (by rw [hkeep 17 (by omega)]; exact hl.f)
        (by have := (Pre.nums h).hN; omega)) ?_ ?_
    · intro a ha
      rcases ha with ⟨q, hq, hrest⟩ | ha
      · simp only [hC, limC, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wH.2.1 ⟨_, by simp [hC], hrest⟩)
        · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wH.2.1 ⟨_, by simp [hC], hrest⟩)
        · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wH.2.1 ⟨_, by simp [limT], hrest⟩)
        · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wH.2.1 ⟨_, by simp [limT], hrest⟩)
        · refine .inr (hh_next hl h21 hidx' (.inr ?_))
          obtain ⟨b, sz, hb, ha1, ha2⟩ := hrest
          rw [hb4] at hb
          simp only [Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, -⟩ := hb
          exact ⟨by simpa using ha1, by simpa using ha2⟩
      · exact .inr (hh_next hl h21 hidx' (.inl ha))
    · refine ⟨hlab', by rw [h21]; exact hmal', by rw [h21]; exact hne, hit', ?_, ?_⟩
      · rw [h31, hidx', sampledN_snd_succ, hs]
        simp [tagOf, sampled_ground]
      · rw [hidx', sampledN_snd_succ, hs]
        exact hfs'
  · -- No challenge waiting: `duplex(32(%rsp), ps)`.
    have hcT := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hvars, beq_eq_false_iff_ne] at hcT
    have hgr : s.ground = none := by
      cases hg : s.ground with
      | none => rfl
      | some c => rw [htag] at hcT; simp [tagOf, hg] at hcT
    have hso := hm.sameOutside_within hA.wf ok_wH_dup.2.1
    have hk := hm.kept_ro hA.wf
    have hLW : ∀ a, InLim (hC.envAt k g st.data) limT a → LoopW N m0 g a := fun a h' ↦
      loopW_of_inLim hl hdi hsi (inLim_loop (c := hC.toCut) rfl (by decide) h')
    have hmal1 := hmal.step hk hm.df hso fun a h' ↦ W_of_loopW hl (hLW a h')
    obtain ⟨B, hB, hat⟩ := hfs
    have h0 := hm.bytesAt_write (n := 8) hb2 (o := 0) (by omega) ok_wH_dup.2.2.2.2.2.2.1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    have hs232 : ∀ j < 232, st1.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 (8 + j)) =
        st.data.dmem.get? (reg m0 .rsi + BitVec.ofNat 64 (8 + j)) := fun j hj ↦ by
      rw [hm.mem 2 _ 240 hb2 (8 + j) (by omega)]
      unfold memByte
      rw [ok_wH_dup.2.2.2.2.2.2.2 j hj]
      rfl
    obtain ⟨B', hB', -, hat'⟩ := fsAt_cleared ⟨B, hB, hat⟩ h0 hs232
    have hfs1 : FsAt st1.data.dmem (reg m0 .rsi) s := ⟨B', hB', by
      have := hat'
      rwa [← NativeProver.Transcript.take_tag hB' hgr, List.take_append_drop] at this⟩
    have hrsp1 : rspOf st1.data = g 17 := by
      rw [show rspOf st1.data = _ from (hm.regs .rsp (.ptr 0 0) ok_wH_dup.2.2.2.2.2.1).trans
        (eval_ptr (sz := 120) hb0 0)]
      exact BitVec.add_zero _
    have hrsi1 : reg st1.data .rsi = reg m0 .rsi := by
      rw [show reg st1.data .rsi = _ from (hm.regs .rsi (.ptr 2 0) ok_wH_dup.2.2.2.2.1).trans
        (eval_ptr (sz := 240) hb2 0), BitVec.add_zero]
    have hrdi1 : reg st1.data .rdi = g 17 + BitVec.ofNat 64 40 :=
      (hm.regs .rdi (.ptr 0 40) ok_wH_dup.2.2.2.1).trans (eval_ptr (sz := 120) hb0 40)
    have hDS : duplexStack = 296 := rfl
    have hF := hl.f
    have hR8 := hl.pre.r8
    have hRN := hl.pre.hN
    have hsN := hl.s
    rw [hDS] at hND
    simp only [frameSize] at hF hND hSm hN
    have hS296 : (g 17 - BitVec.ofNat 64 296).toNat = (g 17).toNat - 296 := by
      rw [toNat_sub_of_le _ _ (by simp; omega)]
      simp
    have h40 : (g 17 + BitVec.ofNat 64 40).toNat = (g 17).toNat + 40 :=
      toNat_add_ofNat _ _ (by omega)
    have hpre : DuplexPre s st1.data := by
      simp only [DuplexPre, hrsi1, hrdi1, stackRegion, hrsp1]
      refine ⟨hm.df.trans (Mal.df hmal), ⟨by rw [hrsp1, hDS]; omega, by rw [hrsp1]; omega,
        fun i hi ↦ ?_⟩, ?_, hfs1, fun i hi ↦ ?_, ?_⟩
      · rw [hrsp1, hDS]
        rw [hDS] at hi
        have := (Pre.stackOk h).2.2 (N - 408 + i) (by omega)
        have e : rspOf m0 - BitVec.ofNat 64 N + BitVec.ofNat 64 (N - 408 + i) =
            g 17 - BitVec.ofNat 64 296 + BitVec.ofNat 64 i := by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat _ _ (by rw [hsN]; omega), hsN,
            toNat_add_ofNat _ _ (by rw [hS296]; omega), hS296]
          omega
        have hnS : ¬σ.own (rspOf m0 - BitVec.ofNat 64 N + BitVec.ofNat 64 (N - 408 + i)) :=
          (Pre.rtPre h).2.2.2.1 _ (by
            unfold scratchRet InRange
            rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            omega)
        rw [e] at hnS
        exact (hA.kept.trans hk).getRt hnS (e ▸ this)
      · have hrc := Pre.rc h
        have hrcl : ProverAsm.Statement.Keccak.rcBytes.length = 192 := rfl
        intro i hi
        have hi' : i < 192 := hrcl ▸ hi
        have hin : InRange ProverAsm.Statement.TranscriptTier.rcAddr rcSize
            (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) :=
          ProverAsm.Commit.X64.inRange_add _ hi'
        have hsol : Solid σ m0 ProverAsm.Statement.TranscriptTier.rcAddr 192 :=
          ⟨by decide, by unfold NoWrap; exact hl.pre.rcNw, fun j hj ↦
            ⟨by rw [hrc j (hrcl ▸ hj)]; rfl, Pre.own_rc h (ProverAsm.Commit.X64.inRange_add _ hj)⟩⟩
        have hnW := notW_of_solid h (by simp only [frameSize]; omega) hmal1 hne hsol
            (by unfold Apart; rw [hsN]; have := hl.pre.rc; omega)
            (by unfold Apart; have := hl.pre.outRc; omega)
            (by unfold Apart; have := hl.pre.rcPs; simp only [stateSize]; omega) hi'
        rw [Mal.same hmal1 (by simp only [frameSize]; omega) hRN (Pre.own_rc h hin)
          (by rw [hrc i hi]; rfl) hnW]
        exact hrc i hi
      · rw [addr_add]
        simp only [scalarSize] at hi
        exact hm.get?_some_ro hA.wf hb0 (by omega)
      · have := hl.pre.rc
        have := hl.pre.rcNw
        have := hl.pre.ps
        have := hl.pre.psNw
        have := hl.pre.rcPs
        refine disjoint4_iff.mpr ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [NoWrap, Apart, hDS, hS296, h40, rcSize, stateSize, scalarSize] <;> omega
    have hg' : ∀ (d2 : MachineData) j, gC [] [] [] (hC.envAt k g st.data) d2 j = g j :=
      fun d2 j ↦ (gC_gok [] [] [] _ d2 j (by simp [exOf])).trans rfl
    -- `duplex`'s writes: the state, its output in the frame, its stack below the frame.
    have hDW : ∀ a, (InRange (reg m0 .rsi) stateSize a ∨
        InRange (g 17 + BitVec.ofNat 64 40) scalarSize a ∨ scratch st1.data duplexStack a) →
        LoopW N m0 g a := fun a ha ↦ by
      unfold LoopW
      rcases ha with ha | ha | ha
      · rw [inRange_iff (by have := hl.pre.psNw; simp only [stateSize]; omega)] at ha
        simp only [stateSize] at ha
        exact .inr (.inr (.inl ha))
      · rw [inRange_iff (by rw [h40]; simp only [scalarSize]; omega), h40] at ha
        simp only [scalarSize] at ha
        exact .inl ⟨by omega, by omega⟩
      · unfold scratch at ha
        rw [hrsp1, hDS, inRange_iff (by rw [hS296]; omega), hS296] at ha
        exact .inl ⟨by omega, by omega⟩
    refine (At2.call (B := dC) (H' := Hh m0) (P' := PD rt Sm N σ sp m0) hA hm hpc (hD s) hpre rfl
      (σ := []) (res := []) (resM := []) (p := 5) (lim := limT) (clim := climD) (cp := [])
      (Rc := scratch st1.data duplexStack) ok_wH_dup.1 (fun st2 hq ↦ ?_)).mono
      fun st2 h' ↦ .inr (.inr ⟨_, h', hg' _ 28⟩)
    obtain ⟨hch, hfs2, hso2, hsv2, hdf2⟩ := hq
    rw [hrsi1, hrdi1] at hso2
    rw [hrsi1] at hfs2
    rw [hrdi1] at hch
    refine ⟨⟨hso2.mono fun a ha ↦ ?_, fun a ha ↦ ?_, fun r b n hr i hi ha ↦ ?_, Kept.toRel hsv2.2, hsv2.1⟩,
      (fun c hc ↦ by cases hc), fresh2_none (Nat.le_of_eq rfl), alias_loop (c := dC) rfl rfl,
      bounds_loop h (c := dC) rfl rfl (by rw [hg']; exact hl.f) (by simp only [frameSize]; omega),
      (fun a ha ↦ ha.elim
        (fun ha ↦ .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) ok_wH_dup.2.2.1 ha))
        (fun ha ↦ .inr (.inl (by rw [show gC [] [] [] _ st2.data = g from funext (hg' _)]; exact ha)))),
      ?_⟩
    · rcases ha with ha | ha | ha
      · rw [inRange_iff (by have := hl.pre.psNw; simp only [stateSize]; omega)] at ha
        simp only [stateSize] at ha
        exact .inl ⟨(2, 0, 240), by simp [climD], reg m0 .rsi, 240, hb2, by dsimp only; omega,
          by dsimp only; omega⟩
      · rw [inRange_iff (by rw [h40]; simp only [scalarSize]; omega), h40] at ha
        simp only [scalarSize] at ha
        exact .inl ⟨(0, 40, 64), by simp [climD], g 17, 120, hb0, by dsimp only; omega,
          by dsimp only; omega⟩
      · exact .inr (.inl ha)
    · refine .inl (.inr ?_)
      unfold scratch at ha
      rw [hrsp1, hDS, inRange_iff (by rw [hS296]; omega), hS296] at ha
      unfold Below
      rw [inRange_iff (by rw [hsN]; omega), hsN]
      simp only [frameSize]
      omega
    · unfold scratch at ha
      rw [hrsp1, hDS, inRange_iff (by rw [hS296]; omega), hS296] at ha
      have hbn := hl.b
      have he := hl.e
      have hii := hl.i
      rw [hreg] at hr
      match r, hr with
      | 0, hr =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        rw [toNat_add_ofNat _ _ (by omega)] at ha
        omega
      | 1, hr =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        rw [hdi] at ha
        have := hl.pre.out
        have := hl.pre.outNw
        rw [toNat_add_ofNat _ _ (by omega)] at ha
        omega
      | 2, hr =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        rw [hsi] at ha
        have := hl.pre.ps
        have := hl.pre.psNw
        rw [toNat_add_ofNat _ _ (by omega)] at ha
        omega
      | 3, hr =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        rw [hlab] at ha
        have hm' : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
        have hgs := (Pre.rtPre h).2.2.2.2.1.1 "malloc" hm'
        have hgnw := hgs.2.1
        unfold NoWrap at hgnw
        refine (Pre.rtPre h).2.2.2.2.2 "malloc" hm' i hi ?_
        unfold scratchRet
        rw [inRange_iff (by rw [hsN]; omega), hsN]
        rw [toNat_add_ofNat _ _ (by omega)] at ha ⊢
        omega
      | 4, hr =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have := hbn.st
        have := hbn.nw
        unfold idx at he hii
        rw [toNat_add_ofNat _ _ (by omega)] at ha
        omega
      | _ + 5, hr => simp at hr
    · rw [show gC [] [] [] _ st2.data = g from funext (hg' _)]
      refine ⟨hlab, hmal1.step hsv2.2 (hdf2.trans (Mal.df hmal1).symm) hso2
          (fun a ha ↦ W_of_loopW hl (hDW a ha)), hne,
        ⟨hit.pos, hit.le, hit.off, hit.base,
          elems_keep hl le_rfl (elems_keep hl le_rfl hit.elems hso hLW) hso2 hDW⟩,
        by rw [hs]; exact hgr, by rw [hs, sampled_none hgr]; exact hfs2, ?_⟩
      show BytesAt _ _ (sampled (sampledN sp (idx m0 g)).2).1.toBytes
      rw [hs, sampled_none hgr]
      exact hch

/-! ## After `duplex` -/

/-- **After `duplex`**: its challenge copied to the element; the head again, or the return. -/
theorem edgeD (h : CallPre rt N σ sp pf os ph m0) (hSm : Sm + frameSize ≤ N)
    (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out N σ m0) (Hh m0) dC (PD rt Sm N σ sp m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ Done rt N σ sp pf os ph m0 st' ∨
      ∃ g', At2 k m0 frameSize (Out N σ m0) (Hh m0) hC (PH rt Sm N σ sp m0) g' st' (rtRel σ.own) ∧
        (g' 28).toNat < (g 28).toNat) st := by
  have hN : frameSize ≤ N := by omega
  obtain ⟨hlab, hmal, hne, hit, hgr, hfsD, hchD⟩ := hA.p
  obtain ⟨s, hs⟩ : ∃ s, (sampledN sp (idx m0 g)).2 = s := ⟨_, rfl⟩
  rw [hs] at hgr hfsD
  have hvars : (dC.envAt k g st.data).vars = g := rfl
  have hreg : (dC.envAt k g st.data).regions = _ := regions_loop (c := dC.toCut) rfl
  have hdi : g Reg64.rdi.idx = reg m0 .rdi := hA.fixed.regs .rdi
  have hsi : g Reg64.rsi.idx = reg m0 .rsi := hA.fixed.regs .rsi
  have hl := lnums h hN hmal hne hit hA.fixed.base
  have hb0 : (dC.envAt k g st.data).regions[0]? = some (g 17, 120) := by rw [hreg]; rfl
  have hb1 : (dC.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by rw [hreg, hdi]; rfl
  have hb2 : (dC.envAt k g st.data).regions[2]? = some (reg m0 .rsi, 240) := by
    rw [hreg, hsi]; rfl
  have hb4 : (dC.envAt k g st.data).regions[4]? = some (g 30, 24) := by rw [hreg]; rfl
  have hbase0 : (dC.envAt k g st.data).base 0 = g 17 := Env.base_eq hb0
  have hbase2 : (dC.envAt k g st.data).base 2 = reg m0 .rsi := Env.base_eq hb2
  have hpos := hit.pos
  have hle := hit.le
  have hsrc : BytesAt (dC.envAt k g st.data).mem0 ((dC.envAt k g st.data).base 0 +
      BitVec.ofNat 64 40) (chal sp (idx m0 g)).toBytes := by
    rw [hbase0]; exact hchD
  have hlen : (chal sp (idx m0 g)).toBytes.length = 24 := by
    rw [NativeProver.Transcript.length_toBytes]
  have hps : ∀ {d' : MachineData} {S : SState}, Match (dC.envAt k g st.data) S d' →
      (∀ j < 240, findWrite 2 j S.mem = none) → FsAt d'.dmem (reg m0 .rsi) (sampled s).2 :=
    fun {d' S} hm hnone ↦ by
      obtain ⟨B, hB, hat⟩ := hfsD
      refine ⟨B, hB, fun j hj ↦ ?_⟩
      have hj' : j < 240 := by rw [NativeProver.Transcript.length_stateBytes hB] at hj; exact hj
      rw [hm.mem 2 _ 240 hb2 j hj']
      unfold memByte
      rw [hnone j hj']
      exact hat j hj
  refine At2.walk hp hA wD ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The last element: the return.
    have hc2 := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hvars, beq_iff_eq] at hc2
    have h1 : (g 28).toNat = 1 := by
      have := congrArg BitVec.toNat hc2
      rw [toNat_sub_one hpos] at this
      simp at this
      omega
    have hn1 : nOf m0 = idx m0 g + 1 := by unfold idx; omega
    obtain ⟨h1', h2', hsv, -⟩ := hA.exit hm hpc (lim := limEX) ok_wD_ret.1
    have hw : writesWithin wD.S0 limEX = true := by
      have := ok_wD_ret.1
      simp only [exitOk, Bool.and_eq_true] at this
      exact this.2
    have hso := hm.sameOutside_within hA.wf hw
    have hk := hm.kept_ro hA.wf
    have hLW : ∀ a, InLim (dC.envAt k g st.data) limEX a → LoopW N m0 g a := fun a h' ↦
      loopW_of_inLim hl hdi hsi (inLim_loop (c := dC.toCut) rfl (by decide) h')
    have hmal' := hmal.step hk hm.df hso fun a h' ↦ W_of_loopW hl (hLW a h')
    have hel := copy24 hm hb4 le_rfl hlen hsrc ok_wD_ret.2.2.2.2.1
    have hfs' : FsAt st'.data.dmem (reg m0 .rsi) (sampledN sp (nOf m0)).2 := by
      rw [hn1, sampledN_snd_succ, hs]
      exact hps hm ok_wD_ret.2.2.2.2.2
    have hE : Elems sp st'.data.dmem (g 21) (nOf m0) := by
      rw [hn1]
      exact elems_snoc (elems_keep hl le_rfl hit.elems hso hLW) (by rw [← hit.base]; exact hel)
    have o0 := hm.bytesAt_write (n := 8) hb1 (o := 0) (by omega) ok_wD_ret.2.1
    have o8 := hm.bytesAt_write (n := 8) hb1 (o := 8) (by omega) ok_wD_ret.2.2.1
    have o16 := hm.bytesAt_write (n := 8) hb1 (o := 16) (by omega) ok_wD_ret.2.2.2.1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at o0
    have e3 : nS.eval (dC.envAt k g st.data) = reg m0 .rdx := hA.fixed.regs .rdx
    have e21 : bufS.eval (dC.envAt k g st.data) = g 21 := rfl
    rw [e3] at o0 o16
    rw [e21] at o8
    exact .done _ (.inl ⟨h1', h2', post_alloc h hSm hmal' hne (rtPost_saved hsv fun _ h => h) hfs'
      (fun j hj ↦ by rw [getElem_sampledN]; exact hE j (by rwa [length_sampledN] at hj))
      (bytes_byteOf o0) (bytes_byteOf o8) (bytes_byteOf o16)⟩)
  · -- More elements: the head.
    have hc2 := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hvars, beq_eq_false_iff_ne] at hc2
    have h2 : 2 ≤ (g 28).toNat := by
      by_contra hlt
      apply hc2
      apply BitVec.eq_of_toNat_eq
      rw [toNat_sub_one hpos]
      simp
      omega
    have hso := hm.sameOutside_within hA.wf (edgeOkF_writes ok_wD.1)
    have hk := hm.kept_ro hA.wf
    have hLW : ∀ a, InLim (dC.envAt k g st.data) limE a → LoopW N m0 g a := fun a h' ↦
      loopW_of_inLim hl hdi hsi (inLim_loop (c := dC.toCut) rfl (by decide) h')
    have hmal' := hmal.step hk hm.df hso fun a h' ↦ W_of_loopW hl (hLW a h')
    have hel := copy24 hm hb4 le_rfl hlen hsrc ok_wD.2.2.1
    have hfs' := hps hm ok_wD.2.2.2
    have hkeep : ∀ j, j < 28 ∨ 31 < j → gOf σD (dC.envAt k g st.data) j = g j :=
      fun j hj ↦ gOf_keep (σD_keep hj)
    have h28 : gOf σD (dC.envAt k g st.data) 28 = g 28 - 1#64 := by
      rw [gOf_given (σ := σD) (j := 28) rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hvars]
    have h29 : gOf σD (dC.envAt k g st.data) 29 = BitVec.ofNat 64 24 + g 29 := by
      rw [gOf_given (σ := σD) (j := 29) rfl]
      simp only [i24S, Sym.eval, BinOp.apply, low_W64, ext_W64, hvars]
    have h30 : gOf σD (dC.envAt k g st.data) 30 = g 30 + BitVec.ofNat 64 24 := by
      rw [gOf_given (σ := σD) (j := 30) rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hvars]
    have h31 : gOf σD (dC.envAt k g st.data) 31 = (dC.envAt k g st.data).load 2 0 8 :=
      (gOf_given (σ := σD) (j := 31) rfl).trans rfl
    have h21 : gOf σD (dC.envAt k g st.data) 21 = g 21 := hkeep 21 (by omega)
    obtain ⟨hit', hidx'⟩ := iter_next hit h2 h21 h28 h29 h30
      (elems_snoc (elems_keep hl le_rfl hit.elems hso hLW) (by rw [← hit.base]; exact hel))
    have hlab' : Labs (gOf σD (dC.envAt k g st.data)) := by
      unfold Labs; rw [hkeep 18 (by omega)]; exact hlab
    have h17 : gOf σD (dC.envAt k g st.data) 17 + BitVec.ofNat 64 frameSize = rspOf m0 := by
      rw [hkeep 17 (by omega)]; exact hA.fixed.base
    refine .done _ (.inr ⟨gOf σD (dC.envAt k g st.data), ?_,
      by rw [h28, toNat_sub_one hpos]; omega⟩)
    refine hA.nextF (H' := Hh m0) (P' := PH rt Sm N σ sp m0) (B := hC) hm hpc ok_wD.1
      (elem_fresh h hN (by rw [h21]; exact hmal') (by rw [h21]; exact hne) hlab' h17
        (by rw [hkeep _ (by decide)]; exact hdi) (by rw [hkeep _ (by decide)]; exact hsi)
        (j := idx m0 g + 1) (by unfold idx; omega) (by rw [← hidx']; exact hit'.base))
      (alias_loop (c := hC) rfl rfl)
      (bounds_loop h (c := hC) rfl rfl (by rw [hkeep 17 (by omega)]; exact hl.f)
        (by have := (Pre.nums h).hN; omega)) ?_ ?_
    · intro a ha
      rcases ha with ⟨q, hq, hrest⟩ | ha
      · simp only [dC, hC, limE, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wD.2.1 ⟨_, by simp [dC, hC], hrest⟩)
        · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wD.2.1 ⟨_, by simp [dC, hC], hrest⟩)
        · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wD.2.1 ⟨_, by simp [lim0], hrest⟩)
        · refine .inr (hh_next hl h21 hidx' (.inr ?_))
          obtain ⟨b, sz, hb, ha1, ha2⟩ := hrest
          rw [hb4] at hb
          simp only [Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, -⟩ := hb
          exact ⟨by simpa using ha1, by simpa using ha2⟩
      · exact .inr (hh_next hl h21 hidx' (.inl ha))
    · refine ⟨hlab', by rw [h21]; exact hmal', by rw [h21]; exact hne, hit', ?_, ?_⟩
      · rw [h31, hidx', sampledN_snd_succ, hs, load_tagOf (by rw [hbase2]; exact hfsD)]
      · rw [hidx', sampledN_snd_succ, hs]
        exact hfs'

/-! ## The loop -/

/-- The loop's cuts: the head, and after `duplex`. -/
def nodeL : Nat → Cut2
  | 1 => dC
  | _ => hC

/-- The facts at each cut. -/
def factL [Kraken.Labels] (rt : Runtime) (Sm N : Nat) (σ : RtState) (sp : Sponge)
    (m0 : MachineData) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 1 => PD rt Sm N σ sp m0
  | _ => PH rt Sm N σ sp m0

/-- The measure: two cuts per element left. -/
def μL (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  2 * (g 28).toNat + match j with
    | 1 => 0
    | _ => 1

/-- **The loop**: from the head, the return with `sample_vec`'s postcondition. -/
theorem loop_spec (h : CallPre rt N σ sp pf os ph m0) (hSm : Sm + frameSize ≤ N)
    (hD : DuplexSpec) (hND : duplexStack + frameSize ≤ N) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out N σ m0) (Hh m0) hC (PH rt Sm N σ sp m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (Done rt N σ sp pf os ph m0) st := by
  refine Cfg.spec2 nodeL (fun _ ↦ Hh m0) (factL rt Sm N σ sp m0) μL (fun j g st h' ↦ ?_)
    (j := 0) hA
  match j, h' with
  | 1, h' =>
    exact (edgeD h hSm hp h').mono fun _ h'' ↦ h''.imp id fun ⟨g', h3, hlt⟩ ↦
      ⟨0, g', h3, by simp only [μL]; omega⟩
  | 0, h' =>
    exact (edgeH h hSm hD hND hp h').mono fun _ h'' ↦ h''.imp id fun h4 ↦ h4.elim
      (fun ⟨g', h3, hlt⟩ ↦ ⟨0, g', h3, by simp only [μL]; omega⟩)
      fun ⟨g', h3, heq⟩ ↦ ⟨1, g', h3, by simp only [μL, heq]; omega⟩
  | _ + 2, h' =>
    exact (edgeH h hSm hD hND hp h').mono fun _ h'' ↦ h''.imp id fun h4 ↦ h4.elim
      (fun ⟨g', h3, hlt⟩ ↦ ⟨0, g', h3, by simp only [μL]; omega⟩)
      fun ⟨g', h3, heq⟩ ↦ ⟨1, g', h3, by simp only [μL, heq]; omega⟩

/-! ## The contract -/

/-- **`sample_vec`'s run**: from its entry it returns as `CallPost`, or it is at an allocation failure's entry,
`malloc` and `duplex` meeting their contracts, with `N` bytes of stack: its frame, and `malloc`'s or `duplex`'s
below it. -/
theorem sampleVec_run (hp : Placed code k) (hmal : MallocSpec rt Sm) (hD : DuplexSpec)
    (hSm : Sm + frameSize ≤ N) (hND : duplexStack + frameSize ≤ N) (h : CallPre rt N σ sp pf os ph m0) :
    Eventually (step1 Host.exe) (fun st ↦ Done rt N σ sp pf os ph m0 st ∨ ProverAsm.Statement.AtAllocFailure st)
      ⟨m0, Kraken.label! sampleVecSym⟩ := by
  have hN : frameSize ≤ N := by omega
  have hl : Kraken.label! sampleVecSym = Host.addrOf k := hp.label (j := 0) rfl
  rw [hl]
  refine Eventually.bind (edgeE h hp (at_entry h hN)) fun _ ⟨_, hE⟩ ↦ ?_
  refine Eventually.bind (edgeP h hSm hp hmal hE) fun _ hP ↦
    hP.elim (fun hd ↦ .done _ (.inl hd)) fun ⟨_, hM⟩ ↦ ?_
  refine Eventually.bind (edgeM h hN hp hM) fun _ hM' ↦
    hM'.elim (fun hf ↦ .done _ (.inr hf)) fun ⟨_, hS⟩ ↦ ?_
  exact Eventually.bind (edgeS h hN hp hS) fun _ ⟨_, hH⟩ ↦
    (loop_spec h hSm hD hND hp hH).mono fun _ hd ↦ .inl hd

omit [Host] in
/-- An allocation failure's entry is a stop entry. -/
theorem atStop_of_atAllocFailure [Kraken.Labels] {st : MachineState}
    (h : ProverAsm.Statement.AtAllocFailure st) : AtStop st := by
  obtain ⟨l, hl, hpc⟩ := h
  refine ⟨l, ?_, hpc⟩
  simp only [ProverAsm.Statement.allocFailureEntries, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> simp [stopEntries]

/-- **`sample_vec` meets its contract at a call site** (`CallSpec`), `malloc` and `duplex` meeting theirs. -/
theorem sampleVec_spec (hp : Placed code k) (hmal : MallocSpec rt Sm) (hD : DuplexSpec)
    (hSm : Sm + frameSize ≤ N) (hND : duplexStack + frameSize ≤ N) : CallSpec rt N := fun _ _ _ _ _ _ h ↦
  (sampleVec_run hp hmal hD hSm hND h).mono fun _ h ↦ h.imp_right atStop_of_atAllocFailure

end

#guard_axioms ProverAsm.Transcript.X64Tier.SampleVec.sampleVec_spec

end ProverAsm.Transcript.X64Tier.SampleVec
