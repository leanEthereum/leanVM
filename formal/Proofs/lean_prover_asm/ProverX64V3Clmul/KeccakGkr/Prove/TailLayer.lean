module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailLayerPre

/-!
# `Witness::prove`'s layer loop: `prove_layer`'s call (x86-64)

`layer_step`: from the loop's head (`c1992`, `LoopH`) the code calls `prove_layer(out, ps, self,
scratch, step, claim)` with the result at code offset `576`, the scratch at `240` and the claim at
`1032`; at its return (`c2002`) the new claim is at `576` and the old claim's blocks are still to
free (`LoopB`), or the run stops.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)

public section

variable [Host] {k : Nat} {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

omit [Host] in
/-- Two blocks of a pairwise apart list of blocks of positive size, at its two parts, are not the
same block. -/
theorem ne_of_parts {l1 l2 : List Region} (hd : (l1 ++ l2).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    (hpos : ∀ b ∈ l1 ++ l2, 0 < b.2) {b1 b2 : Region} (h1 : b1 ∈ l1) (h2 : b2 ∈ l2) : b1 ≠ b2 :=
  fun h ↦ not_apart_self (hpos b1 (List.mem_append_left _ h1))
    (by have := (List.pairwise_append.mp hd).2.2 b1 h1 b2 h2; rwa [← h] at this)

omit [Host] in
theorem perm_swap3 (A B C : List Region) : (A ++ (B ++ C)).Perm (B ++ (A ++ C)) :=
  List.perm_iff_count.mpr fun x ↦ by simp only [List.count_append]; omega

/-- **`prove_layer`'s call**: from the loop's head, its return at `c2002` with the new claim at
code offset `576`, the old claim's blocks to free, or a stop. -/
theorem layer_step (hp : Placed WitnessProve.code k) (he : Entry c)
    (hpl : ProveLayerSpec c.rt c.S c.X pl) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c1992 (LoopH c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      At2 k c.m0 2008 (OutT c) NoH c2002
        (LoopB c pl fun g ↦ vecBl (g 70) (g 71) ++ vecBl (g 72) (g 73)) g st' (rtRel (RelC c)) ∨ AtStop st') st := by
  obtain ⟨⟨hdf, h30, h31, -, cl, a, lines, pv, σc, sp, pf, hrun, hpos, hdisj, hcl, hsc, hmv,
    hwh⟩, hlt⟩ := hA.p
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hbase : c.base.toNat + 2016 ≤ 2 ^ 64 := by omega
  refine At2.walk hp hA w1992 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨rsp1, rdi1, rsi1, rdx1, rcx1, r81, r91⟩ := r1992
  let env := c1992.envAt k g st.data
  have hAc : DropCut c1992 := dropCut_tbase _ _ _ _
  have hb0' := drop_region0 (k := k) hAc hA.fixed.base_eq st.data
  have hregA : env.regions = entryC.regions (gE c) := regions_onEntry (at2_ofT hA rfl) ⟨rfl, rfl⟩
  have hb2r : env.regions[2]? = some (reg c.m0 .rsi, 88) := by rw [hregA, entry_regions]; rfl
  have hb3r : env.regions[3]? = some (reg c.m0 .rdx, 288) := by rw [hregA, entry_regions]; rfl
  have hlimW : ∀ q ∈ ([(0, 8, 16), (0, 104, 112), (0, 136, 144)] : List (Nat × Nat × Nat)),
      q.1 = 0 ∧ q.2.2 ≤ 2016 := by decide
  have hs1 := hm.sameOutside_within hA.wf ww1992
  have hk1 := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel (RelC c)) c.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrun1 := hrun.stackWrite he hk1 hs1 fun p hp ↦ inLim_stack he hb0' hlimW hp
  have hr1 := drop_rsp hAc hA hm rsp1
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  have hla := hrun1.frame.2.2.1
  -- The arguments.
  have hrdi1 : reg st1.data .rdi = fa c 592 := by
    show st1.data.regs.get64 .rdi = _; rw [hm.regs .rdi _ rdi1]; exact eval_ptr hb0' 592
  have hrcx1 : reg st1.data .rcx = fa c 256 := by
    show st1.data.regs.get64 .rcx = _; rw [hm.regs .rcx _ rcx1]; exact eval_ptr hb0' 256
  have hr91 : reg st1.data .r9 = fa c 1048 := by
    show st1.data.regs.get64 .r9 = _; rw [hm.regs .r9 _ r91]; exact eval_ptr hb0' 1048
  have hrsi1 : reg st1.data .rsi = reg c.m0 .rdx := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ rsi1]
    show env.base 3 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb3r, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdx1 : reg st1.data .rdx = reg c.m0 .rsi := by
    show st1.data.regs.get64 .rdx = _
    rw [hm.regs .rdx _ rdx1]
    show env.base 2 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb2r, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hr81 : reg st1.data .r8 = g 76 := by
    show st1.data.regs.get64 .r8 = _; rw [hm.regs .r8 _ r81]; rfl
  -- What the walk kept: the frame's pieces from `144` on, the run's blocks.
  have hkF : ∀ o n, 144 ≤ o → o + n ≤ 2008 → ∀ p, InRange (fa c o) n p →
      st1.data.dmem.get? p = st.data.dmem.get? p := fun o n ho hon p hp ↦
    hs1 p fun hl ↦ inLim_off he hb0' (o := o) (n := n) (by omega) (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact ⟨rfl, .inl (by simp only; omega)⟩) hp hl
  have hkB : ∀ p, InRegions (claimBlocks (lastPb g) (lastWb g) ++ loopRest g a) p →
      st1.data.dmem.get? p = st.data.dmem.get? p :=
    fun p ⟨b, hb, hin⟩ ↦ hs1 p fun hl ↦ he.prov_off ((hrun.blocks b hb).2 p hin)
      (inLim_stack he hb0' hlimW hl)
  -- The regions `prove_layer` touches.
  have hsub : (claimBlocks (lastPb g) (lastWb g) ++ scratchBlocks (tbOf g) (pdOf g)).Sublist
      (claimBlocks (lastPb g) (lastWb g) ++ loopRest g a) :=
    (List.sublist_append_left _ _).trans (List.sublist_append_left _ _) |>.append_left _
  have hLp : (scratchBlocks (tbOf g) (pdOf g) ++ claimBlocks (lastPb g) (lastWb g)).Pairwise
      (fun a b ↦ Apart a.1 a.2 b.1 b.2) :=
    (List.perm_append_comm.pairwise_iff fun h ↦ apart_symm h).mp (hdisj.sublist hsub)
  have hL : ∀ b ∈ scratchBlocks (tbOf g) (pdOf g) ++ claimBlocks (lastPb g) (lastWb g),
      b ∈ claimBlocks (lastPb g) (lastWb g) ++ loopRest g a := fun b hb ↦
    hsub.subset (List.perm_append_comm.subset hb)
  have a12 : Apart (fa c 592) 456 (fa c 256) 48 :=
    apart_symm (fa_apart hbase (by norm_num) (by norm_num))
  have a13 : Apart (fa c 592) 456 (fa c 1048) 456 := fa_apart hbase (by norm_num) (by norm_num)
  have a23 : Apart (fa c 256) 48 (fa c 1048) 456 := fa_apart hbase (by norm_num) (by norm_num)
  have hFp : [(fa c 592, 456), (fa c 256, 48), (fa c 1048, 456)].Pairwise
      (fun a b ↦ Apart a.1 a.2 b.1 b.2) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    exact ⟨⟨a12, a13⟩, a23⟩
  have hFr : ∀ r ∈ [(fa c 592, 456), (fa c 256, 48), (fa c 1048, 456)], FramePiece c r ∧ 0 < r.2 := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨⟨592, by norm_num, by norm_num, rfl⟩, by norm_num⟩
    · exact ⟨⟨256, by norm_num, by norm_num, rfl⟩, by norm_num⟩
    · exact ⟨⟨1048, by norm_num, by norm_num, rfl⟩, by norm_num⟩
  have hrsP := frame_regions he hrun1 hpos hFr hFp hL hLp
  have hpre := hrun1.tcallPre he (j := 2000) (N := c.S) (by norm_num) (by norm_num)
    (by simp only [Call.n, proveFrame]) hr1 hdf1 hrsP.2 hrsP.1
  -- The read bytes `prove_layer` takes: the witness's.
  have hrd : ∀ p, c.Rd p → (c.m0.dmem.get? p).isSome → ¬Prov c p ∧ ¬Wr c p ∧
      ¬InRange (reg c.m0 .rdi) 48 p := fun p hp hmp ↦ by
    obtain ⟨ho, hs0, hop, hps, hbl⟩ := he.rd p hp
    obtain ⟨hsh, -⟩ := he.rdX p hp
    refine ⟨?_, ?_, hop⟩
    · rintro (h | h | h | h)
      · exact ho h
      · exact not_unm_of_isSome hmp h
      · exact hsh (.inl (.inr (.inr h)))
      · obtain ⟨b, hb, hin⟩ := h
        exact hbl ⟨b, by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb), hin⟩
    · rintro (h | h | h)
      · exact hs0 h
      · exact hps h
      · exact hsh (.inl h)
  have hrd1 : ∀ p, c.Rd p → (c.m0.dmem.get? p).isSome →
      st1.data.dmem.get? p = c.m0.dmem.get? p := fun p hp hmp ↦ by
    obtain ⟨hnp, hnw, hno⟩ := hrd p hp hmp
    rw [hs1 p fun hl ↦ hnw (.inl (inLim_stack he hb0' hlimW hl))]
    exact hrun.get_eq hnp hnw hno hmp
  have hrspN : (rspOf st1.data).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcs : ∀ p, scratchRet st1.data c.S p → scratchRet c.m0 c.n p := fun p hp ↦ by
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by omega) (by omega)] at hp
    rw [he.stack_iff]
    omega
  let Rd' : BitVec 64 → Prop := fun p ↦ c.Rd p ∧ (c.m0.dmem.get? p).isSome
  let rs := [(fa c 592, 456), (fa c 256, 48), (fa c 1048, 456)] ++
    (scratchBlocks (tbOf g) (pdOf g) ++ claimBlocks (lastPb g) (lastWb g))
  have hRd : ∀ p, Rd' p → ¬σc.own p ∧ ¬scratchRet st1.data c.S p ∧ ¬InRegions rs p ∧
      ¬InRange (reg c.m0 .rdx) psSize p ∧ ¬InRegions (hT c pv).blocks p ∧
      ¬c.X.Shared lines st1.data.dmem p ∧ GotApart p 1 := fun p ⟨hp, hmp⟩ ↦ by
    obtain ⟨ho, hs0, hop, hps, hbl⟩ := he.rd p hp
    obtain ⟨hsh, hgot⟩ := he.rdX p hp
    obtain ⟨hnp, -, -⟩ := hrd p hp hmp
    refine ⟨fun h ↦ hnp (hrun1.born (.inl h)), fun h ↦ hs0 (hcs p h), ?_, hps,
      fun h ↦ ?_, fun h ↦ ?_, hgot⟩
    · rintro ⟨r, hr, hin⟩
      rcases hrsP.2 r hr with rfl | hf | hb
      · exact hop hin
      · exact hs0 (he.framePiece_bytes hf hin).1
      · exact hnp ((hrun1.blocks r hb).2 p hin)
    · rcases hT_blocks h with h | h
      · exact hnp (hrun1.pvFrom p h)
      · exact hbl h
    · rcases hrun1.shared h with h | h
      · exact hsh h
      · exact hnp h
  have hPc : ProveLayerPre c.rt c.S σc c.X lines Rd' c.w cl (lastPb g) (lastWb g) (tbOf g)
      (pdOf g) sp pf c.os (hT c pv) st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun b hb ↦ (hrun1.blocks b (hL b hb)).1⟩
    · rw [hrdi1, hrcx1, hr91, hrsi1]; exact hpre
    · rw [hrdx1]
      exact witnessMAt_move he.witness fun p hp hmp ↦ ⟨⟨hp, hmp⟩, hrd1 p hp hmp⟩
    · rw [hrdi1, hrcx1, hr91, hrsi1]; exact hRd
    · rw [hr81]; exact hlt
    · rw [hrdi1]; exact fa_mapped he hk01 (by norm_num)
    · rw [hrcx1]; exact scratchAt_held hsc fun p hp ↦ hkF 256 48 (by norm_num) (by norm_num) p hp
    · rw [hr91]
      exact claimAt_move hcl (fun p hp ↦ ⟨trivial, hp.elim (hkF 1048 456 (by norm_num)
        (by norm_num) p) fun ⟨b, hb, hin⟩ ↦ hkB p ⟨b, List.mem_append_left _ hb, hin⟩⟩)
        fun i hi ↦ hkF 1048 456 (by norm_num) (by norm_num) _ (inRange_of_lt _ (by omega))
  refine (At2.callS (Stp := AtStop) hA hm hpc (hpl σc lines Rd' c.w cl (lastPb g) (lastWb g)
    (tbOf g) (pdOf g) sp pf c.os (hT c pv)) hPc rfl
    (σ := []) (res := []) (resM := []) (p := 8) (lim := lim0) (clim := climPL) (cp := [])
    (Rc := RcOfT c env) e2002 fun st2 hq ↦ ?_).mono fun _ h ↦ h
  obtain ⟨cl', sp', pf', σ2, pb', wb', hdr, hcl', hpw', htc⟩ := hq
  rw [hr81] at hdr
  rw [hrdi1] at hcl' htc
  rw [hrsi1] at htc
  obtain ⟨hrp, hdf2, _, _, _, _, _, _, _, _, _, _, hnb⟩ := id htc
  let bl := claimBlocks (lastPb g) (lastWb g) ++ loopRest g a
  -- The run after the call: the new claim's blocks handed out.
  have hf592 : FramePiece c (fa c 592, 456) := ⟨592, by norm_num, by norm_num, rfl⟩
  have hW : ∀ p, (InRange (fa c 592) 456 p ∨ InRegions (scratchBlocks (tbOf g) (pdOf g)) p) →
      scratchRet c.m0 c.n p ∨ InRange (reg c.m0 .rdi) 48 p ∨ InRegions bl p := fun p hp ↦
    hp.elim (fun h ↦ .inl (he.framePiece_bytes hf592 h).1)
      fun ⟨b, hb, hin⟩ ↦ .inr (.inr ⟨b, hL b (List.mem_append_left _ hb), hin⟩)
  obtain ⟨lines', pv', hrun2⟩ := hrun1.tcall he (fun p hp ↦ he.scratch_call hr1 hp) hW
    (F := []) (fun b hb ↦ by cases hb) hpos (bl' := bl) (fun b hb ↦ ⟨hb, by simp⟩) htc
  have hpos2 : ∀ b ∈ claimBlocks pb' wb' ++ bl, 0 < b.2 := fun b hb ↦
    (List.mem_append.mp hb).elim (fun hb ↦ (hnb b hb).2.1) (hpos b)
  have hdisj2 : (claimBlocks pb' wb' ++ bl).Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) :=
    List.pairwise_append.mpr ⟨hpw', hdisj, fun b hb b2 hb2 ↦
      apart_of_class (P := Gv σc c.X lines (hT c pv) [] st1.data) (hnb b hb).2.1 (hpos b2 hb2)
        (fun p hp ↦ ((hnb b hb).2.2 p hp).1)
        fun p hp hg ↦ hrun1.notGv (F := []) (fun b hb ↦ by cases hb) hb2 (by simp) hp hg⟩
  -- What the call changed: `G`.
  have hkS : ∀ p, (FrameP c p ∧ ¬InRange (fa c 592) 456 p) ∨
      InRegions (a.taken) p → st2.data.dmem.get? p = st1.data.dmem.get? p := by
    intro p hp
    have hp' : FrameP c p ∨ InRegions bl p := hp.imp And.left fun ⟨b, hb, hin⟩ ↦
      ⟨b, List.mem_append_right _ (by simp [loopRest, hb]), hin⟩
    refine hrun1.callKeep he hr1 hrp.2.2.2.1 hp' ?_
    have hst : FrameP c p → scratchRet c.m0 c.n p := fun h ↦ (frameP_bytes he h).1
    rintro ((h | ⟨b, hb, hin⟩) | h | h | h | ⟨b, hb, _⟩)
    · rcases hp with ⟨-, hn⟩ | ⟨b2, hb2, hin2⟩
      · exact hn h
      · exact he.prov_off ((hrun1.blocks b2 (List.mem_append_right _ (by simp [loopRest, hb2]))).2
          p hin2) (he.framePiece_bytes hf592 h).1
    · rcases hp with ⟨hf, -⟩ | ⟨b2, hb2, hin2⟩
      · exact he.prov_off ((hrun1.blocks b (hL b (List.mem_append_left _ hb))).2 p hin) (hst hf)
      · -- a taken block and a scratch block are apart
        have hd := (List.pairwise_append.mp hdisj).2.1
        have hd2 := (List.pairwise_append.mp hd).1
        have hne := ne_of_parts hd2 (fun x hx ↦ hpos x (List.mem_append_right _
          (List.mem_append_left _ hx))) hb hb2
        exact live_disj hla (hrun1.blocks b (hL b (List.mem_append_left _ hb))).1
          (hrun1.blocks b2 (List.mem_append_right _ (by simp [loopRest, hb2]))).1 hne hin hin2
    · rcases hp with ⟨hf, -⟩ | ⟨b2, hb2, hin2⟩
      · exact (he.psBytes_off (.inl h)).1 (hst hf)
      · exact (hrun1.blOff b2 (List.mem_append_right _ (by simp [loopRest, hb2])) p hin2).2.1 h
    · rcases hp with ⟨hf, -⟩ | ⟨b2, hb2, hin2⟩
      · exact he.prov_off (hrun1.pvFrom p h) (hst hf)
      · exact (hrun1.blOff b2 (List.mem_append_right _ (by simp [loopRest, hb2])) p hin2).2.2
          (hT_pv h)
    · rcases hp with ⟨hf, -⟩ | ⟨b2, hb2, hin2⟩
      · exact hrun1.stackX p (.inl (hst hf)) (.inl h)
      · exact (hrun1.blOff b2 (List.mem_append_right _ (by simp [loopRest, hb2])) p hin2).1 (.inl h)
    · cases hb
  have hnd : ∀ o n, 16 ≤ o → o + n ≤ 592 → ∀ p, InRange (fa c o) n p →
      FrameP c p ∧ ¬InRange (fa c 592) 456 p := fun o n ho hon p hp ↦
    ⟨frameP_of ho (by omega) hp, ProverX64V3Clmul.Runtime.not_inRange_of_apart
      (apart_symm (fa_apart hbase hon (by norm_num)))
      (by show _ ≤ _; rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by show _ ≤ _; rw [toNat_add_ofNat _ _ (by omega)]; omega) hp⟩
  have hsc2 := scratchAt_held hsc fun p hp ↦
    (hkS p (.inl (hnd 256 48 (by norm_num) (by norm_num) p hp))).trans
      (hkF 256 48 (by norm_num) (by norm_num) p hp)
  have hmv2 := movedAt_held (F := fun p ↦ FrameP c p ∧ ¬InRange (fa c 592) 456 p ∧ 144 ≤ (p - c.base).toNat) hmv
    (fun p hp ↦ ⟨(hnd 512 24 (by norm_num) (by norm_num) p hp).1,
      (hnd 512 24 (by norm_num) (by norm_num) p hp).2, by
        obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
        rw [add_add_ofNat, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega⟩)
    (fun p hp ↦ ⟨(hnd 360 72 (by norm_num) (by norm_num) p hp).1,
      (hnd 360 72 (by norm_num) (by norm_num) p hp).2, by
        obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
        rw [add_add_ofNat, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega⟩)
    (bl := a.taken) (fun _ h ↦ h) fun p hp ↦ by
      rcases hp with ⟨hf, hn, h144⟩ | hb
      · refine (hkS p (.inl ⟨hf, hn⟩)).trans (hs1 p fun hl ↦ ?_)
        obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rw [show q.1 = 0 by rcases hq with rfl | rfl | rfl <;> rfl, hb0'] at hb
        cases hb
        have hpb : (p - c.base).toNat = p.toNat - c.base.toNat := by
          have := (frameP_bytes he hf).2.1
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
        rcases hq with rfl | rfl | rfl <;> simp only at hlo hhi <;> omega
      · exact (hkS p (.inr hb)).trans (hkB p (by
          obtain ⟨b, hb, hin⟩ := hb
          exact ⟨b, List.mem_append_right _ (by simp [loopRest, hb]), hin⟩))
  have hg' : gC [] [] [] env st2.data = g := rfl
  have hBc : DropCut c2002 := dropCut_tbase _ _ _ _
  refine ⟨callEffT he hA hAc.born hAc.entry hrun1 hr1 (clim := climPL) List.mem_cons_self
      (fun q hq ↦ ?_) hrp.1.2 hrp.2.2.2.1 hrp.1.1 _ _
      (fun q h ↦ hrun1.gv_prov (F := []) (fun b hb ↦ by cases hb) (.inr (.inr h))),
    fun q hq ↦ (by cases hq), fresh2_none (by rw [hBc.entry.rs]; exact Nat.le_refl _),
    fun q hq ↦ (by rw [hBc.aliases] at hq; cases hq), fun q hq ↦ ?_,
    fun x h ↦ (covered_cov (gC_gok [] [] [] env st2.data) e2002_cov (H' := NoH _) (fun a h ↦ h) x
      h).elim .inl fun h ↦ .inr (.inl h),
    hdf2, h30, h31, hlt, cl', pb', wb', a, lines', pv', σ2, sp', pf', ?_, ?_, ?_, hcl', hsc2, hmv2,
    Cont.step hwh hlt hdr⟩
  · rcases hq with (hq | ⟨b, hb, hin⟩) | hq | hq | hq | ⟨b, hb, _⟩
    · exact .inl (inLim_of_fa he hb0' (o := 592) (n := 456) (by norm_num) (by simp [climPL]) hq)
    · exact .inr (.inl ⟨b, hL b (List.mem_append_left _ hb), hin⟩)
    · exact .inl ⟨(3, 0, 288), by simp [climPL], _, 288, hb3r, by
        simp only; rw [inRange_iff he.apart3.2.1] at hq; omega, by
        simp only; rw [inRange_iff he.apart3.2.1] at hq; simp only [psSize] at hq; omega⟩
    · exact .inr (.inr (prov_outT (hrun1.pvFrom q hq)))
    · rcases Disp.W_since hrun1.started hq with h | h | ⟨i, hi, hin⟩
      · exact .inr (.inr (.inl (.inl (.inr (.inr (.inl h))))))
      · exact .inr (.inr (.inl (.inl (.inr (.inr (.inr (.inl h)))))))
      · exact .inr (.inr (prov_outT (hrun1.linesFrom i hi q hin)))
    · cases hb
  · rw [hBc.bounds, List.mem_singleton] at hq
    subst hq
    exact align0 he (drop_region0 hBc (by rw [hg']; exact hA.fixed.base_eq) st2.data)
  · rw [← claimBlocks_vecBl]
    exact hrun2.sub fun b hb ↦ (perm_swap3 _ _ _).mem_iff.mp hb
  · rw [← claimBlocks_vecBl]
    exact fun b hb ↦ hpos2 b ((perm_swap3 _ _ _).mem_iff.mp hb)
  · rw [← claimBlocks_vecBl]
    exact ((perm_swap3 _ _ _).pairwise_iff fun h ↦ apart_symm h).mp hdisj2

end

end ProverX64V3Clmul.KeccakGkr.Prove
