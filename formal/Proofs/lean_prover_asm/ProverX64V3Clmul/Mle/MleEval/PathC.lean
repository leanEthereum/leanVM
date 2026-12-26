module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.MleEval.CFold

/-!
# `mle_eval` with three or more coordinates (x86-64)

`|point| ≥ 3`. From `L11` (25): `packed_eq` on the first `L = min(|point|, 10)` coordinates
(`packed_call`, which may dispatch), `malloc(24 R)` and the row loop (`rows_c`), `fold_ladder` on
the rows (`fold_c`), then from 261 (`wFree`) `free` of `packed_eq`'s block (`W > 0`, so the skip to
`L42` is dead) and from 265 (`wRet`) the epilogue and `ret`. The run's state from the entry
(`CRun`) gives the return (`CRun.post`) once `p`'s block is freed and no block is left newly
live.
-/

namespace ProverX64V3Clmul.Mle.MleEval

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Prover ProverAsm.Statement
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.Field.MultilinearMleEval
open NativeRustcX64.Sym.Cfg (freePre_live)
open ProverAsm.Runtime hiding Disp
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalPre MleEvalParPost mleRegions mleValue length_flatMap_E)
open ProverX64V3Clmul.KeccakGkr (Frame)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt DispParts mleDisp Born Gf)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Mle.FoldLadder (FoldLadderSpec pushedAt)
open ProverX64V3Clmul.Mle.PackedEq (PackedEqSpec)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ σc : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {table : List K} {point : List E} {m0 : MachineData}
  {Lc : Nat → BitVec 64 × Nat} {p : BitVec 64}

/-- **From 261**: `free` of `packed_eq`'s block, the epilogue, `ret`: the return. -/
theorem tail_c (hp : Placed code k) (hfree : FreeSpec rt Sc) (hS : evalStack Sc ≤ S) (hpos : LivePos σ)
    (hpre : MleEvalPre rt S σ T pool wp cell sc table point m0)
    {st : MachineState}
    (H : AtC261 k rt S σ (mleDisp T pool wp cell sc σ.thr) sc.lines table point m0 σc Lc p st)
    (hn3 : 3 ≤ (reg m0 .r8).toNat) :
    Eventually (step1 Host.exe) (Goal rt S σ T pool wp cell sc table point m0) st := by
  have hP := hpre.parts
  have hd0 := hP.dispAt
  have hpre0 := hpre
  obtain ⟨hdf0, hal, hrt, -, htab, hlen, hpt, hpl, hle, hmo, htabs, -, -, hrg, -, -, -, -, -, -, -⟩ := hpre0
  unfold evalStack at hS
  obtain ⟨⟨hS0, hR8, hsmap⟩, -, -, hsown, hgot, hgoff⟩ := id hrt
  set X := mleDisp T pool wp cell sc σ.thr with hX
  set Rs := (rspOf m0).toNat with hRs
  have hst160 : StackOk m0 160 := ⟨by omega, hR8, fun i hi ↦ by
    have := hsmap (S - 160 + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 160 + i) =
      rspOf m0 - BitVec.ofNat 64 160 + BitVec.ofNat 64 i by bv_omega] at this⟩
  have hfbN : (fb m0).toNat = Rs - 160 := ProverX64V3Clmul.Calib.stackBelow_toNat hst160.1
  have hfbN' : (stackBelow m0 160).toNat = Rs - 160 := hfbN
  have hfnw := ProverX64V3Clmul.Calib.frame_noWrap hst160
  have hsr : ∀ {q : BitVec 64}, scratchRet m0 S q ↔ Rs - S ≤ q.toNat ∧ q.toNat < Rs + 8 :=
    KeccakGkr.scratchRet_iff hS0 hR8
  have hfbo : ∀ o, o < 168 → (fb m0 + BitVec.ofNat 64 o).toNat = Rs - 160 + o := fun o ho ↦ by
    rw [EqTabSer.toNat_add (by rw [hfbN]; omega), hfbN]
  have hFsr : ∀ {q : BitVec 64}, InRange (fb m0) 168 q → scratchRet m0 S q := fun {q} h ↦ by
    rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN] at h
    exact hsr.mpr ⟨by omega, by omega⟩
  have hshS : ∀ q, scratchRet m0 S q → ¬ X.Shared sc.lines m0.dmem q := fun q hq ↦ hP.stack q hq
  have gfOff : ∀ {q : BitVec 64}, Gf σ X sc.lines m0 q → ¬ scratchRet m0 S q := fun {q} hg hs ↦ by
    rcases hg with hg | hg | hg
    · exact hshS q hs (.inl (.inr (.inr hg)))
    · exact hrt.2.2.2.1 q hs hg
    · exact KeccakGkr.not_isNone_of_isSome (stack_mapped hrt hs) hg
  set n := (reg m0 .r8).toNat with hndef
  have hWpos := wOf_pos hn3
  have hN : 0 < 192 * wOf n := by omega
  have hpG : ∀ {q : BitVec 64}, InRange p (192 * wOf n) q → Gf σ X sc.lines m0 q := fun {q} hq ↦ by
    obtain ⟨j, hj, rfl⟩ := EqTabSer.eq_add_of_inRange hq
    exact H.pBorn j hj
  have hpM := (H.run.frame.2.2.1.2.2 _ H.pLive)
  -- The walk from 261: `W > 0`, `free(p)`.
  set d := st.data with hd
  have hmIn : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hGw, hGnw, -⟩ := H.run.frame.2.2.2.2.2.1.1 "free" hmIn
  have hGoff : ∀ i < 8, ¬ scratchRet m0 S (gotAddr "free" + BitVec.ofNat 64 i) := hgoff "free" hmIn
  have hFm : Mapped d.dmem (fb m0) 168 := fun i hi ↦
    H.run.stack_kept hrt hshS (hFsr (FillTab.inRange_add_of_lt hi))
  let env1 : Env := { Env.ofMachine d [(fb m0, 168), (gotAddr "free", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 265)).toBitVec with roRegions := [1] }
  have hwf1 : env1.WFRo := by
    refine Env.wf_of_ro ⟨⟨hFm, hfnw⟩, ⟨hGw.1, hGnw⟩, trivial⟩ fun q q' b b' n' n'' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env1, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [env1, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    subst hq0
    obtain rfl : q' = 1 := by omega
    simp only [env1, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact EqTabSer.apart_of_out (by omega) (by omega) hfnw fun j hj hin ↦ hGoff j hj (hFsr hin)
  have hm1 : Match env1 (gotS "free") d := by
    have h0 := match_ofMachine_ro (m := d) (regions := [(fb m0, 168), (gotAddr "free", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 265)).toBitVec) (ro := [1])
      (sregions := [168, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := [])
      (bounds := [alignFactAt 0 56 16]) (aliases := [(.label "free@GOTPCREL", 1, 0)])
      ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial ⟨?_, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩
    · refine h0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "free") fun i hi ↦ ?_
      rw [show env1.mem0 = d.dmem from rfl, show env1.base 1 = gotAddr "free" from rfl, Nat.zero_add,
        hGw.byte hi]
      rw [Sym.eval, Sym.byteOf, Nat.pow_mul]
    · show reg d .rsp = fb m0 + BitVec.ofInt 64 8
      rw [H.rsp]; rfl
    · simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show ((fb m0 + BitVec.ofInt 64 56) &&& BitVec.ofNat 64 15).toNat < 1
      rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 56 from rfl, BitVec.toNat_and,
        show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        hfbo 56 (by omega)]
      omega
  have hld : ∀ {o v : Nat}, WordAt d.dmem (fb m0 + BitVec.ofNat 64 o) 8 v → env1.load 0 o 8 = BitVec.ofNat 64 v :=
    fun h ↦ EqEval.load_of_wordAt' h
  obtain ⟨hmF, hspF, hdiF, hkF, hmF0, hspF0, hkF0⟩ := free_out
  have hW64 : wOf n < 2 ^ 64 := by unfold wOf; have : 2 ^ lowOf n ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _); omega
  refine walk_then hp wFree hwf1 (by simp [AllOf, Stop.RetOk, env1]) H.pc hm1
    ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · -- `W = 0`: never.
    obtain ⟨-, hc, -⟩ := h
    have hc' : (SBool.cmp .eq .W64 (.load 0 72 8) (.lit 0)).eval env1 = true := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq] at hc'
    rw [hld H.w72] at hc'
    have := congrArg BitVec.toNat hc'
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW64] at this
    omega
  obtain ⟨hm2, -, hpc2⟩ := h
  set mc := st1.data with hmcdef
  have hreg2 : ∀ r v, wFree.S1.reg r = some v → reg mc r = v.eval env1 := fun r v hv ↦ hm2.regs r v hv
  have hrspc : rspOf mc = fb m0 := (hreg2 _ _ hspF).trans (by
    show fb m0 + BitVec.ofInt 64 0 = fb m0
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have hrdic : reg mc .rdi = p := by
    rw [hreg2 _ _ hdiF]; show env1.load 0 80 8 = p; rw [hld H.w80, EqEval.ofNat_toNat_eq]
  have hs2 : SameOutside d.dmem mc.dmem (InRange (fb m0) 8) := fun q hq ↦
    hm2.get?_mem0_ro hwf1 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
      rw [hmF] at hw
      simp only [List.mem_singleton] at hw
      subst hw
      simp only [env1, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN]
      simp at h1 h2
      omega)
  have hkc : Kept d.dmem mc.dmem := hm2.kept_ro hwf1
  have C1 := H.run.walk hrt hshS hkc hs2 fun q hq ↦ by
    rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN] at hq
    rw [KeccakGkr.scratch_iff hS0]
    omega
  have hrtc : RtPre rt Sc σc mc := C1.rtPre hrt hshS (d := 160) hrspc (by omega)
  have hpOff : ∀ i < 192 * wOf n, ¬ scratchRet mc Sc (p + BitVec.ofNat 64 i) := fun i hi hs ↦ by
    rw [KeccakGkr.scratchRet_iff (by rw [hrspc, hfbN]; omega) (by rw [hrspc, hfbN]; omega), hrspc, hfbN] at hs
    exact gfOff (hpG (FillTab.inRange_add_of_lt hi)) (hsr.mpr ⟨by omega, by omega⟩)
  refine call_leaf hpc2 (hfree σc (192 * wOf n)) ⟨freePre_live hrtc
      (by show (reg mc .rdi, _) ∈ _; rw [hrdic]; exact H.pLive)
      (by show ∀ i < _, ¬ scratchRet mc Sc (reg mc .rdi + _); rw [hrdic]; exact hpOff),
    hm2.df.trans H.df⟩ fun st3 hpc3 hrsp3 hpost3 ↦ ?_
  obtain ⟨⟨σf, hfp⟩, hdf3⟩ := hpost3
  rw [hrdic] at hfp
  have hhk3 := hfp.2
  obtain ⟨-, hfp⟩ := hfp.1.resolve_left fun h ↦ hpM.2.2.1 h.1
  set m3 := st3.data with hm3def
  have Ff : Frame rt σc σf (scratch mc Sc) (InRange p (192 * wOf n)) mc m3 := Frame.of_postRel hfp.1 fun _ h ↦ h
  have hscm : ∀ {q : BitVec 64}, scratch mc Sc q → scratch m0 S q := fun {q} hq ↦ by
    rw [KeccakGkr.scratch_iff (by rw [hrspc, hfbN]; omega), hrspc, hfbN] at hq
    rw [KeccakGkr.scratch_iff hS0]
    omega
  have hdj : σc.live.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := C1.frame.2.2.1.2.1
  have C2 : CRun rt S σ X sc.lines m0 σf Lc m3 := C1.step Ff hhk3
    (fun q hq ↦ .inl (.inl (hscm hq))) (fun q hq ↦ .inl (hpG hq))
    (fun q hq ↦ ⟨fun hw ↦ C1.shared_off hrt hshS hq (FillTab.scratchRet_of_scratch (hscm hw)),
      fun hb ↦ C1.gf_not_shared hd0 (hpG hb) (fun i hi hl ↦ H.pLines i hi q hl hb) hq⟩)
    (fun b hb hpos hl ↦ by
      rw [hfp.2]
      refine (List.mem_erase_of_ne fun e ↦ ?_).mpr (C1.live b hb hpos hl)
      have := H.pBorn 0 hN
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      exact live_not_gf hrt hd0 hb hpos hl (by rw [e]; exact this))
    (fun i hi hpos ↦ by
      rw [hfp.2]
      refine (List.mem_erase_of_ne fun e ↦ ?_).mpr ((C1.disp.tls i hi).2.1 hpos)
      have hin : InRange (lineBlock (Lc i)).1 (lineBlock (Lc i)).2 (lineBlock (Lc i)).1 := by
        have := FillTab.inRange_add_of_lt (a := (lineBlock (Lc i)).1) (n := (lineBlock (Lc i)).2)
          (i := 0) (by rw [e]; exact hN)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      refine H.pLines i hi _ hin ?_
      rw [e]
      have := FillTab.inRange_add_of_lt (a := p) (n := 192 * wOf n) (i := 0) hN
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)
    (fun i hi q hq hb ↦ C1.disp.thread_not_live hi hq H.pLive hb)
    fun b hb ↦ .inl (by rw [hfp.2] at hb; exact List.mem_of_mem_erase hb)
  have hnl : NewLiveIn σ σf T sc.lines Lc [] :=
    (H.nl.trans (NewLiveIn.of_sub (e := []) fun b hb ↦ by
        rw [hfp.2] at hb; exact .inl (List.mem_of_mem_erase hb))).weaken fun b hb hl ↦ by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      rw [hfp.2] at hl
      exact absurd hl (not_mem_erase hdj hN)
  -- The frame above offset `8` and the result, as at 261.
  have hrdi : (reg m0 .rdi, 24) ∈ mleRegions m0 table.length point.length ++
      [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] := by simp [mleRegions]
  have hRA : FillTab.Area S σ X sc.lines m0 (reg m0 .rdi) 24 :=
    hP.area hrdi (fun e ↦ by cases congrArg Prod.snd e) le_rfl hmo
  have keep3 : ∀ {q : BitVec 64}, ¬ InRange (fb m0) 8 q → ¬ scratch mc Sc q → ¬ σc.own q →
      ¬ InRange p (192 * wOf n) q → (d.dmem.get? q).isSome → m3.dmem.get? q = d.dmem.get? q :=
    fun {q} h8 hs ho hp' hm ↦ by
      rw [KeccakGkr.Frame.get_eq Ff ho hs hp' (hkc _ hm)]
      exact hs2 _ h8
  have keepF : ∀ {q : BitVec 64}, Rs - 152 ≤ q.toNat → q.toNat < Rs + 8 → m3.dmem.get? q = d.dmem.get? q :=
    fun {q} h1 h2 ↦ by
      have hq : scratchRet m0 S q := hsr.mpr ⟨by omega, h2⟩
      refine keep3 (fun hin ↦ ?_) (fun hs ↦ ?_) (H.run.stack_own hrt hshS hq) (fun hb ↦ gfOff (hpG hb) hq)
        (H.run.stack_kept hrt hshS hq)
      · rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN] at hin; omega
      · rw [KeccakGkr.scratch_iff (by rw [hrspc, hfbN]; omega), hrspc, hfbN] at hs; omega
  have hval : EAt m3.dmem (reg m0 .rdi) (mleValue table point) :=
    FillDbl.eAt_of_agree H.val fun t ht ↦ by
      have hq : ¬ scratchRet m0 S (reg m0 .rdi + BitVec.ofNat 64 t) := hRA.2.2.1 t ht
      refine keep3 (fun hin ↦ hq (hFsr (by unfold InRange at hin ⊢; omega))) (fun hs ↦ hq
        (FillTab.scratchRet_of_scratch (hscm hs))) (FillTab.Frame.not_own H.run.frame (hRA.1 t ht)
          (hRA.2.2.2.2 t ht).1 (area_not_gf hRA ht)) (fun hb ↦ area_not_gf hRA ht (hpG hb))
        (H.run.area_kept hRA ht)
  -- The epilogue.
  have hrsp3' : reg m3 .rsp = fb m0 + 8#64 := by show rspOf m3 = _; rw [hrsp3, hrspc]
  have hFm3 : Mapped m3.dmem (fb m0) 168 := fun i hi ↦
    have hs := hFsr (FillTab.inRange_add_of_lt hi)
    KeccakGkr.Frame.kept_at Ff (hkc _ (hFm i hi)) (C1.stack_own hrt hshS hs) fun hb ↦ gfOff (hpG hb) hs
  let env6 : Env := Env.ofMachine m3 [(fb m0, 168)] (fun _ ↦ 0) 0
  have hwf6 : env6.WFRo := Env.wf_of_ro ⟨⟨hFm3, hfnw⟩, trivial⟩ fun q q' _ _ _ _ _ hne h1 h2 ↦ by
    have := (List.getElem?_eq_some_iff.mp h1).1
    have := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env6, Env.ofMachine, List.length_cons, List.length_nil] at *
    omega
  have hm6 : Match env6 callS m3 :=
    match_ofMachine (m := m3) (regions := [(fb m0, 168)]) (vars := fun _ ↦ 0)
      (ret := 0) (sregions := [168]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := [alignFactAt 0 56 16]) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show reg m3 .rsp = fb m0 + BitVec.ofInt 64 8; rw [hrsp3']; rfl, trivial⟩ trivial
      ⟨by
        simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
        show ((fb m0 + BitVec.ofInt 64 56) &&& BitVec.ofNat 64 15).toNat < 1
        rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 56 from rfl, BitVec.toNat_and,
          show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
          hfbo 56 (by omega)]
        omega, trivial⟩ trivial
  obtain ⟨hmE, hspE, hpopE⟩ := epi_out wRet.S0 (by simp)
  refine walk_then hp wRet hwf6 (by simp [AllOf, Stop.RetOk]) (by rw [hpc3]) hm6 ⟨fun st7 h ↦ ?_, trivial⟩
  obtain ⟨hm7, -, hpc7⟩ := h
  set mf := st7.data with hmfdef
  have hdf7 : mf.dmem = m3.dmem := hm7.dmem_eq_ro hwf6 hmE
  have hreg7 : ∀ r v, wRet.S0.reg r = some v → reg mf r = v.eval env6 := fun r v hv ↦ hm7.regs r v hv
  have hpush : ∀ j < 6, reg mf (pushedAt j) = reg m0 (pushedAt j) := fun j hj ↦ by
    rw [hreg7 _ _ (hpopE j hj)]
    show env6.load 0 (112 + 8 * j) 8 = _
    have hw : WordAt m3.dmem (fb m0 + BitVec.ofNat 64 (112 + 8 * j)) 8 (reg m0 (pushedAt j)).toNat :=
      (H.push j hj).of_agree fun i hi ↦ by
        rw [FillDbl.addr_ofNat_add]
        have := hfbo (112 + 8 * j + i) (by omega)
        exact keepF (by omega) (by omega)
    rw [EqEval.load_of_wordAt' (env := env6) (r := 0) hw, EqEval.ofNat_toNat_eq]
  have hsv : ∀ q, calleeSaved q = true → mf.regs.get64 q = m0.regs.get64 q := fun q hq ↦ by
    cases q <;> simp [calleeSaved] at hq
    · exact hpush 0 (by omega)
    · exact hpush 5 (by omega)
    · exact hpush 1 (by omega)
    · exact hpush 2 (by omega)
    · exact hpush 3 (by omega)
    · exact hpush 4 (by omega)
  have hret : ∀ j < 8, m3.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) := fun j hj ↦ by
    have ht : (rspOf m0 + BitVec.ofNat 64 j).toNat = Rs + j := EqTabSer.toNat_add (by omega)
    rw [keepF (by omega) (by omega)]
    exact H.ret j hj
  have C3 : CRun rt S σ X sc.lines m0 σf Lc mf := { C2 with
    frame := C2.frame.congr hdf7
    disp := by rw [hdf7]; exact C2.disp
    since := by rw [hdf7]; exact C2.since
    hole := fun q hq hn ↦ by rw [hdf7]; exact C2.hole q hq hn }
  refine .done _ (.inl ⟨?_, ?_, C3.post hP hrdi hpos hnl hsv (hm7.df.trans hdf3)
    (by rw [hdf7]; exact bytes_of_eAt hRA.2.1 hval)⟩)
  · rw [hpc7]
    exact ProverX64V3Clmul.Calib.load_ret (rest := []) hst160 hret
  · show reg mf .rsp = _
    rw [hreg7 _ _ hspE]
    exact ProverX64V3Clmul.Calib.frame_rsp (m0 := m0) (m := m3) (rest := []) 160 8


/-- **Three or more coordinates**: from `L11`, `packed_eq`, the rows, `fold_ladder`, `free`, `ret`;
or a stop. -/
theorem pathC (hp : Placed code k) (hPE : PackedEqSpec rt Sc (mleDisp T pool wp cell sc σ.thr))
    (hmal : MallocSpec rt Sc) (hfold : FoldLadderSpec rt Sc) (hfree : FreeSpec rt Sc)
    (hS : evalStack Sc ≤ S) (hSc : 160 ≤ Sc) (hpos : LivePos σ)
    (hpre : MleEvalPre rt S σ T pool wp cell sc table point m0)
    {st : MachineState} (H : AtHead k m0 25 st)
    (hn3 : 3 ≤ (reg m0 .r8).toNat) :
    Eventually (step1 Host.exe) (Goal rt S σ T pool wp cell sc table point m0) st :=
  packed_call hp hPE hS hSc hpre H hn3 (fun _ h ↦ .inr h) fun _ _ _ _ H1 ↦
    rows_c hp hmal hS hpre H1 hn3 (fun _ h ↦ .inr h) fun _ _ _ H2 ↦
      fold_c hp hfold hS hpre H2 hn3 fun _ _ H3 ↦
        tail_c hp hfree hS hpos hpre H3 hn3

end

end ProverX64V3Clmul.Mle.MleEval
