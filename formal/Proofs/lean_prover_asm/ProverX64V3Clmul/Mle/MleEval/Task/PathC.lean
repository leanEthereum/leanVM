module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.MleEval.Task.Fold

/-!
# `mle_eval` with three or more coordinates, on any thread (x86-64)

`tail_task`: from 261 (`At261`), `free(p)`, the pops and `ret`, with the value at the result (`TRet`).
`pathC_task`: from `L11`, `packed_eq` (`call_task`), the rows (`rows_task`), `fold_ladder` (`fold_task`)
and the epilogue, or an allocation failure.
-/

namespace ProverX64V3Clmul.Mle.MleEval.Task

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime
  ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
  ProverX64V3Clmul.Field.MultilinearMleEval
open NativeRustcX64.Sym.Cfg (freePre_live)
open ProverX64V3Clmul.Mle.SerialRun
open ProverAsm.Contract.Commit.MleEvalPar (MleEvalTaskPre mleValue)
open ProverX64V3Clmul.KeccakGkr (Frame)
open ProverX64V3Clmul.Mle.FillTab (Born)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Mle.FoldLadder (pushedAt FoldLadderSpec)
open ProverX64V3Clmul.Mle.PackedEq (PackSerSpec)


public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ σc : RtState} {table : List K} {point : List E}
  {m0 : MachineData} {p : BitVec 64}

/-- **The epilogue**: from 261, `free(p)`, the pops and `ret`. -/
theorem tail_task (hp : Placed code k) (hfree : FreeSpec rt Sc) (hS : taskStack Sc ≤ S)
    (hpre : MleEvalTaskPre rt S σ table point m0) {st : MachineState}
    (H : At261 k rt S σ table point m0 σc p st) (hn3 : 3 ≤ (reg m0 .r8).toNat) :
    Eventually (step1 Host.exe) (TGoal rt S σ table point m0) st := by
  unfold taskStack at hS
  have hpre0 := hpre
  obtain ⟨-, hal, hrt, -⟩ := hpre0
  have g : Geo S m0 := geo hrt.1 (by omega)
  have hS0 := g.hS
  have hR8 := g.hR
  have hR160 := g.hF
  have hfbN := g.fbN
  have hfbo := g.fbo
  set Rs := (rspOf m0).toNat with hRs
  have hsr : ∀ {q : BitVec 64}, scratchRet m0 S q ↔ Rs - S ≤ q.toNat ∧ q.toNat < Rs + 8 := g.sr
  set n := (reg m0 .r8).toNat with hndef
  have hWpos := wOf_pos hn3
  have hpB : ∀ {q : BitVec 64}, InRange p (192 * wOf n) q → Born σ m0 q := fun {q} hq ↦ by
    obtain ⟨j, hj, rfl⟩ := EqTabSer.eq_add_of_inRange hq
    exact H.pBorn j hj
  have hpLive : (p, 192 * wOf n) ∈ σc.live := by rw [H.live]; exact List.mem_cons_self
  have hpM := H.run.2.2.1.2.2 _ hpLive
  -- The walk from 261: `W > 0`, `free(p)`.
  set d := st.data with hd
  have hmIn : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  let env1 : Env := gotEnv m0 d "free" (Host.addrOf (k + 265)).toBitVec
  obtain ⟨hwf1, hm1⟩ : env1.WFRo ∧ Match env1 (gotS "free") d := env_got g hal hrt H.run H.rsp _ hmIn
  have hld : ∀ {o v : Nat}, WordAt d.dmem (fb m0 + BitVec.ofNat 64 o) 8 v → env1.load 0 o 8 = BitVec.ofNat 64 v :=
    fun h ↦ EqEval.load_of_wordAt' h
  obtain ⟨hmF, hspF, hdiF, -⟩ := free_out
  have hW64 : wOf n < 2 ^ 64 := by
    unfold wOf
    have : 2 ^ lowOf n ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
    omega
  refine walk_then hp wFree hwf1 (by simp [AllOf, Stop.RetOk, env1, gotEnv]) H.pc hm1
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
  have hrspc : rspOf mc = fb m0 := (hreg2 _ _ hspF).trans fb_zero
  have hrdic : reg mc .rdi = p := by
    rw [hreg2 _ _ hdiF]; show env1.load 0 80 8 = p; rw [hld H.w80, EqEval.ofNat_toNat_eq]
  have hs2 : SameOutside d.dmem mc.dmem (InRange (fb m0) 8) := fun q hq ↦
    hm2.get?_mem0_ro hwf1 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
      rw [hmF] at hw
      simp only [List.mem_singleton] at hw
      subst hw
      simp only [env1, gotEnv, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN]
      simp at h1 h2
      omega)
  have hkc : Kept d.dmem mc.dmem := hm2.kept_ro hwf1
  have C1 : Run rt S σ m0 σc mc := Run.walk H.run hrt hkc hs2 fun q hq ↦ by
    rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN] at hq
    rw [KeccakGkr.scratch_iff hS0]
    omega
  have hrtc : RtPre rt Sc σc mc := Run.rtPre C1 hrt (d := 160) hrspc (by omega)
  have hpOff : ∀ i < 192 * wOf n, ¬ scratchRet mc Sc (p + BitVec.ofNat 64 i) := fun i hi hs ↦ by
    rw [KeccakGkr.scratchRet_iff (by rw [hrspc, hfbN]; omega) (by rw [hrspc, hfbN]; omega), hrspc, hfbN] at hs
    exact stack_not_born hrt (hsr.mpr ⟨by omega, by omega⟩) (H.pBorn i hi)
  refine call_leaf hpc2 (hfree σc (192 * wOf n)) ⟨freePre_live hrtc
      (by show (reg mc .rdi, _) ∈ _; rw [hrdic]; exact hpLive)
      (by show ∀ i < _, ¬ scratchRet mc Sc (reg mc .rdi + _); rw [hrdic]; exact hpOff),
    hm2.df.trans H.df⟩ fun st3 hpc3 hrsp3 hpost3 ↦ ?_
  obtain ⟨⟨σf, hfp⟩, hdf3⟩ := hpost3
  rw [hrdic] at hfp
  obtain ⟨-, hfp⟩ := hfp.1.resolve_left fun h ↦ hpM.2.2.1 h.1
  set m3 := st3.data with hm3def
  have Ff : Frame rt σc σf (scratch mc Sc) (InRange p (192 * wOf n)) mc m3 := Frame.of_postRel hfp.1 fun _ h ↦ h
  have hscm : ∀ {q : BitVec 64}, scratch mc Sc q → scratch m0 S q := fun {q} hq ↦ by
    rw [KeccakGkr.scratch_iff (by rw [hrspc, hfbN]; omega), hrspc, hfbN] at hq
    rw [KeccakGkr.scratch_iff hS0]
    omega
  have C2 : Run rt S σ m0 σf m3 := Run.step C1 Ff (fun q hq ↦ .inl (hscm hq)) fun q hq ↦ hpB hq
  have hlive : σf.live = σ.live := by rw [hfp.2, H.live, List.erase_cons_head]
  -- The frame above offset `8` and the result, as at 261.
  have hoA := areaOut hpre
  have keep3 : ∀ {q : BitVec 64}, ¬ InRange (fb m0) 8 q → ¬ scratch mc Sc q → ¬ σc.own q →
      ¬ InRange p (192 * wOf n) q → (d.dmem.get? q).isSome → m3.dmem.get? q = d.dmem.get? q :=
    fun {q} h8 hs ho hp' hm ↦ by
      rw [KeccakGkr.Frame.get_eq Ff ho hs hp' (hkc _ hm)]
      exact hs2 _ h8
  have keepF : ∀ {q : BitVec 64}, Rs - 152 ≤ q.toNat → q.toNat < Rs + 8 → m3.dmem.get? q = d.dmem.get? q :=
    fun {q} h1 h2 ↦ by
      have hq : scratchRet m0 S q := hsr.mpr ⟨by omega, h2⟩
      refine keep3 (fun hin ↦ ?_) (fun hs ↦ ?_) (Run.stack_own H.run hrt hq) (fun hb ↦ stack_not_born hrt hq (hpB hb))
        (Run.stack_kept H.run hrt _ hq)
      · rw [Runtime.inRange_iff (by rw [hfbN]; omega), hfbN] at hin; omega
      · rw [KeccakGkr.scratch_iff (by rw [hrspc, hfbN]; omega), hrspc, hfbN] at hs; omega
  have hval : EAt m3.dmem (reg m0 .rdi) (mleValue table point) :=
    FillDbl.eAt_of_agree H.val fun t ht ↦ by
      have hq : ¬ scratchRet m0 S (reg m0 .rdi + BitVec.ofNat 64 t) := area_off hoA hrt.1 t ht
      exact keep3 (fun hin ↦ hq (g.fsr (by unfold InRange at hin ⊢; omega))) (fun hs ↦ hq
        (FillTab.scratchRet_of_scratch (hscm hs))) (FillTab.Frame.not_own H.run (hoA.1 t ht)
          (hoA.2.2.2.2 t ht) id) (fun hb ↦ area_not_born hoA ht (hpB hb))
        (Run.area_kept H.run hoA t ht)
  -- The epilogue.
  have hrsp3' : reg m3 .rsp = fb m0 + 8#64 := by show rspOf m3 = _; rw [hrsp3, hrspc]
  let env6 : Env := Env.ofMachine m3 [(fb m0, 168)] (fun _ ↦ 0) 0
  obtain ⟨hwf6, hm6⟩ : env6.WFRo ∧ Match env6 callS m3 := env_call g hal (Run.stack_kept C2 hrt) hrsp3' _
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
  have hsv : SavedOff σ.own m0 mf := SavedOff.of (fun q hq ↦ by
    cases q <;> simp [calleeSaved] at hq
    · exact hpush 0 (by omega)
    · exact hpush 5 (by omega)
    · exact hpush 1 (by omega)
    · exact hpush 2 (by omega)
    · exact hpush 3 (by omega)
    · exact hpush 4 (by omega)) (KeptOff.trans_kept (Run.keep C2) (hm7.kept_ro hwf6))
  have hret : ∀ j < 8, m3.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) := fun j hj ↦ by
    have ht : (rspOf m0 + BitVec.ofNat 64 j).toNat = Rs + j := EqTabSer.toNat_add (by omega)
    rw [keepF (by omega) (by omega)]
    exact H.ret j hj
  -- The run without the bytes the runtime handed out: it writes the stack and the result.
  have hf : Frame rt σ σf (fun q ↦ scratch m0 S q ∨ InRange (reg m0 .rdi) 24 q) (fun _ ↦ False) m0 mf :=
    FillTab.Frame.drop_born ((KeccakGkr.Frame.congr C2 hdf7).mono
      (W' := fun q ↦ (scratch m0 S q ∨ InRange (reg m0 .rdi) 24 q) ∨ Born σ m0 q)
      (G' := fun q ↦ False ∨ Born σ m0 q)
      (fun q hq ↦ by
        rcases hq with hq | hq | hq
        · exact .inl (.inl hq)
        · exact .inl (.inr hq)
        · exact .inr hq) fun _ h ↦ h.elim)
  refine .done _ (.inl ⟨?_, ?_, σf, hf, hlive, hsv, hm7.df.trans hdf3,
    by rw [hdf7]; exact bytes_of_eAt hoA.2.1 hval⟩)
  · rw [hpc7]
    exact ProverX64V3Clmul.Calib.load_ret (rest := []) g.st hret
  · show reg mf .rsp = _
    rw [hreg7 _ _ hspE]
    exact ProverX64V3Clmul.Calib.frame_rsp (m0 := m0) (m := m3) (rest := []) 160 8

/-- **Three or more coordinates**: from `L11`, `packed_eq`, the rows, `fold_ladder`, `free`, `ret`; or an
allocation failure. -/
theorem pathC_task (hp : Placed code k) (hPE : PackSerSpec rt Sc) (hmal : MallocSpec rt Sc)
    (hfold : FoldLadderSpec rt Sc) (hfree : FreeSpec rt Sc) (hS : taskStack Sc ≤ S)
    (hpre : MleEvalTaskPre rt S σ table point m0) {st : MachineState} (H : AtHead k m0 25 st)
    (hn3 : 3 ≤ (reg m0 .r8).toNat) : Eventually (step1 Host.exe) (TGoal rt S σ table point m0) st :=
  call_task hp hPE hS hpre H hn3 (fun _ h ↦ .inr h) fun _ _ _ H1 ↦
    rows_task hp hmal hS hpre H1 hn3 (fun _ h ↦ .inr h) fun _ _ _ H2 ↦
      fold_task hp hfold hS hpre H2 hn3 fun _ _ H3 ↦ tail_task hp hfree hS hpre H3 hn3

end

end ProverX64V3Clmul.Mle.MleEval.Task
