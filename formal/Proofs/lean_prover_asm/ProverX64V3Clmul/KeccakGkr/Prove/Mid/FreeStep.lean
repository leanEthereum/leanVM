module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FreeState
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKit
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.WalksFree
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsSpec
public import ProverX64V3Clmul.KeccakGkr.Prove.Steps
public import ProverAsm.Heavy

/-!
# `Witness::prove`'s `free` of one of the run's blocks, as a step between cuts (x86-64)

`free_stepM`: from a cut `A` over the entry's regions and blocks of the run (`MidRun`, the block
`b` first), a walk's leaf that writes only the return address (`cstk`) and calls `free(b)` reaches
the cut `B` of `free`'s return with the run without `b`, every other block and the frame above the
callee's stack (region `0`'s bytes from `16`: the code offsets) as they were.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

public section

variable [Host] {k : Nat} {c : Call}

/-- **A `free` of one of the run's blocks** `b` from a leaf `st1` of a walk from a cut `A` (RSP `8`
into the frame's region, the leaf's writes in `cstk`): at `B`, with the run without `b`, its blocks
and the frame's bytes from region `0`'s `16` on as at `st`. -/
theorem free_stepM (he : Entry c) (hfree : FreeSpec c.rt c.S) {A B : Cut2}
    {PA PB : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st) (hA0 : A.rs[0]? = some (17, 2016))
    (hdf : st.data.df = false) {b : Region} {bl : List Region} (hrun : MidRun c (b :: bl) st.data)
    (hregs : ∀ p, InRegs (A.envAt k g st.data) p → (¬Out c p ∧ (c.m0.dmem.get? p).isSome) ∨
      ∃ b' ∈ bl, InRange b'.1 b'.2 p)
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i))
    (hW : writesWithin S [cstk] = true) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hrdi : reg st1.data .rdi = b.1) {pB : Nat}
    (hok : callOk2 [] [] [] A B pB S lim0 [cstk] [] = true)
    (hcv : (A.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [] []) A B) = true)
    (hB0 : B.rs[0]? = some (17, 2016)) (hBlen : B.rs.length ≤ pB) (hBal : B.aliases = [])
    (hBbd : B.bounds = [alignFact 0 16])
    (hPB : ∀ d : MachineData, d.df = false → MidRun c bl d →
      (∀ b' ∈ bl, AgreeOn st.data.dmem d.dmem b'.1 b'.2) →
      AgreeOn st.data.dmem d.dmem (c.base + BitVec.ofNat 64 16) 2000 → PB g d) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 k c.m0 2008 (Out c) NoH B PB g st2) st1 := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  let env := A.envAt k g st.data
  have hb0 := region0 hA hA0
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : Kept c.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InLim env [cstk]) :=
    hm.sameOutside_within hA.wf hW
  -- The leaf's writes: the frame's first `8` bytes.
  have hcst : ∀ p, InLim env [cstk] p → c.base.toNat ≤ p.toNat ∧ p.toNat < c.base.toNat + 8 :=
    fun p ⟨q, hq, b', sz, hb', hlo, hhi⟩ ↦ by
      simp only [cstk, List.mem_singleton] at hq
      subst hq
      rw [hb0] at hb'
      cases hb'
      simp only at hlo hhi
      omega
  have hstk : ∀ p, InLim env [cstk] p → scratchRet c.m0 c.n p := fun p hp ↦ by
    have := hcst p hp
    rw [he.stack_iff]
    omega
  obtain ⟨⟨lines, σc, hr⟩, hpos, hdj⟩ := hrun
  have hr1run : RunAt c lines (b :: bl) (sp1 c) σc st1.data :=
    hr.write he hk1 hs1 fun p hp ↦ .inl (hstk p hp)
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hrs1 : (rspOf st1.data).toNat = c.base.toNat + 8 := by
    rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
    omega
  have hpre := hr1run.rtPre he hr1
  have hlive : (reg st1.data .rdi, b.2) ∈ σc.live := by
    rw [hrdi]; exact (hr1run.blocks b List.mem_cons_self).1
  obtain ⟨hbm, hbw, hbnz, -⟩ := hpre.2.2.1.2.2 _ hlive
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  have hbne : (reg st1.data .rdi) ≠ 0 := hbnz
  rw [hrdi] at hbne
  -- `b` is apart from the other blocks.
  have hap : ∀ b' ∈ bl, ∀ p, InRange b'.1 b'.2 p → ¬InRange b.1 b.2 p := fun b' hb' p h' ↦ by
    have hbw' := hbw
    rw [hrdi] at hbw'
    exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (List.rel_of_pairwise_cons hdj hb') hbw'
      (hpre.2.2.1.2.2 _ (hr1run.blocks b' (.tail _ hb')).1).2.1 h'
  refine (At2.call hA hm hpc (hfree σc b.2) ⟨⟨hpre, .inr ⟨hlive, hbm, hbw⟩⟩, hdf1⟩ rfl
    (σ := []) (res := []) (resM := []) (p := pB) (lim := lim0) (clim := [cstk]) (cp := [])
    (Rc := RcOf c env) hok fun st2 hq ↦ ?_).mono fun _ h ↦ h
  obtain ⟨⟨σ2, hcase⟩, hdf2⟩ := hq
  rcases hcase with ⟨h0, -⟩ | ⟨-, hpost, hl⟩
  · exact absurd (h0.symm.trans hrdi).symm hbne
  rw [hrdi] at hpost hl
  have hrun2 := hr1run.free he hr1 hpos hdj hpost hl
  have hf := ProverX64V3Clmul.KeccakGkr.Frame.of_post hpost
  have hg' : gC [] [] [] env st2.data = g := rfl
  refine ⟨callEff_rt he hA hA0 hk01 hr1run hr1 (List.mem_singleton_self _)
      (Wx := InRange b.1 b.2) (fun p h ↦ .inr (.inl ⟨b, List.mem_cons_self, h⟩))
      (fun p hp ↦ (hregs p hp).imp_right fun ⟨b', hb', hin⟩ ↦
        ⟨⟨b', .tail _ hb', hin⟩, fun hx ↦ absurd hx (hap b' hb' p hin)⟩)
      hpost.1.2 hpost.2.2.2.1 hpost.1.1 _ _,
    fun q hq ↦ (by cases hq), fresh2_none hBlen, fun q hq ↦ (by rw [hBal] at hq; cases hq),
    fun q hq ↦ ?_, fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) hcv (H' := NoH _)
      (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h), ?_⟩
  · rw [hBbd, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (B.regions (gC [] [] [] env st2.data))[0]? = _
    rw [Cut.regions_get, hB0]
    show some (g 17, 2016) = _
    rw [hA.fixed.base_eq]
  refine hPB st2.data hdf2 ⟨⟨lines, σ2, hrun2⟩, fun q hq ↦ hpos q (.tail _ hq),
    (List.pairwise_cons.mp hdj).2⟩ (fun b' hb' i hi ↦ ?_) (fun i hi ↦ ?_)
  · have hin := inRange_of_lt b'.1 hi
    obtain ⟨hno, hmap⟩ := hr1run.block_off (.tail _ hb') hin
    have hns : ¬scratchRet c.m0 c.n (b'.1 + BitVec.ofNat 64 i) :=
      he.block_not_stack hr1run (.tail _ hb') hin
    rw [hf.2.2.2.1 _ fun hx ↦ ?_, hs1 _ fun hx ↦ hns (hstk _ hx)]
    rcases hx with hx | hx | hx | hx
    · exact hno hx
    · exact hns (he.scratch_call hr1 hx)
    · exact hap b' hb' _ hin hx
    · exact not_isNone_of_isSome hmap hx
  · -- The frame's bytes from `16` on: above the callee's stack and the leaf's writes.
    have e : c.base + BitVec.ofNat 64 16 + BitVec.ofNat 64 i = c.base + BitVec.ofNat 64 (16 + i) :=
      add_add_ofNat _ _ _
    rw [e]
    have hq := he.frame_stack (i := 16 + i) (by omega)
    have hqn : (c.base + BitVec.ofNat 64 (16 + i)).toNat = c.base.toNat + (16 + i) :=
      toNat_add_ofNat _ _ (by omega)
    have hmap : (st1.data.dmem.get? (c.base + BitVec.ofNat 64 (16 + i))).isSome :=
      hk01 _ (he.stack_mapped hq)
    have hG : ∀ p, oldLine c p → ¬scratchRet c.m0 c.n p := fun _ hp ↦ (he.oldLine_off hp).1
    rw [hf.2.2.2.1 _ fun hx ↦ ?_, hs1 _ fun hx ↦ by have := hcst _ hx; omega]
    rcases hx with hx | hx | hx | hx
    · exact ProverX64V3Clmul.KeccakGkr.Frame.not_own he.rt hr1run.frame hG hq hx
    · rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)] at hx
      omega
    · exact he.block_not_stack hr1run List.mem_cons_self hx hq
    · exact not_isNone_of_isSome hmap hx

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.free_stepM
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.RunAt.free
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.FK.keep
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.At2.enter
#guard_axioms ProverX64V3Clmul.Runtime.WakeLoop.wake_loopG

end ProverX64V3Clmul.KeccakGkr.Prove
