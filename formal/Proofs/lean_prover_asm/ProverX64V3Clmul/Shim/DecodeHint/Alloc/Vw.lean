module

public import ProverX64V3Clmul.Shim.DecodeHint.Alloc.Loop
public meta import ProverX64V3Clmul.Shim.DecodeHint.Cuts
public meta import Elf.X64.Sym.WalkCmd

/-!
# `decode_hint`'s arm `AllocArm`: after `vec_with`

At `vwRet` (`VwP`) the walk tests `vec_with`'s capacity: all ones, `ALLOC_FAILED` (its status at
`out`) and the return; else it copies the `Vec` to the frame's words at `32` and goes to `vwCp`
(`CpP`, `vecAt_copy`), then the sizes (`cp_final`).
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt okq)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre StatusRHintAt)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Model.Shim (Consumes allocFailed)
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint (code)

set_option Elab.async false

@[expose] public section

sym_walk wVw := run code (jumpTable code) cuts vwRet.i vwRet.S

end

public section

/-- The capacity all ones, as the walk's literal. -/
theorem cap_ones : (2 : Nat) ^ 64 - 1 = 18446744073709551615 := by decide

variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k Sf : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- **From `vwRet`**: `ALLOC_FAILED` and the return, or the `Vec` copied to the frame and the
sizes. -/
theorem vw_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf + frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) (HU m0) vwRet (VwP rt S σ0 arms m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  obtain ⟨hdf, ⟨hK, hn, hle, harm⟩, h45, h46, σ1, hrt, hng, hout⟩ := hA.p
  have hreg : (vwRet.envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hr1 : (vwRet.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 40) := by rw [hreg]; rfl
  have hr0 : (vwRet.envAt k g st.data).regions[0]? =
      some (rspOf m0 - BitVec.ofNat 64 frameSize, frameSize + 8) := by rw [hreg]; rfl
  refine At2.walk hp hA wVw ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  all_goals simp only [CondsOk, AllOf, eval_eqN _ _ n64_lt, decide_eq_true_eq,
    decide_eq_false_iff_not, and_true] at hc
  · -- `ALLOC_FAILED`: its status at `out`, the return
    obtain ⟨hp32, hlv⟩ : (g 43).toNat % 2 ^ 32 = allocFailed ∧ σ1.live = σ0.live := by
      rcases hout with ⟨-, h, hlv⟩ | ⟨hcn, -⟩
      · exact ⟨h, hlv⟩
      · exact absurd (show (18446744073709551615 : Nat) < 2 ^ 32 from hc ▸ hcn ▸ hn) (by decide)
    obtain ⟨h1, h2, hdf', hrt', hpost, -⟩ := exit8 hpre hS (wr := [1, 2]) (lim := [(1, 0, 8)])
      (by decide) hA hreg hm hpc (by decide +kernel) (by decide +kernel) (by decide +kernel) hdf hrt
    exact .done _ ⟨h1, h2, hdf', σ1, post_of (fun _ h ↦ h) hpost, hng, hrt'.2, [false],
      .error allocFailed, alloc_failed hK hn hle,
      status_u32 hm hr1 (by decide +kernel) (v := .un (.bytes 0 4) .W64 (.var 43)) (by decide +kernel)
        (by rw [eval_bytes04, Nat.mod_mod]; exact hp32), hlv⟩
  · -- the `Vec`: copied to the frame's words at `32`
    have hnew : VwNew S σ0 σ1 m0 st.data (w m0 4) (g 42).toNat (g 43).toNat (g 44).toNat :=
      hout.resolve_left fun h ↦ hc (h.1.trans cap_ones)
    have hk := hm.kept_ro hA.wf
    have hkeep : ∀ a, ¬ scratchRet m0 S a → st'.data.dmem.get? a = st.data.dmem.get? a :=
      fun a hs ↦ frame_kept hpre hS hA hreg hm (o := 32) (n := 56) (by decide +kernel) (by decide) hs
    have hvec : VecAt st'.data.dmem m0 (g 42).toNat (g 43).toNat (g 44).toNat :=
      vecAt_copy hm hr0 (by decide) (by decide +kernel)
    obtain ⟨hc0, hl0, hcase⟩ := hnew
    have hrt1 : RtH rt σ0 m0 σ1 st'.data :=
      leaf_rt hpre hS hA hreg hm (lim := [(0, 32, 56)]) (by decide +kernel) (by decide) hrt
    have harm1 : ArmAt m0 arms (arms.drop (w m0 4)) st'.data.dmem :=
      harm.congr fun t ht ↦ hkeep _ (arm_not_scr hpre ht)
    have hnew1 : VwNew S σ0 σ1 m0 st'.data (w m0 4) (g 42).toNat (g 43).toNat (g 44).toNat := by
      refine ⟨hc0, hl0, ?_⟩
      rcases hcase with h0 | ⟨hn0, hp0, hp4, hlt, hH, hlv⟩
      · exact .inl h0
      · exact .inr ⟨hn0, hp0, hp4, hlt, Callees.handed_kept hH hk, hlv⟩
    have hP : CpP rt S σ0 arms m0 (gOf [] (vwRet.envAt k g st.data)) st'.data :=
      ⟨(hm.df).trans hdf, ⟨hK, hn, hle, harm1⟩, h45, h46, σ1, (g 42).toNat, (g 43).toNat,
        (g 44).toNat, hrt1, hng, hvec, hnew1⟩
    exact cp_final hp hpre hS hfree hSf (At2.next hA hm hpc (B := vwCp) (σ := []) (p := 8)
      (lim := [(0, 32, 56)]) (by decide +kernel) (fresh2_none (by decide))
      (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) fun _ h ↦ h) hP)

end

end ProverX64V3Clmul.Shim.DecodeHint
