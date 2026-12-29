module

public import ProverX64V3Clmul.Shim.DecodeHint.Alloc.LoopKit
public meta import ProverX64V3Clmul.Shim.DecodeHint.Cuts
public meta import Elf.X64.Sym.WalkCmd
import Elf.X64.Sym.Cfg.RtPost

/-!
# `decode_hint`'s arm `AllocArm`: `BAD_INPUT` past the allocation

At `err108` (`E108P`) the walk writes the status `BAD_INPUT` at `out`; with no block (capacity `0`)
it returns, else it calls `free` on the sizes' block and returns from `freed` (`FreedP`), the live
blocks the entry's again.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt okq)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre StatusRHintAt)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Model.Shim (Consumes badInput)
open ProverX64V3Clmul.Shim.DecodeOp (eval_eq0)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat unm_of_kept)
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint (code)

set_option Elab.async false

@[expose] public section

sym_walk wE108 := run code (jumpTable code) cuts err108.i err108.S
sym_walk wFreed := run code (jumpTable code) cuts freed.i freed.S

end

public section

variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k Sf : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- **From `freed`**: the return with `BAD_INPUT`. -/
theorem freed_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) (HU m0) freed (FreedP rt σ0 names arms m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  obtain ⟨hdf, hcons, hout, σ2, hrt, hng, hlv⟩ := hA.p
  have hreg : (freed.envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  refine At2.walk hp hA wFreed ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨h1, h2, hdf', hrt', hpost, -⟩ := exit8 hpre hS (wr := [1, 2]) (lim := []) (by decide) hA hreg
    hm hpc (by decide +kernel) (by decide +kernel) (by decide +kernel) hdf hrt
  exact .done _ ⟨h1, h2, hdf', σ2, post_of (fun _ h ↦ h) hpost, hng, hrt'.2, [true], .error badInput,
    hcons, status_congr hout fun i _ ↦ same_nil hA hm (by decide +kernel) _, hlv⟩

/-- **From `err108`**: `BAD_INPUT` at `out`; the return with no block, else the call of `free`
on it and the return. -/
theorem e108_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf + frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) (HU m0) err108 (E108P rt S σ0 names arms m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  obtain ⟨hdf, hcons, σ1, hrt, hng, hcase⟩ := hA.p
  obtain ⟨hS0, hS1, -⟩ := hpre.1.2.1.1
  have hfs : frameSize = 112 := rfl
  set E := err108.envAt k g st.data with hE
  have hreg : E.regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hr1 : E.regions[1]? = some (reg m0 .rdi, 40) := by rw [hreg]; rfl
  have hb0 : E.base 0 = rspOf m0 - BitVec.ofNat 64 frameSize :=
    Env.base_eq (n := frameSize + 8) (by rw [hreg]; rfl)
  have hcap : ((Sym.load 0 32 8).eval E).toNat = fieldOf st.data.dmem (vecA m0) 0 := by
    rw [load_vec hreg (o := 32) 0 rfl, BitVec.toNat_ofNat]
    unfold fieldOf
    rw [Nat.mod_eq_of_lt (LibcWitness.wordOf_lt _ _)]
    rfl
  refine At2.walk hp hA wE108 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the capacity `0`: no block, the return
    have hc0 : fieldOf st.data.dmem (vecA m0) 0 = 0 := by
      simp only [CondsOk, AllOf, eval_eq0, decide_eq_true_eq, and_true] at hc
      rw [← hE, hcap] at hc
      exact hc
    have hlv : σ1.live = σ0.live := by
      rcases hcase with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd hc0 h
    obtain ⟨h1, h2, hdf', hrt', hpost, -⟩ := exit8 hpre hS (wr := [1, 2]) (lim := [(1, 0, 8)])
      (by decide) hA hreg hm hpc (by decide +kernel) (by decide +kernel) (by decide +kernel) hdf hrt
    exact .done _ ⟨h1, h2, hdf', σ1, post_of (fun _ h ↦ h) hpost, hng, hrt'.2, [true],
      .error badInput, hcons, bad_out hm hr1 (by decide +kernel), hlv⟩
  · -- the block: the call of `free`
    obtain ⟨hcn, hp0, hlv, hH⟩ : fieldOf st.data.dmem (vecA m0) 0 ≠ 0 ∧
        BitVec.ofNat 64 (fieldOf st.data.dmem (vecA m0) 1) ≠ 0 ∧
        σ1.live = (BitVec.ofNat 64 (fieldOf st.data.dmem (vecA m0) 1),
          4 * fieldOf st.data.dmem (vecA m0) 0) :: σ0.live ∧
        Handed S σ0 σ1 (fun _ ↦ False) m0 st.data
          (BitVec.ofNat 64 (fieldOf st.data.dmem (vecA m0) 1)) (4 * fieldOf st.data.dmem (vecA m0) 0) := by
      rcases hcase with ⟨h, -⟩ | h
      · exfalso
        simp only [CondsOk, AllOf, eval_eq0, and_true] at hc
        rw [← hE, hcap, h] at hc
        simp at hc
      · exact h
    set p := BitVec.ofNat 64 (fieldOf st.data.dmem (vecA m0) 1) with hpdef
    set n := 4 * fieldOf st.data.dmem (vecA m0) 0 with hndef
    have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk
    have hrt1 := leaf_rt hpre hS hA hreg hm (lim := [(0, 0, 8), (1, 0, 8)]) (by decide +kernel)
      (by decide) hrt
    have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 frameSize := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) (by decide +kernel)]
      show E.base 0 + BitVec.ofInt 64 0 = _
      rw [hb0, BitVec.ofInt_ofNat, BitVec.add_zero]
    have hrdi1 : reg st1.data .rdi = p := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.load 0 40 8) (by decide +kernel)]
      exact load_vec hreg (o := 40) 1 rfl
    have hRt : RtPre rt Sf σ1 st1.data := Callees.rtpre_off hpre.1 hSf (by decide) hrsp1 hk1 hrt1.1
    have hout1 := bad_out hm hr1 (by decide +kernel)
    -- the bytes of `decode_hint`'s regions at the call: the function's
    have hentE : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
        ∀ t < n, Ent σ0 S frameSize m0 [] (b + BitVec.ofNat 64 t) := by
      intro r b n hr t ht
      rw [hreg, List.append_nil] at hr
      exact (regs8_ent hpre hS _ (List.mem_of_getElem? hr)).2 t ht
    have hown1 : ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a := fun a ha ↦
      (hrt1.1.2.2.2 a ha).elim .inl fun h ↦ h.elim .inr fun ⟨_, hr, _⟩ ↦ by cases hr
    have hblk : ∀ a, InRange p n a → σ0.own a ∨ Unm m0 a := fun a h ↦ handed_byte hH h
    have hoffS : ∀ i < n, ¬ scratchRet st1.data Sf (p + BitVec.ofNat 64 i) := fun i hi hs ↦ by
      obtain ⟨h1, h2⟩ := Callees.scratchRet_stack hpre.1 hSf (by decide) hrsp1 hs
      exact Callees.not_stack hpre.1 (Callees.oldOk_nil S _ m0)
        ((hblk _ (inRange_lt hi)).imp_right .inl) h1 h2
    refine Eventually.bind (At2.call hA hm hpc (hfree σ1 n) ⟨⟨hRt, .inr ⟨(by rw [hrdi1, hlv]; exact List.mem_cons_self ..),
        (by rw [hrdi1]; exact fun i hi ↦ hk _ (hH.1 i hi)), (by rw [hrdi1]; exact ⟨hH.2.1, hoffS⟩)⟩⟩,
        (hm.df).trans hdf⟩ rfl (B := freed) (σ := []) (res := [])
      (resM := []) (p := 8) (lim := [(0, 0, 8), (1, 0, 8)]) (clim := []) (cp := [])
      (Rc := fun a ↦ σ1.own a ∨ scratch st1.data Sf a ∨ InRange p n a ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h ↦ freed_final hp hpre hS h
    intro st2 ⟨⟨σ2, hcase2, hhole⟩, hdf2⟩
    rw [hrdi1] at hcase2
    obtain ⟨hrp, hlv2⟩ : RtPostRel rt Sf σ1 σ2 (InRange p n) (InRange p n) st1.data st2.data ∧
        σ2.live = σ1.live.erase (p, n) := by
      rcases hcase2 with ⟨h0, -⟩ | ⟨-, h1, h2⟩
      · exact absurd h0 hp0
      · exact ⟨h1, h2⟩
    have hRc : ∀ a, (σ1.own a ∨ scratch st1.data Sf a ∨ InRange p n a ∨
        (st1.data.dmem.get? a).isNone) → OutD σ0 S m0 a ∨ Unm m0 a := by
      rintro a (h | h | h | h)
      · exact (hown1 a h).imp_left .inl
      · exact .inl (Callees.scratch_out hpre.1 hSf hrsp1 h)
      · exact (hblk a h).imp_left .inl
      · exact hk1.out (fun _ ho ↦ .inl ho) h
    have hnotRc : ∀ a, Ent σ0 S frameSize m0 [] a → ¬ (σ1.own a ∨ scratch st1.data Sf a ∨
        InRange p n a ∨ (st1.data.dmem.get? a).isNone) := fun a he h ↦ by
      rcases hRc a h with h | h
      · exact he.2 h
      · exact not_ent_of (.inr h) he
    refine ⟨⟨hrp.2.2.2.1.mono fun a h ↦ ?_, hRc, fun r b n hr t ht h ↦ hnotRc _ (hentE r b n hr t ht) h,
        hrp.keepFree.call fun a h ↦ h.elim (fun h ↦ ⟨.inl h, hown1 a h⟩) fun h ↦ ⟨.inr (.inr (.inl h)), hblk a h⟩,
        hrp.1.1⟩, (fun c hc ↦ by cases hc), fresh2_none (Nat.le_of_eq rfl),
      (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq), fun a h ↦ ?_, ?_⟩
    · rcases h with h | h | h | h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inl (.inr (.inl h)))
      · exact .inr (.inl (.inr (.inr (.inl h))))
      · exact .inr (.inl (.inr (.inr (.inr h))))
    · rcases h with h | h
      · exact .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) h)
      · exact .inr (.inl h)
    · -- `FreedP`: the status kept, the runtime at `σ2`, the block the runtime's again
      have hown2 : ∀ a, σ2.own a → σ0.own a ∨ Unm m0 a := fun a ha ↦ by
        rcases hrp.2.2.2.2.1 a ha with h | h | h
        · exact hown1 a h
        · exact hk1.isNoneRt h
        · exact hblk a h
      refine ⟨hdf2, hcons, status_congr hout1 fun i hi ↦ hrp.2.2.2.1 _ fun h ↦ ?_, σ2,
        ⟨⟨hrp.2.1, hrp.2.2.1, hrt1.1.2.2.1.trans hrp.tail, fun a ha ↦ (hown2 a ha).elim .inl fun h ↦ .inr (.inl h)⟩,
          hrt1.2.trans hhole⟩, hown2, by rw [hlv2, hlv, List.erase_cons_head]⟩
      exact hnotRc _ (hentE 1 _ _ hr1 i (by omega)) h

end

end ProverX64V3Clmul.Shim.DecodeHint
