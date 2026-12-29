module

public import ProverX64V3Clmul.Shim.DecodeHint.Names.Leaves
public meta import ProverX64V3Clmul.Shim.DecodeHint.Names.Kit
public meta import Elf.X64.Sym.WalkCmd

/-!
# `decode_hint`'s arm `WitnessStack`

Kind `6`: the name (word `2`) copied by `string_of`, then words `3` and `4` below `2^32`. The
hint at `chk`: the name's `Vec<u8>` (capacity, pointer, length) at `16`, `24`, `32`. XMM0 is
unknown after the call (`withLanes`). The walks and their leaves' checks in one module (rule 14).
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Start (DecodeHintPre)
open ProverX64V3Clmul.Shim.StartK (StringOfSpec)
open ProverX64V3Clmul.Shim.Callees (NoH objAddrs)
open ProverX64V3Clmul.Shim.DecodeOp (toNat_trunc32)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint (code)

set_option Elab.async false

@[expose] public section

sym_walk wArm6 := run code (jumpTable code) cuts (arm 337).i (arm 337).S
sym_walk wNm6 := run code (jumpTable code) cuts (nm 343).i (nm 343).S
sym_walk wStr6 := run code (jumpTable code) cuts (withLanes (strRet 347)).i (withLanes (strRet 347)).S

/-- `WitnessStack`'s ghosts at `chk`: the name's `Vec`, words `3` and `4`; XMM0 the length alone. -/
def σ6 : List (Nat × Sym) :=
  [(22, .bin .or .W64 (.un .trunc .W32 (.var 43)) (.bin .shl .W64 (.bin .shr .W64 (.var 43) (.lit 32))
      (.lit 32))),
    (23, .load 3 24 8), (24, .load 3 32 8), (25, .bin .shr .W64 (.load 3 32 8) (.lit 32)), (26, .var 42),
    (27, .bin .shr .W64 (.var 42) (.lit 32)), (28, .lit 40), (29, .lit 6), (30, .var 44)] ++
  (List.range 7).map fun i ↦ (31 + i, .lit 0)

end

public section

variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k Sf Ss : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- **`WitnessStack`**: the name copied, words `3` and `4` below `2^32`. -/
theorem arm6_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) (hstr : StringOfSpec rt Ss)
    (hSs : Ss + frameSize ≤ S) (hK : w m0 1 = 6)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (arm 337) (ArmP rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  have hreg : ((arm 337).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval ((arm 337).envAt k g st.data)).toNat =
      w m0 (o / 8) := fun o h1 h2 ↦ toNat_rec hpre hS hA hreg (by decide) (fun _ h ↦ h.elim) h1 h2
  have hcnt : ((Sym.var 2).eval ((arm 337).envAt k g st.data)).toNat = names.length := by
    have h2 : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
    show (g 2).toNat = _
    rw [h2]
    exact hpre.2.1
  have ha := nameArm_6 hK (names := names) (armSizes := arms)
  refine At2.walk hp hA wArm6 ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  all_goals simp only [CondsOk, AllOf, DecodeOp.eval_not, eval_ult2, hcnt,
    hR 16 rfl (by decide), Nat.reduceDiv, Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq,
    decide_eq_false_iff_not, and_true] at hc
  -- the index not below the names' count
  · exact .done _ (idx_err hpre hS hA hreg hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) ha (by omega))
  -- the name's read, the call of `string_of`
  have hj : w m0 2 < names.length := by omega
  have hN := nm_at hpre hS rfl rfl hA hreg hm hpc (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (hR 16 rfl (by decide)) hj
  refine At2.walk hp hN wNm6 ⟨rfl, trivial⟩ ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
  refine Eventually.bind (str_call hpre hS hstr hSs rfl hN hm2 hpc2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)) fun st3 hS3 ↦ ?_
  have hL3 := at_lanes hS3
  have hreg3 := cut_regions (ex := []) rfl hL3 rfl
  have hR3 : ∀ o, o % 8 = 0 → o < 88 →
      ((Sym.load 3 o 8).eval ((withLanes (strRet 347)).envAt k _ st3.data)).toNat = w m0 (o / 8) :=
    fun o h1 h2 ↦ toNat_rec hpre hS hL3 hreg3 (by decide) (fun _ h ↦ h.elim) h1 h2
  have hgd : ∀ hj : w m0 2 < names.length, names[w m0 2] = names.getD (w m0 2) "" := fun hj ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  refine At2.walk hp hL3 wStr6 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st4 ⟨hm4, hc4, hpc4⟩ ↦ ?_, fun st4 ⟨hm4, hc4, hpc4⟩ ↦ ?_, fun st4 ⟨hm4, hc4, hpc4⟩ ↦ ?_,
      fun st4 ⟨hm4, hc4, hpc4⟩ ↦ ?_, fun st4 ⟨hm4, hc4, hpc4⟩ ↦ ?_, fun st4 ⟨hm4, hc4, hpc4⟩ ↦ ?_,
      trivial⟩
  all_goals cond_simp hR3 hc4
  -- `ALLOC_FAILED`
  · exact .done _ (str_failed hpre hS hL3 hreg3 hm4 hpc4 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hc4 ha)
  -- word `3` not below `2^32`, no block
  · obtain ⟨c1, c2, c3⟩ := hc4
    exact .done _ (str_bad_ret hpre hS hL3 hreg3 hm4 hpc4 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ‹_› ha fun _ ↦ by
        simp (disch := omega) only [u32Of_neg, fail_bind])
  -- word `3` not below `2^32`, the name's block: freed
  · obtain ⟨c1, c2, c3⟩ := hc4
    exact str_bad_free hpre hS hfree hSf hL3 hreg3 hm4 (lim := [(1, 0, 8)]) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hpc4 (by decide +kernel) (by decide +kernel) ‹_› ‹_› ha
      fun _ ↦ by simp (disch := omega) only [u32Of_neg, fail_bind]
  -- words `3` and `4` below `2^32`: the hint at `chk`
  · obtain ⟨h4, h3, hc42⟩ := hc4
    refine chk_final hp hpre hS hfree hSf _ _ _ rfl (name_chk hpre hS hL3 hreg3 rfl hm4 hpc4 (σ := σ6)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hc42 ha
      (h := .witnessStack (names.getD (w m0 2) "") (w m0 3) (w m0 4)) (used := 3)
      (fun hj ↦ by rw [u32Of_pos h3, u32Of_pos h4, hgd hj]; rfl) rfl (by decide)
      (lit_lt (n := 6) (by decide))
      (by show ((Sym.load 3 32 8).eval _).toNat < 2 ^ 32; rw [hR3 32 rfl (by decide)]; exact h4) fun σ1 hn ↦ ?_)
    exact witness_hint (.inl rfl) (pair32' _ (.var 42)) (split_word _ (.var 43)) rfl hn fun hv ↦
      ⟨rfl, wmod hR3 3 (hw := h3), wmod hR3 4 (hw := h4), hv⟩
  -- word `4` not below `2^32`, no block
  · obtain ⟨c1, c2, c3, c4⟩ := hc4
    exact .done _ (str_bad_ret hpre hS hL3 hreg3 hm4 hpc4 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) ‹_› ha fun _ ↦ by
        simp (disch := omega) only [u32Of_pos, u32Of_neg, fail_bind, pure_bind])
  -- word `4` not below `2^32`, the name's block: freed
  · obtain ⟨c1, c2, c3, c4⟩ := hc4
    exact str_bad_free hpre hS hfree hSf hL3 hreg3 hm4 (lim := [(1, 0, 8)]) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hpc4 (by decide +kernel) (by decide +kernel) ‹_› ‹_› ha
      fun _ ↦ by simp (disch := omega) only [u32Of_pos, u32Of_neg, fail_bind, pure_bind]

end

end ProverX64V3Clmul.Shim.DecodeHint
