module

public import ProverX64V3Clmul.Shim.DecodeHint.Alloc.Step
public import ProverX64V3Clmul.Shim.DecodeHint.Alloc.Free
public meta import ProverX64V3Clmul.Shim.DecodeHint.Cuts
public meta import Elf.X64.Sym.WalkCmd

/-!
# `decode_hint`'s arm `AllocArm`: the sizes' loop

Past the copy (`vwCp`, `CpP`): for `n = 0` words `2` and `3` are checked and the hint goes to
`chk` (`BAD_INPUT` at `err108` otherwise); else the loop starts at index `0`. Each turn of the loop
(`szLoop`, `SzP`) reads size `i` (region `8`): not below `2^32`, `err108`; else it stores its `u32`
in the block's slot `i` (region `9`) and the length `i + 1`; at the last size words `2` and `3`
are checked as for `n = 0`, else the next turn (`sz_final`, by the sizes left). The call of
`grow_one` is dead: the length `i` is below the capacity `n`.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt okq)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre StatusRHintAt)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Model.Shim (Consumes badInput)
open ProverX64V3Clmul.Shim.DecodeOp (u32At u64At digit_eq toNat_trunc32 toNat_shr32 eval_eq0 eval_not)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat unm_of_kept)
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint (code)

set_option Elab.async false

@[expose] public section

sym_walk wCp := run code (jumpTable code) cuts vwCp.i vwCp.S
sym_walk wSz := run code (jumpTable code) cuts szLoop.i szLoop.S

/-- `AllocArm`'s ghosts at `chk`: the `Vec`'s pointer in RAX (its halves), words `2` and `3`, RSI
as it is, the capacity's halves, the offset `40`, the tag `4`, the length (XMM0's lane `lane`). -/
def σChk (lane : Sym) : List (Nat × Sym) :=
  [(22, .bin .or .W64 (.un .trunc .W32 (.load 0 40 8))
      (.bin .shl .W64 (.bin .shr .W64 (.load 0 40 8) (.lit 32)) (.lit 32))),
    (23, .load 3 16 8), (24, .load 3 24 8), (25, .reg .rsi), (26, .load 0 32 4), (27, .load 0 36 4),
    (28, .lit 40), (29, .lit 4), (30, lane)] ++ (List.range 7).map fun i ↦ (31 + i, .lit 0)

/-- The loop's ghosts at its start: R15 `8 n`, RBP `0`, region `8` at the sizes, region `9` at the
`Vec`'s pointer. -/
def σSz0 : List (Nat × Sym) :=
  [(45, .bin .shl .W64 (.var 45) (.lit 3)), (46, .var 46), (47, .lit 0), (51, .var 46),
    (52, .load 0 40 8)]

/-- The loop's ghosts at its next turn: RBP `8` more, regions `8` and `9` one size on. -/
def σSzS : List (Nat × Sym) :=
  [(45, .var 45), (46, .var 46), (47, .bin .add .W64 (.lit 8) (.var 47)),
    (51, .bin .add .W64 (.var 46) (.bin .add .W64 (.lit 8) (.var 47))),
    (52, .bin .add .W64 (.load 0 40 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 48 8) (.lit 1)) (.lit 4)))]

end

public section

/-! ## Words -/

theorem toNat_shl3 [Kraken.Labels] (E : Env) (x : Sym) :
    ((Sym.bin .shl .W64 x (.lit 3)).eval E).toNat = (x.eval E).toNat * 8 % 2 ^ 64 := by
  show (BinOp.apply .shl .W64 (x.eval E) (BitVec.ofNat 64 3)).toNat = _
  have hs : shiftCount .W64 (BitVec.ofNat 64 3) = 3 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hs, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k Sf : Nat}

omit [Host] in
/-- A size of the first `n`, in `arms.take n`. -/
theorem getD_mem_take {i n : Nat} (hi : i < n) (hn : n ≤ arms.length) :
    arms.getD i 0 ∈ arms.take n := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have h := List.getElem_mem (l := arms.take n) (n := i) (by rw [List.length_take]; omega)
  rwa [List.getElem_take] at h

omit [Host] in
/-- The first `n` sizes below `2^32`, each of them. -/
theorem take_lt {n : Nat} (hn : n ≤ arms.length) (h : ∀ j < n, arms.getD j 0 < 2 ^ 32) :
    ∀ x ∈ arms.take n, x < 2 ^ 32 := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  rw [List.length_take] at hj
  have := h j (by omega)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    ← List.getElem_take (h := by rw [List.length_take]; omega)] at this

/-! ## The loop -/

/-- **From `szLoop`**, `decode_hint`'s end, by the sizes left (`8 n` less RBP): size `i` not below
`2^32`, `err108`; else its `u32` stored, and at the last size words `2` and `3` checked (`chk`, or
`err108`), before it the next turn; the call of `grow_one` dead (the length below the capacity). -/
theorem sz_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf + frameSize ≤ S) :
    ∀ (N : Nat) (g : Nat → BitVec 64) (st : MachineState), 8 * w m0 4 - (g 47).toNat = N →
      At2 k m0 frameSize (OutD σ0 S m0) (HU m0) szLoop (SzP rt S σ0 arms m0) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro g st hN hA
  obtain ⟨hdf, ⟨hK, hn, hle, harm⟩, h45, h46, σ1, q, i, hrt, hng, hvec, h47, hin, hq0, hq4, hlt, hH,
    hlv, hel⟩ := hA.p
  obtain ⟨hreg, -, hr9, hL32, hL48, hsz8⟩ := sz_at hpre hS hA h46 h47 hvec hin hle hn
  have hR : ∀ o, o % 8 = 0 → o < 88 →
      ((Sym.load 3 o 8).eval (szLoop.envAt k g st.data)).toNat = w m0 (o / 8) :=
    fun o h1 h2 ↦ toNat_rec hpre hS hA hreg (by decide) (hu_rec (fun _ h ↦ h) hpre hS) h1 h2
  have hq64 : q < 2 ^ 64 := by rw [← hvec.2.1]; exact LibcWitness.wordOf_lt _ _
  have hlive : (BitVec.ofNat 64 q, 4 * w m0 4) ∈ σ1.live := by rw [hlv]; exact List.mem_cons_self ..
  have hadd : ((Sym.bin .add .W64 (.lit 8) (.var 47)).eval (szLoop.envAt k g st.data)).toNat =
      8 + 8 * i := by
    show (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 47)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [ofNat_toNat_eq h47, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt64' (by omega))]
  -- the walk's tests
  have c45 : (SBool.cmp .eq .W64 (.var 45) (.bin .add .W64 (.lit 8) (.var 47))).eval
      (szLoop.envAt k g st.data) = decide (w m0 4 = i + 1) := by
    rw [eval_eqS, show ((Sym.var 45).eval (szLoop.envAt k g st.data)).toNat = 8 * w m0 4 from h45,
      hadd]
    exact decide_eq_decide.mpr (by omega)
  have cLen : (SBool.cmp .eq .W64 (.load 0 48 8) (.load 0 32 8)).eval (szLoop.envAt k g st.data) =
      decide (i = w m0 4) := by
    rw [eval_eqS, hL48, hL32]
  have cSz : (SBool.cmp .eq .W64 (.bin .shr .W64 (.load 8 0 8) (.lit 32)) (.lit 0)).eval
      (szLoop.envAt k g st.data) = decide (arms.getD i 0 < 2 ^ 32) := cond_hi hsz8
  have c2 : (SBool.cmp .eq .W64 (.bin .shr .W64 (.load 3 16 8) (.lit 32)) (.lit 0)).eval
      (szLoop.envAt k g st.data) = decide (w m0 2 < 2 ^ 32) := cond_hi (hR 16 rfl (by decide))
  have c3 : (SBool.cmp .eq .W64 (.bin .shr .W64 (.load 3 24 8) (.lit 32)) (.lit 0)).eval
      (szLoop.envAt k g st.data) = decide (w m0 3 < 2 ^ 32) := cond_hi (hR 24 rfl (by decide))
  -- the first `i + 1` sizes below `2^32`, size `i` so
  have hsizes : arms.getD i 0 < 2 ^ 32 → ∀ j < i + 1, arms.getD j 0 < 2 ^ 32 := fun hs j hj ↦ by
    rcases Nat.lt_or_ge j i with h | h
    · exact (hel j h).1
    · rw [show j = i by omega]; exact hs
  refine At2.walk hp hA wSz ⟨trivial, trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  all_goals simp only [CondsOk, AllOf, eval_not, c45, cLen, cSz, c2, c3, Bool.not_eq_true',
    Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, and_true] at hc
  · -- size `i` not below `2^32`: `BAD_INPUT`, the block to free
    have heq := same_nil hA hm (by decide +kernel)
    have hf : ∀ j, fieldOf st'.data.dmem (vecA m0) j = fieldOf st.data.dmem (vecA m0) j := fun j ↦ by
      unfold fieldOf
      exact ProverAsm.Runtime.wordOf_congr fun t _ ↦ heq _
    exact e108_final hp hpre hS hfree hSf (e108 hA hm hpc (σ := []) (lim := []) (by decide +kernel)
      (fun a h ↦ (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h) a h).imp_right .inl)
      ⟨(hm.df).trans hdf, alloc_size hK hn hle ⟨_, getD_mem_take hin hle, hc⟩, σ1,
        leaf_rt hpre hS hA hreg hm (lim := []) (by decide +kernel) (by decide) hrt, hng,
        .inr ⟨by rw [hf 0, hvec.1]; omega, by rw [hf 1, hvec.2.1]; exact ofNat_ne0 hq0 hq64,
          by rw [hf 0, hf 1, hvec.1, hvec.2.1]; exact hlv,
          by rw [hf 0, hf 1, hvec.1, hvec.2.1]; exact Callees.handed_kept hH (hm.kept_ro hA.wf)⟩⟩)
  · -- the last size stored, word `2` not below `2^32`: `BAD_INPUT`
    obtain ⟨h2, hlast, -, hs⟩ := hc
    obtain ⟨hvec', -, -, hH', hrt'⟩ := sz_step hpre hS hA hm (by decide +kernel) (by decide +kernel)
      (by decide +kernel) h46 h47 hrt hvec hin hle hn hH hlive (fun j hj ↦ (hel j hj).2) hs harm
    exact e108_final hp hpre hS hfree hSf (e108 hA hm hpc (σ := [])
      (lim := [(0, 48, 56)] ++ [(9, 0, 4)]) (by decide +kernel) (cov9 hH hr9 hin (by decide +kernel))
      ⟨(hm.df).trans hdf, alloc_word hK hn hle (take_lt hle fun j hj ↦ hsizes hs j (by omega))
        (fun h ↦ h2 h.1), σ1, hrt', hng,
        .inr ⟨by rw [hvec'.1]; omega, by rw [hvec'.2.1]; exact ofNat_ne0 hq0 hq64,
          by rw [hvec'.1, hvec'.2.1]; exact hlv, by rw [hvec'.1, hvec'.2.1]; exact hH'⟩⟩)
  · -- the last size stored, words `2` and `3` below `2^32`: the hint at `chk`
    obtain ⟨h3, h2, hlast, -, hs⟩ := hc
    obtain ⟨hvec', hslot, harm', hH', hrt'⟩ := sz_step hpre hS hA hm (by decide +kernel)
      (by decide +kernel) (by decide +kernel) h46 h47 hrt hvec hin hle hn hH hlive
      (fun j hj ↦ (hel j hj).2) hs harm
    refine chk_final hp hpre hS hfree (by omega) _ _ _ rfl (chk4 hA hm hpc
      (σ := σChk (.bin .add .W64 (.load 0 48 8) (.lit 1))) (lim := [(0, 48, 56)] ++ [(9, 0, 4)])
      (by decide +kernel) (cov9 hH hr9 hin (by decide +kernel)) ((hm.df).trans hdf)
      ⟨hK, hn, hle, harm'⟩ hrt' hng (take_lt hle fun j hj ↦ hsizes hs j (by omega)) h2 h3 rfl rfl
      (hR 24 rfl (by decide)) ?_)
    refine alloc_hint rfl (wmod hR 2 (hw := h2)) (wmod hR 3 (hw := h3)) ?_ ?_ ?_ hle hlt hq0 hq64 hq4
      (fun _ ↦ ⟨hH', hlv⟩) (fun h ↦ absurd h (by omega)) fun j hj ↦ hslot j (by omega)
    · show ((Sym.load 0 32 4).eval (szLoop.envAt k g st.data)).toNat % 2 ^ 32 +
        ((Sym.load 0 36 4).eval (szLoop.envAt k g st.data)).toNat % 2 ^ 32 * 2 ^ 32 = _
      rw [load4_vec hreg (o' := 32) 0 rfl, load4_vec hreg (o' := 36) 4 rfl, cap_halves]
      exact hvec.1
    · show ((Sym.bin .or .W64 (.un .trunc .W32 (.load 0 40 8))
        (.bin .shl .W64 (.bin .shr .W64 (.load 0 40 8) (.lit 32)) (.lit 32))).eval
          (szLoop.envAt k g st.data)).toNat = _
      rw [split_word, load_vecN hreg (o := 40) 1 rfl]
      exact hvec.2.1
    · show (BinOp.apply .add .W64 ((Sym.load 0 48 8).eval (szLoop.envAt k g st.data))
        (BitVec.ofNat 64 1)).toNat = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [ofNat_toNat_eq hL48, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (lt64 (by omega))]
      omega
  · -- the last size stored, word `3` not below `2^32`: `BAD_INPUT`
    obtain ⟨h3, -, hlast, -, hs⟩ := hc
    obtain ⟨hvec', -, -, hH', hrt'⟩ := sz_step hpre hS hA hm (by decide +kernel) (by decide +kernel)
      (by decide +kernel) h46 h47 hrt hvec hin hle hn hH hlive (fun j hj ↦ (hel j hj).2) hs harm
    exact e108_final hp hpre hS hfree hSf (e108 hA hm hpc (σ := [])
      (lim := [(0, 48, 56)] ++ [(9, 0, 4)]) (by decide +kernel) (cov9 hH hr9 hin (by decide +kernel))
      ⟨(hm.df).trans hdf, alloc_word hK hn hle (take_lt hle fun j hj ↦ hsizes hs j (by omega))
        (fun h ↦ h3 h.2), σ1, hrt', hng,
        .inr ⟨by rw [hvec'.1]; omega, by rw [hvec'.2.1]; exact ofNat_ne0 hq0 hq64,
          by rw [hvec'.1, hvec'.2.1]; exact hlv, by rw [hvec'.1, hvec'.2.1]; exact hH'⟩⟩)
  · -- a size stored before the last: the next turn
    obtain ⟨hnl, -, hs⟩ := hc
    obtain ⟨hvec', hslot, harm', hH', hrt'⟩ := sz_step hpre hS hA hm (by decide +kernel)
      (by decide +kernel) (by decide +kernel) h46 h47 hrt hvec hin hle hn hH hlive
      (fun j hj ↦ (hel j hj).2) hs harm
    have hregB : szLoop.regions (gOf σSzS (szLoop.envAt k g st.data)) = regs8 m0 ++
        [(gOf σSzS (szLoop.envAt k g st.data) 51, 8), (gOf σSzS (szLoop.envAt k g st.data) 52, 4)] := by
      have hstd : stdRs.map (fun p ↦ (g p.1, p.2)) = regs8 m0 := by
        have h : szLoop.regions g = regs8 m0 ++ [(g 51, 8), (g 52, 4)] := hreg
        unfold Cut.regions at h
        rw [show szLoop.rs = stdRs ++ [(51, 8), (52, 4)] from rfl, List.map_append] at h
        simp only [List.map_cons, List.map_nil] at h
        exact List.append_cancel_right h
      unfold Cut.regions
      rw [show szLoop.rs = stdRs ++ [(51, 8), (52, 4)] from rfl, List.map_append,
        show stdRs.map (fun p ↦ (gOf σSzS (szLoop.envAt k g st.data) p.1, p.2)) =
          stdRs.map (fun p ↦ (g p.1, p.2)) from rfl, hstd]
      rfl
    have h47' : (gOf σSzS (szLoop.envAt k g st.data) 47).toNat = 8 * (i + 1) := by
      show ((Sym.bin .add .W64 (.lit 8) (.var 47)).eval (szLoop.envAt k g st.data)).toNat = _
      rw [hadd]
      omega
    refine ih _ (by omega) _ _ rfl (sz_next hpre hS hA hm hpc (σ := σSzS)
      (lim := [(0, 48, 56)] ++ [(9, 0, 4)]) (by decide +kernel) hregB
      (cov9 hH hr9 hin (by decide +kernel)) ((hm.df).trans hdf) ⟨hK, hn, hle, harm'⟩ h45 h46
      ⟨hrt', hng, hvec', h47', by omega, hq0, hq4, hlt, hH', hlv,
        fun j hj ↦ ⟨hsizes hs j hj, hslot j hj⟩⟩ ?_ ?_)
    · show BinOp.apply .add .W64 (g 46) (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 47)) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [ofNat_toNat_eq h46, ofNat_toNat_eq h47, ← BitVec.ofNat_add,
        show 8 + 8 * i = 8 * (i + 1) by omega]
    · show BinOp.apply .add .W64 ((Sym.load 0 40 8).eval (szLoop.envAt k g st.data))
        (BinOp.apply .mul .W64 (BinOp.apply .add .W64 ((Sym.load 0 48 8).eval (szLoop.envAt k g st.data))
          (BitVec.ofNat 64 1)) (BitVec.ofNat 64 4)) = _
      rw [load_vec hreg (o := 40) 1 rfl, load_vec hreg (o := 48) 2 rfl,
        show fieldOf (szLoop.envAt k g st.data).mem0 (vecA m0) 1 = q from hvec.2.1,
        show fieldOf (szLoop.envAt k g st.data).mem0 (vecA m0) 2 = i from hvec.2.2]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [mul4_succ (lt64' (by omega))]
  · -- the length at the capacity: dead, the length is below it
    exact absurd hc.1 (by omega)

/-- **Past the copy** (`vwCp`), `decode_hint`'s end: for `n = 0` words `2` and `3` checked (`chk`,
or `err108`), else the loop at index `0`. -/
theorem cp_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf + frameSize ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (OutD σ0 S m0) (HU m0) vwCp (CpP rt S σ0 arms m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  obtain ⟨hdf, ⟨hK, hn, hle, harm⟩, h45, h46, σ1, c, p, l, hrt, hng, hvec, hc0, hl0, hcase⟩ := hA.p
  have hreg : (vwCp.envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hR : ∀ o, o % 8 = 0 → o < 88 →
      ((Sym.load 3 o 8).eval (vwCp.envAt k g st.data)).toNat = w m0 (o / 8) :=
    fun o h1 h2 ↦ toNat_rec hpre hS hA hreg (by decide) (hu_rec (fun _ h ↦ h) hpre hS) h1 h2
  have c45 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 45) (.var 45)) (.lit 0)).eval
      (vwCp.envAt k g st.data) = decide (w m0 4 = 0) := by
    rw [eval_eq0, eval_and_self,
      show ((Sym.var 45).eval (vwCp.envAt k g st.data)).toNat = w m0 4 from h45]
  have c2 : (SBool.cmp .eq .W64 (.bin .shr .W64 (.load 3 16 8) (.lit 32)) (.lit 0)).eval
      (vwCp.envAt k g st.data) = decide (w m0 2 < 2 ^ 32) := cond_hi (hR 16 rfl (by decide))
  have c3 : (SBool.cmp .eq .W64 (.bin .shr .W64 (.load 3 24 8) (.lit 32)) (.lit 0)).eval
      (vwCp.envAt k g st.data) = decide (w m0 3 < 2 ^ 32) := cond_hi (hR 24 rfl (by decide))
  -- a leaf writing nothing keeps the frame's `Vec`
  have hkeep : ∀ {st' : MachineState} {Sy : SState}, Match (vwCp.envAt k g st.data) Sy st'.data →
      writesWithin Sy [] = true → ∀ j,
        fieldOf st'.data.dmem (vecA m0) j = fieldOf st.data.dmem (vecA m0) j := fun hm hw j ↦ by
    unfold fieldOf
    exact ProverAsm.Runtime.wordOf_congr fun t _ ↦ same_nil hA hm hw _
  have hnil : w m0 4 = 0 → ∀ x ∈ arms.take (w m0 4), x < 2 ^ 32 := fun h x hx ↦ by
    rw [h, List.take_zero] at hx
    cases hx
  refine At2.walk hp hA wCp ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  all_goals simp only [CondsOk, AllOf, eval_not, c45, c2, c3, Bool.not_eq_true', Bool.not_eq_false',
    decide_eq_true_eq, decide_eq_false_iff_not, and_true] at hc
  · -- no sizes, word `2` not below `2^32`: `BAD_INPUT`
    obtain ⟨h2, hn0⟩ := hc
    have hlv : σ1.live = σ0.live := by
      rcases hcase with ⟨-, -, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd hn0 h
    exact e108_final hp hpre hS hfree hSf (e108 hA hm hpc (σ := []) (lim := []) (by decide +kernel)
      (fun a h ↦ (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h) a h).imp_right .inl)
      ⟨(hm.df).trans hdf, alloc_word hK hn hle (hnil hn0) (fun h ↦ h2 h.1), σ1,
        leaf_rt hpre hS hA hreg hm (lim := []) (by decide +kernel) (by decide) hrt, hng,
        .inl ⟨by rw [hkeep hm (by decide +kernel) 0, hvec.1, hc0, hn0], hlv⟩⟩)
  · -- no sizes, words `2` and `3` below `2^32`: the hint at `chk`
    obtain ⟨h3, h2, hn0⟩ := hc
    obtain ⟨hp4, hlv⟩ : p = 4 ∧ σ1.live = σ0.live := by
      rcases hcase with ⟨-, h1, h⟩ | ⟨h, -⟩
      · exact ⟨h1, h⟩
      · exact absurd hn0 h
    have heq := same_nil hA hm (by decide +kernel)
    refine chk_final hp hpre hS hfree (by omega) _ _ _ rfl (chk4 hA hm hpc (σ := σChk (.load 0 48 8))
      (lim := []) (by decide +kernel)
      (fun a h ↦ (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h) a h).imp_right .inl)
      ((hm.df).trans hdf) ⟨hK, hn, hle, harm.congr fun t _ ↦ heq _⟩
      (leaf_rt hpre hS hA hreg hm (lim := []) (by decide +kernel) (by decide) hrt) hng (hnil hn0) h2 h3
      rfl rfl (hR 24 rfl (by decide)) ?_)
    refine alloc_hint (q := p) rfl (wmod hR 2 (hw := h2)) (wmod hR 3 (hw := h3)) ?_ ?_ ?_ hle
      (by rw [hn0]; decide) (by rw [hp4]; decide) (by rw [hp4]; decide) (by rw [hp4])
      (fun h ↦ absurd hn0 h) (fun _ ↦ hlv) fun j hj ↦ absurd hj (by omega)
    · show ((Sym.load 0 32 4).eval (vwCp.envAt k g st.data)).toNat % 2 ^ 32 +
        ((Sym.load 0 36 4).eval (vwCp.envAt k g st.data)).toNat % 2 ^ 32 * 2 ^ 32 = _
      rw [load4_vec hreg (o' := 32) 0 rfl, load4_vec hreg (o' := 36) 4 rfl, cap_halves]
      exact hvec.1.trans hc0
    · show ((Sym.bin .or .W64 (.un .trunc .W32 (.load 0 40 8))
        (.bin .shl .W64 (.bin .shr .W64 (.load 0 40 8) (.lit 32)) (.lit 32))).eval
          (vwCp.envAt k g st.data)).toNat = _
      rw [split_word, load_vecN hreg (o := 40) 1 rfl]
      exact hvec.2.1
    · show ((Sym.load 0 48 8).eval (vwCp.envAt k g st.data)).toNat = _
      rw [load_vecN hreg (o := 48) 2 rfl, hn0]
      exact hvec.2.2.trans hl0
  · -- no sizes, word `3` not below `2^32`: `BAD_INPUT`
    obtain ⟨h3, -, hn0⟩ := hc
    have hlv : σ1.live = σ0.live := by
      rcases hcase with ⟨-, -, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd hn0 h
    exact e108_final hp hpre hS hfree hSf (e108 hA hm hpc (σ := []) (lim := []) (by decide +kernel)
      (fun a h ↦ (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h) a h).imp_right .inl)
      ⟨(hm.df).trans hdf, alloc_word hK hn hle (hnil hn0) (fun h ↦ h3 h.2), σ1,
        leaf_rt hpre hS hA hreg hm (lim := []) (by decide +kernel) (by decide) hrt, hng,
        .inl ⟨by rw [hkeep hm (by decide +kernel) 0, hvec.1, hc0, hn0], hlv⟩⟩)
  · -- sizes: the loop at index `0`
    obtain ⟨-, hp0, hp4, hlt, hHd, hlv⟩ := hcase.resolve_left fun h ↦ hc h.1
    have heq := same_nil hA hm (by decide +kernel)
    have hf := hkeep hm (by decide +kernel)
    have hregB : szLoop.regions (gOf σSz0 (vwCp.envAt k g st.data)) = regs8 m0 ++
        [(gOf σSz0 (vwCp.envAt k g st.data) 51, 8), (gOf σSz0 (vwCp.envAt k g st.data) 52, 4)] := by
      show vwCp.regions g ++
        [(gOf σSz0 (vwCp.envAt k g st.data) 51, 8), (gOf σSz0 (vwCp.envAt k g st.data) 52, 4)] = _
      rw [show vwCp.regions g = regs8 m0 ++ [] from hreg, List.append_nil]
    have h45' : (gOf σSz0 (vwCp.envAt k g st.data) 45).toNat = 8 * w m0 4 := by
      show ((Sym.bin .shl .W64 (.var 45) (.lit 3)).eval (vwCp.envAt k g st.data)).toNat = _
      rw [toNat_shl3, show ((Sym.var 45).eval (vwCp.envAt k g st.data)).toNat = w m0 4 from h45,
        Nat.mod_eq_of_lt (lt64' (by omega)), Nat.mul_comm]
    exact sz_final hp hpre hS hfree hSf _ _ _ rfl (sz_next hpre hS hA hm hpc (σ := σSz0) (lim := [])
      (by decide +kernel) hregB
      (fun a h ↦ (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h) a h).imp_right .inl)
      ((hm.df).trans hdf) ⟨hK, hn, hle, harm.congr fun t _ ↦ heq _⟩ h45' h46
      ⟨leaf_rt hpre hS hA hreg hm (lim := []) (by decide +kernel) (by decide) hrt, hng,
        ⟨by rw [hf 0, hvec.1, hc0], by rw [hf 1, hvec.2.1], by rw [hf 2, hvec.2.2, hl0]⟩, rfl,
        by omega, hp0, hp4, hlt, Callees.handed_kept hHd (hm.kept_ro hA.wf), hlv,
        fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
      (by
        show g 46 = _
        rw [ofNat_toNat_eq h46, Nat.mul_zero, BitVec.add_zero])
      (by
        show (Sym.load 0 40 8).eval (vwCp.envAt k g st.data) = _
        rw [load_vec hreg (o := 40) 1 rfl,
          show fieldOf (vwCp.envAt k g st.data).mem0 (vecA m0) 1 = p from hvec.2.1, Nat.mul_zero,
          BitVec.add_zero]))

end

end

end ProverX64V3Clmul.Shim.DecodeHint
