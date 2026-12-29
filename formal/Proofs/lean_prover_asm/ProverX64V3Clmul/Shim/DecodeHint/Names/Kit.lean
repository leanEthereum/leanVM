module

public import ProverX64V3Clmul.Shim.DecodeHint.Names.Call
public import ProverX64V3Clmul.Shim.DecodeHint.Names.Model
public import ProverX64V3Clmul.Shim.DecodeHint.Arms3.Lits.Arith

/-!
# `decode_hint`'s name arms: what their walks share

A name arm's block (`arm i`) checks the index (word `2`) against the names' count: `BAD_INPUT` as
two `u32` (`idx_err`), or the name's read (`nm_at`, the ghosts `σNm`). After `string_of`
(`strRet`, `StrP`): `ALLOC_FAILED` (`str_failed`); a word not below `2^32`, `BAD_INPUT` and the
name's block freed (`str_bad_ret` for no block, `str_bad_free` its tail call of `free`); or the
hint in the registers at `chk` with the name's block (`name_chk`).
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt okq)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre StatusRHintAt namesRegions)
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Model.Shim (Consumes badInput allocFailed)
open ProverX64V3Clmul.Shim.DecodeOp (u32At u64At eval_lohi_lo eval_lohi_hi)

set_option Elab.async false

@[expose] public section

/-- The ghosts at a name's read from its arm: RAX `16 ·` word `2`, RDX the names' slice, region
`8`'s base their sum. -/
def σNm : List (Nat × Sym) :=
  [(39, .bin .shl .W64 (.load 3 16 8) (.lit 4)), (40, .var 3),
    (41, .bin .add .W64 (.var 3) (.bin .shl .W64 (.load 3 16 8) (.lit 4)))]

end

public section

/-! ## Words -/

theorem eval_shl4 [Kraken.Labels] (E : Env) (a : Sym) :
    ((Sym.bin .shl .W64 a (.lit 4)).eval E) = (a.eval E) * 16#64 := by
  show BinOp.apply .shl .W64 (a.eval E) (BitVec.ofNat 64 4) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rfl

/-- `x · 16` of a word below `n` when `16 n` fits. -/
theorem mul16_toNat {x : BitVec 64} {n : Nat} (hx : x.toNat < n) (hn : 16 * n ≤ 2 ^ 64) :
    (x * 16#64).toNat = 16 * x.toNat := by
  rw [BitVec.toNat_mul, show (16#64).toNat = 16 from rfl, Nat.mul_comm]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx (by decide)) hn)

/-- **An equality with the walk's literal `N`**, `N` a variable (`2^64 - 1` at the caller). -/
theorem eval_eqN [Kraken.Labels] (E : Env) (a : Sym) {N : Nat} (hN : N < 2 ^ 64) :
    (SBool.cmp .eq .W64 a (.lit N)).eval E = decide ((a.eval E).toNat = N) := by
  show decide (low .W64 (a.eval E) = low .W64 (BitVec.ofNat 64 N)) = _
  simp only [low_W64]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  constructor
  · intro h; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]

/-- An unsigned comparison of two words. -/
theorem eval_ult2 [Kraken.Labels] (E : Env) (a b : Sym) :
    (SBool.cmp .ult .W64 a b).eval E = decide ((a.eval E).toNat < (b.eval E).toNat) := by
  show ((low .W64 (a.eval E)).ult (low .W64 (b.eval E))) = _
  rw [low_W64, low_W64, BitVec.ult]

/-- `2^64 - 1`, below `2^64`. -/
theorem n64_lt : (18446744073709551615 : Nat) < 2 ^ 64 := by decide

/-- A byte range's low `u32`. -/
theorem eval_bytes04 [Kraken.Labels] (E : Env) (a : Sym) :
    ((Sym.un (.bytes 0 4) .W64 a).eval E).toNat = (a.eval E).toNat % 2 ^ 32 := by
  show (NativeRustcX64.Sym.bytesOf (a.eval E) 0 4).toNat = _
  simp only [NativeRustcX64.Sym.bytesOf, BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.reduceMul]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 32))
    (Nat.pow_lt_pow_right (by decide) (by decide)))

/-- A word is its two `u32` halves. -/
theorem halves64 (x : BitVec 64) : x.toNat % 2 ^ 32 + x.toNat / 2 ^ 32 % 2 ^ 32 * 2 ^ 32 = x.toNat := by
  rw [Nat.mod_eq_of_lt (hi32_lt x)]
  exact (halves x.toNat).symm

/-- **A word in two halves**: its low `u32` and its high one. -/
theorem pair32 [Kraken.Labels] (E : Env) (x : Sym) :
    ((Sym.un .trunc .W32 x).eval E).toNat % 2 ^ 32 +
      ((Sym.bin .shr .W64 x (.lit 32)).eval E).toNat % 2 ^ 32 * 2 ^ 32 = (x.eval E).toNat := by
  rw [DecodeOp.toNat_trunc32, DecodeOp.toNat_shr32, Nat.mod_mod, Nat.mod_eq_of_lt (hi32_lt _)]
  exact (halves _).symm

/-- **A word in two halves**, the low one unmasked. -/
theorem pair32' [Kraken.Labels] (E : Env) (x : Sym) :
    (x.eval E).toNat % 2 ^ 32 + ((Sym.bin .shr .W64 x (.lit 32)).eval E).toNat % 2 ^ 32 * 2 ^ 32 =
      (x.eval E).toNat := by
  rw [DecodeOp.toNat_shr32]
  exact halves64 _

/-- **A word rebuilt from its halves** (`movl`, then `shrq`/`shlq` and `orq`) is the word. -/
theorem split_word [Kraken.Labels] (E : Env) (x : Sym) :
    ((Sym.bin .or .W64 (.un .trunc .W32 x) (.bin .shl .W64 (.bin .shr .W64 x (.lit 32)) (.lit 32))).eval
      E).toNat = (x.eval E).toNat := by
  have hlo := eval_lohi_lo E x (.bin .shr .W64 x (.lit 32))
  have hhi := eval_lohi_hi E x (.bin .shr .W64 x (.lit 32))
  rw [DecodeOp.toNat_shr32] at hhi
  rw [← halves64, hlo, hhi, halves64]

/-- A literal's value is below a bound above it. -/
theorem lit_lt [Kraken.Labels] {E : Env} {n b : Nat} (h : n < b) : ((Sym.lit n).eval E).toNat < b := by
  show (BitVec.ofNat 64 n).toNat < b
  rw [BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k : Nat} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}

/-! ## XMM0 at a cut that does not know it -/

/-- A cut with XMM0's lanes the environment's (`lanes0`). -/
@[expose] def withLanes (c : Cut2) : Cut2 := { c with vregs := [(.mm0, lanes0)] }

omit [Host] in
/-- **XMM0 as it is**: a cut that does not know XMM0 is the cut with its lanes the environment's, at
the same ghosts (a call returns with XMM0 unknown; `.LBB18_65` stores it whatever the hint). -/
theorem at_lanes [Host] {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 fsz Out H c P g st (rtRel σ0.own)) : At2 k m0 fsz Out H (withLanes c) P g st (rtRel σ0.own) := by
  refine ⟨hA.pc, hA.fixed, hA.wf, ?_, hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩
  exact { regs := hA.m.regs, flags := hA.m.flags, regions := hA.m.regions, mem := hA.m.mem,
          labels := hA.m.labels, bounds := hA.m.bounds, aliases := hA.m.aliases,
          outside := hA.m.outside, known := hA.m.known, roRegions := hA.m.roRegions,
          df := hA.m.df
          vregs := fun r ls hl ↦ by
            change vlookup r [(.mm0, lanes0)] = some ls at hl
            simp only [vlookup] at hl
            split at hl
            · cases hl
              rename_i hr
              subst hr
              intro j hj
              have hj8 : j < 8 := by simp only [AvxWidth.bits] at hj; omega
              simp only [vlaneAt, lanes0, List.getD_eq_getElem?_getD, List.getElem?_map,
                List.getElem?_range hj8, Option.map_some, Option.getD_some]
              rfl
            · cases hl }

/-! ## The arm's block -/

/-- **The index not below the names' count**: `BAD_INPUT` as two `u32`, the return. -/
theorem idx_err (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S) {i : Nat}
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (arm i) (ArmP rt σ0 m0) g st (rtRel σ0.own))
    (hreg : ((arm i).envAt k g st.data).regions = regs8 m0 ++ [])
    (hm : Match ((arm i).envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval ((arm i).envAt k g st.data)))
    (hok : exitOk frameSize (arm i).toCut Sy (.var 16) [(1, 0, 8)] = true)
    (hL : ((arm i).dirty ++ [(1, 0, 8)]).all (okq frameSize objs [1]) = true)
    (hL' : ((arm i).dirty ++ [(1, 0, 8)]).all (fun q => q.1 != 0 || decide (q.2.2 ≤ frameSize)) = true)
    (h0 : ∀ j < 4, findWrite 1 (0 + j) Sy.mem = some (.lit 4294967295, 0 + j))
    (h4 : ∀ j < 4, findWrite 1 (4 + j) Sy.mem = some (.lit 1, 0 + j))
    {f : String → ProverAsm.Model.Shim.Dec (ProverAsm.Model.Execute.RHint × Nat × List Nat)}
    (ha : NameArm (w m0) names arms f) (hj : ¬ w m0 2 < names.length) :
    Done rt S σ0 names arms m0 st' :=
  err_done hpre hS hA hreg hm hpc hok hL hL' hA.p.1 hA.p.2
    (status_u32 hm (by rw [hreg]; rfl) h0 h4 (by rfl)) (name_bad ha hj)

/-- The names' slice: listed, data memory at the entry. -/
theorem slice_listed :
    (reg m0 .rdx, 16 * names.length) ∈ ListedR names arms m0 := by
  simp [ListedR, namesRegions]

/-- **A name's read**: the arm's leaf at `nm j`, the index below the names' count. -/
theorem nm_at (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S) {i j : Nat}
    (hrs : (nm j).rs = stdRs ++ [(41, 16)]) (hrsA : (arm i).rs = stdRs ++ [])
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (arm i) (ArmP rt σ0 m0) g st (rtRel σ0.own))
    (hreg : ((arm i).envAt k g st.data).regions = regs8 m0 ++ [])
    (hm : Match ((arm i).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (nm j).i))
    (hok : edgeOk2 σNm (arm i) (nm j) 8 Sy [] = true)
    (hcv : ((arm i).dirty ++ []).all (covered σNm [] (arm i) (nm j)) = true)
    (hwl : writesWithin Sy [] = true)
    (hR : ((Sym.load 3 16 8).eval ((arm i).envAt k g st.data)).toNat = w m0 2)
    (hj : w m0 2 < names.length) :
    At2 k m0 frameSize (OutD σ0 S m0) NoH (nm j) (NmP rt σ0 m0 names)
      (gOf σNm ((arm i).envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hdf, hrt⟩ := hA.p
  set E := (arm i).envAt k g st.data with hE
  set g' := gOf σNm E with hg'
  have hsl := slice_listed (names := names) (arms := arms) (m0 := m0)
  have hnwS := (hpre.2.2.2.2.2.2.2.2.1 _ hsl).1
  have h16 : 16 * names.length ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left _ _) hnwS
  -- the index times `16`, region `8`'s base
  have h39 : g' 39 = BitVec.ofNat 64 (16 * w m0 2) := by
    show (Sym.bin .shl .W64 (.load 3 16 8) (.lit 4)).eval E = _
    rw [eval_shl4]
    apply BitVec.eq_of_toNat_eq
    rw [mul16_toNat (n := names.length) (by rw [hR]; exact hj) h16, hR, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hj (by decide)) h16)]
  have h40 : g' 40 = reg m0 .rdx := hA.fixed.regs .rdx
  have h41 : g' 41 = reg m0 .rdx + BitVec.ofNat 64 (16 * w m0 2) := by
    show BinOp.apply .add .W64 ((Sym.var 3).eval E) ((Sym.bin .shl .W64 (.load 3 16 8) (.lit 4)).eval E) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show (Sym.var 3).eval E = reg m0 .rdx from hA.fixed.regs .rdx]
    exact congrArg _ h39
  -- `nm`'s regions: `arm`'s and region `8`
  have hregN : (nm j).regions g' = regs8 m0 ++ [(g' 41, 16)] := by
    show ((nm j).rs).map (fun p ↦ (g' p.1, p.2)) = _
    have hA' : ((arm i).rs).map (fun p ↦ (g p.1, p.2)) = regs8 m0 ++ [] := hreg
    rw [hrsA] at hA'
    rw [hrs, List.map_append, List.append_nil] at *
    rw [← hA']
    rfl
  have hon : 16 * w m0 2 + 16 ≤ 16 * names.length := by omega
  have hlen8 : (regs8 m0).length = 8 := rfl
  obtain ⟨hnw, hap, hout⟩ := listed_apart hpre hS hsl hon (by decide)
  have hk : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  refine At2.next hA hm hpc hok ?_ ?_ (fun q hq ↦ by simp [nm, mk] at hq)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) hcv fun _ h ↦ h.elim)
    ⟨(hm.df).trans hdf, leaf_rt hpre hS hA hreg hm hwl (by decide) hrt, hj,
      by show (g' 39).toNat = _; rw [h39, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_left hj (by decide)) h16)], h40⟩
  · -- region `8`: the name's `&str`, inside the names' slice, read-only
    intro r hr b n hb
    rw [hregN] at hb
    have hr8 : r = 8 := by
      rcases Nat.lt_or_ge r 9 with h | h
      · omega
      · rw [List.getElem?_eq_none (by simp [regs8, frameRs, objAddrs, ros]; omega)] at hb
        cases hb
    subst hr8
    rw [List.getElem?_append_right (Nat.le_of_eq hlen8), hlen8, Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h41]
    refine ⟨fun t ht ↦ hk.getRt (fun ho ↦ hout t ht (.inl ho)) ?_, hnw, fun r2 b2 n2 hne hb2 hro ↦ ?_, fun _ t ht ↦ hout t ht,
      fun h ↦ by simp [nm, mk] at h⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hpre.2.2.2.2.2.2.1 _ (by omega)
    · -- a region not read-only: the frame, `out` or `arm`
      have hro' : r2 ∉ (nm j).ro := hro.resolve_left (by simp [nm])
      have hr2 : r2 < 3 := by
        by_contra h
        apply hro'
        simp only [nm, roRs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        rcases Nat.lt_or_ge r2 9 with h9 | h9
        · omega
        · rw [hregN, List.getElem?_eq_none (by simp [regs8, frameRs, objAddrs, ros]; omega)] at hb2
          cases hb2
      rw [hregN, List.getElem?_append_left (by simp [regs8, frameRs, objAddrs, ros]; omega)] at hb2
      simp only [regs8] at hb2
      rw [List.getElem?_append_left (by simp [frameRs, objAddrs]; omega)] at hb2
      exact hap (b2, n2) (List.mem_of_getElem? hb2)
  · -- the alias: region `8` at RDX plus RAX
    intro q hq
    simp only [nm, mk, List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 (g' 40) (g' 39) =
      ((nm j).envAt k g' st'.data).base 8 + BitVec.ofInt 64 0
    rw [BitVec.ofInt_ofNat, BitVec.add_zero]
    show _ = (((nm j).regions g')[8]?.map (·.1)).getD 0
    rw [hregN, List.getElem?_append_right (Nat.le_of_eq hlen8), hlen8, Nat.sub_self,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h40, h41, h39]

end

end

end ProverX64V3Clmul.Shim.DecodeHint
