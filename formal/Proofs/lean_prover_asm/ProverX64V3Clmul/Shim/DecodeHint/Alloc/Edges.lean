module

public import ProverX64V3Clmul.Shim.DecodeHint.Alloc.LoopKit

/-!
# `decode_hint`'s arm `AllocArm`: the edges out of its loop's cuts

From `vwCp` or `szLoop`: into the loop (`sz_next`: regions `8`, the size, and `9`, the block's
slot, new at every index), into `chk` with `AllocArm`'s hint (`chk4`), into `err108` with
`BAD_INPUT` to return (`e108`).
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt okq)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre StatusRHintAt)
open ProverAsm.Model.End (fieldOf vecBlock)
open ProverAsm.Model.Shim (Consumes badInput)
open ProverX64V3Clmul.Shim.DecodeOp (u32At u64At)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat unm_of_kept)

set_option Elab.async false

public section

/-- Two words equal, as numbers. -/
theorem eval_eqS [Kraken.Labels] (E : Env) (a b : Sym) :
    (SBool.cmp .eq .W64 a b).eval E = decide ((a.eval E).toNat = (b.eval E).toNat) := by
  show (low .W64 (a.eval E) == low .W64 (b.eval E)) = _
  rw [low_W64, low_W64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]

/-- The word `x` as `BitVec.ofNat` of its value. -/
theorem ofNat_toNat_eq {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {σ : List (Nat × Sym)}
  {lim : List (Nat × Nat × Nat)}

/-- **Into the loop at index `i`**: the `Vec` `(n, q, i)` (`SzF`), region `8` the size `i` at the
sizes' pointer plus `8 i`, region `9` the block's slot `i`. -/
theorem sz_next (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) (HU m0) A P g st (rtRel σ0.own))
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + szLoop.i))
    (hok : edgeOk2 σ A szLoop 8 Sy lim = true)
    (hregB : szLoop.regions (gOf σ (A.envAt k g st.data)) =
      regs8 m0 ++ [(gOf σ (A.envAt k g st.data) 51, 8), (gOf σ (A.envAt k g st.data) 52, 4)])
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ HU m0 g a →
      InLim (szLoop.envAt k (gOf σ (A.envAt k g st.data)) st'.data) szLoop.dirty a ∨
        HU m0 (gOf σ (A.envAt k g st.data)) a ∨ OutD σ0 S m0 a)
    (hdf : st'.data.df = false) (hcnt : CntOk arms m0 st'.data.dmem)
    (h45 : (gOf σ (A.envAt k g st.data) 45).toNat = 8 * w m0 4)
    (h46 : (gOf σ (A.envAt k g st.data) 46).toNat = szp m0) {σ1 : RtState} {q i : Nat}
    (hF : SzF rt S σ0 arms m0 (gOf σ (A.envAt k g st.data)) st'.data σ1 q i)
    (h51 : gOf σ (A.envAt k g st.data) 51 = BitVec.ofNat 64 (szp m0) + BitVec.ofNat 64 (8 * i))
    (h52 : gOf σ (A.envAt k g st.data) 52 = BitVec.ofNat 64 q + BitVec.ofNat 64 (4 * i)) :
    At2 k m0 frameSize (OutD σ0 S m0) (HU m0) szLoop (SzP rt S σ0 arms m0)
      (gOf σ (A.envAt k g st.data)) st' (rtRel σ0.own) := by
  set g' := gOf σ (A.envAt k g st.data) with hg'
  obtain ⟨hrt, hng, hvec, h47, hin, hq0, hq4, hlt, hH, hlv, hel⟩ := hF
  obtain ⟨hK, hn, hle, harm⟩ := hcnt
  have hk : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hlen8 : (regs8 m0).length = 8 := rfl
  have hn64 : w m0 4 < 2 ^ 32 := hn
  -- region `8`: the size, in the sizes' slice
  have hsl : (BitVec.ofNat 64 (szp m0), 8 * arms.length) ∈ ListedR names arms m0 := by
    simp [ListedR]
  obtain ⟨hnw8, hap8, hout8⟩ := listed_apart hpre hS hsl (o := 8 * i) (n := 8) (by omega) (by decide)
  have hent8 : ∀ t < 8, Ent σ0 S frameSize m0 [] (BitVec.ofNat 64 (szp m0) + BitVec.ofNat 64 (8 * i) +
      BitVec.ofNat 64 t) := fun t ht ↦ by
    rw [addr_add]
    obtain ⟨-, hb⟩ := hpre.2.2.2.2.2.2.2.2.1 _ hsl
    obtain ⟨h1, h2, -⟩ := hb (8 * i + t) (by omega)
    exact Callees.ent_of hpre.1 (hpre.2.2.2.2.2.2.2.1 _ (by omega)) h1
      (fun ⟨hl, hh⟩ ↦ h2 (scr_of hpre hl (Nat.lt_of_lt_of_le hh
        (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))))) fun r hr ↦ by cases hr
  -- region `9`: the block's slot
  have hnwq := hH.2.1
  unfold NoWrap at hnwq
  have hnw9 : NoWrap (BitVec.ofNat 64 q + BitVec.ofNat 64 (4 * i)) 4 := by
    unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hap89 : Apart (BitVec.ofNat 64 q + BitVec.ofNat 64 (4 * i)) 4
      (BitVec.ofNat 64 (szp m0) + BitVec.ofNat 64 (8 * i)) 8 :=
    blk_apart hH (o := 4 * i) (m := 4) (by omega) (by decide)
      (y := (BitVec.ofNat 64 (szp m0) + BitVec.ofNat 64 (8 * i), 8)) hnw8 (by show 0 < 8; decide)
      hent8
  refine At2.next_out hA hm hpc hok ?_ ?_ (fun q hq ↦ by simp [szLoop, mk] at hq) hcov
    ⟨hdf, ⟨hK, hn, hle, harm⟩, h45, h46, σ1, q, i, hrt, hng, hvec, h47, hin, hq0, hq4, hlt, hH, hlv,
      hel⟩
  · -- the new regions `8` and `9`
    intro r hr b n hb
    rw [hregB] at hb
    have hr89 : r = 8 ∨ r = 9 := by
      rcases Nat.lt_or_ge r 10 with h | h
      · omega
      · rw [List.getElem?_eq_none (by simp [regs8, frameRs, objAddrs, ros]; omega)] at hb
        cases hb
    rcases hr89 with rfl | rfl
    · rw [List.getElem?_append_right (Nat.le_of_eq hlen8), hlen8, Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h51]
      refine ⟨fun t ht ↦ hk.getRt (fun ho ↦ (hent8 t ht).2 (.inl ho)) (hent8 t ht).1, hnw8, fun r2 b2 n2 hne hb2 hro ↦ ?_,
        fun _ t ht ↦ hout8 t ht, fun h ↦ by simp [szLoop, mk] at h⟩
      have hro' : r2 ∉ szLoop.ro := hro.resolve_left (by simp [szLoop])
      rw [hregB] at hb2
      rcases Nat.lt_or_ge r2 8 with h8 | h8
      · have hr3 : r2 < 3 := by
          by_contra h
          exact hro' (by simp only [szLoop, roRs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; omega)
        rw [List.getElem?_append_left (by simp [regs8, frameRs, objAddrs, ros]; omega)] at hb2
        simp only [regs8] at hb2
        rw [List.getElem?_append_left (by simp [frameRs, objAddrs]; omega)] at hb2
        exact hap8 (b2, n2) (List.mem_of_getElem? hb2)
      · have hr9 : r2 = 9 := by
          rcases Nat.lt_or_ge r2 10 with h | h
          · omega
          · rw [List.getElem?_eq_none (by simp [regs8, frameRs, objAddrs, ros]; omega)] at hb2
            cases hb2
        subst hr9
        rw [List.getElem?_append_right (by omega), hlen8, show 9 - 8 = 1 from rfl,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        rw [h52]
        exact hap89.symm
    · rw [List.getElem?_append_right (by omega), hlen8, show 9 - 8 = 1 from rfl,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [h52]
      refine ⟨fun t ht ↦ ?_, hnw9, fun r2 b2 n2 hne hb2 _ ↦ ?_, fun h ↦ absurd h (by simp [szLoop]),
        fun _ t ht ↦ ?_⟩
      · rw [addr_add]; exact hH.1 _ (by omega)
      · rw [hregB] at hb2
        rcases Nat.lt_or_ge r2 8 with h8 | h8
        · rw [List.getElem?_append_left (by simp [regs8, frameRs, objAddrs, ros]; omega)] at hb2
          obtain ⟨hnwy, hent⟩ := regs8_ent hpre hS _ (List.mem_of_getElem? hb2)
          have hy0 : 0 < n2 := by
            have := List.mem_of_getElem? hb2
            simp only [regs8, frameRs, objAddrs, ros, List.map_cons, List.map_nil, List.cons_append,
              List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at this
            rcases this with h | h | h | h | h | h | h | h <;> (obtain ⟨-, rfl⟩ := h; decide)
          exact blk_apart hH (o := 4 * i) (m := 4) (by omega) (by decide) (y := (b2, n2)) hnwy hy0 hent
        · have hr8 : r2 = 8 := by
            rcases Nat.lt_or_ge r2 10 with h | h
            · omega
            · rw [List.getElem?_eq_none (by simp [regs8, frameRs, objAddrs, ros]; omega)] at hb2
              cases hb2
          subst hr8
          rw [List.getElem?_append_right (Nat.le_of_eq hlen8), hlen8, Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          rw [h51]
          exact hap89
      · have hin9 : InRange (BitVec.ofNat 64 q) (4 * w m0 4)
            (BitVec.ofNat 64 q + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 t) := by
          rw [addr_add]
          unfold InRange
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
        rcases handed_byte hH hin9 with h | h
        · exact .inl (.inl h)
        · exact .inr (Option.isNone_iff_eq_none.mp h)
  · -- the aliases: region `8` at the sizes' pointer plus RBP, region `9` at the `Vec`'s
    -- pointer plus `4 ·` its length
    have hb8 : (szLoop.envAt k g' st'.data).base 8 = g' 51 :=
      Env.base_eq (n := 8) (by show (szLoop.regions g')[8]? = _; rw [hregB]; rfl)
    have hb9 : (szLoop.envAt k g' st'.data).base 9 = g' 52 :=
      Env.base_eq (n := 4) (by show (szLoop.regions g')[9]? = _; rw [hregB]; rfl)
    have hregE : (szLoop.envAt k g' st'.data).regions = regs8 m0 ++ [(g' 51, 8), (g' 52, 4)] := hregB
    intro x hx
    simp only [szLoop, mk, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · show BinOp.apply .add .W64 (g' 46) (g' 47) = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, hb8, h51]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [ofNat_toNat_eq h46, ofNat_toNat_eq h47]
    · show BinOp.apply .add .W64 ((Sym.load 0 40 8).eval _)
        (BinOp.apply .mul .W64 ((Sym.load 0 48 8).eval _) (BitVec.ofNat 64 4)) = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, hb9, h52, load_vec hregE (o := 40) 1 rfl, load_vec hregE (o := 48) 2 rfl]
      obtain ⟨-, hv1, hv2⟩ := hvec
      show BinOp.apply .add .W64 (BitVec.ofNat 64 (fieldOf st'.data.dmem (vecA m0) 1))
        (BinOp.apply .mul .W64 (BitVec.ofNat 64 (fieldOf st'.data.dmem (vecA m0) 2)) (BitVec.ofNat 64 4)) = _
      rw [hv1, hv2]
      simp only [BinOp.apply, low_W64, ext_W64]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 4 < 2 ^ 64 by decide),
        Nat.mul_comm]

/-- The `chk` cut's bounds, from its offset, its tag and the tag's `u32`. -/
theorem chk_bounds {g' : Nat → BitVec 64} {d : MachineData} (h28 : (g' 28).toNat = 40)
    (h29 : (g' 29).toNat = 4) :
    ∀ q ∈ chk.bounds, (q.1.eval (chk.envAt k g' d)).toNat < q.2 := by
  intro q hq
  simp only [chk, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show (g' 28).toNat < 81
    omega
  · show (g' 29).toNat < 16
    omega
  · show ((Sym.un .trunc .W32 (.var 29)).eval (chk.envAt k g' d)).toNat < 16
    rw [DecodeOp.toNat_trunc32]
    show (g' 29).toNat % 2 ^ 32 < 16
    omega

/-- **Into `chk` with `AllocArm`'s hint**: the first `n` sizes, words `2` and `3` below `2^32`,
the hint in the registers (`fldsOf`) and its block. -/
theorem chk4 (hA : At2 k m0 frameSize (OutD σ0 S m0) (HU m0) A P g st (rtRel σ0.own))
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + chk.i))
    (hok : edgeOk2 σ A chk 8 Sy lim = true)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ HU m0 g a →
      InLim (chk.envAt k (gOf σ (A.envAt k g st.data)) st'.data) chk.dirty a ∨
        HU m0 (gOf σ (A.envAt k g st.data)) a ∨ OutD σ0 S m0 a)
    (hdf : st'.data.df = false) (hcnt : CntOk arms m0 st'.data.dmem) {σ1 : RtState}
    (hrt : RtH rt σ0 m0 σ1 st'.data) (hng : NoGift σ0 σ1 m0)
    (hsz : ∀ x ∈ arms.take (w m0 4), x < 2 ^ 32) (h2 : w m0 2 < 2 ^ 32) (h3 : w m0 3 < 2 ^ 32)
    (h28 : (gOf σ (A.envAt k g st.data) 28).toNat = 40)
    (h29 : (gOf σ (A.envAt k g st.data) 29).toNat = 4)
    (h24 : (gOf σ (A.envAt k g st.data) 24).toNat = w m0 3)
    (hh : HintAt (fldsOf (gOf σ (A.envAt k g st.data))) st'.data.dmem
        (.allocArm (w m0 2) (w m0 3) (arms.take (w m0 4))) ∧
      BlkOk S σ0 σ1 m0 st'.data (fldsOf (gOf σ (A.envAt k g st.data)))) :
    At2 k m0 frameSize (OutD σ0 S m0) (HU m0) chk (ChkP rt S σ0 names arms m0)
      (gOf σ (A.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hK, hn, hle, harm⟩ := hcnt
  refine At2.next_out hA hm hpc hok (fresh2_none (by decide)) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    (chk_bounds h28 h29) hcov ⟨hdf, σ1, [true], _, 3, _, 5, hrt, hng, alloc_ok hK hn hle hsz h2 h3,
      by rw [h28], le_refl _, by decide, fun i h1 h2 ↦ absurd h2 (by omega), by rw [h29]; decide,
      by rw [h24]; exact h3, hh.1, hh.2, harm⟩

/-- **Into `err108`**: `decodeHint` failing on `true`, the frame's `Vec` and its block. -/
theorem e108 (hA : At2 k m0 frameSize (OutD σ0 S m0) (HU m0) A P g st (rtRel σ0.own))
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + err108.i))
    (hok : edgeOk2 σ A err108 8 Sy lim = true)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ HU m0 g a →
      InLim (err108.envAt k (gOf σ (A.envAt k g st.data)) st'.data) err108.dirty a ∨
        HU m0 (gOf σ (A.envAt k g st.data)) a ∨ OutD σ0 S m0 a)
    (hP : E108P rt S σ0 names arms m0 (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 frameSize (OutD σ0 S m0) (HU m0) err108 (E108P rt S σ0 names arms m0)
      (gOf σ (A.envAt k g st.data)) st' (rtRel σ0.own) :=
  At2.next_out hA hm hpc hok (fresh2_none (by decide)) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    (fun _ hq ↦ (List.not_mem_nil hq).elim) hcov hP

end

end

end ProverX64V3Clmul.Shim.DecodeHint
