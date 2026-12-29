module

public import ProverX64V3Clmul.Shim.DecodeHint.Alloc.Kit
public import ProverX64V3Clmul.Shim.DecodeHint.Names.Call
import Elf.X64.Sym.Cfg.RtPost

/-!
# `decode_hint`'s arm `AllocArm`: the call of `vec_with::<u32>`

The arm's block (`arm 50`) checks the count `n` (word `4`) and the sizes left at `arm`, writes
`arm`'s slice advanced past `n` sizes (its words `0` and `8`, `A0` and `A1`), keeps the sizes'
pointer in the frame at `56` and calls `vec_with::<u32>(tmp, n)` with `tmp` the frame's 24 bytes
from `8`. `vw_call` takes the call leaf to `vwRet` (`VwP`) under `VwU32Spec`.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre VwU32Spec)
open ProverAsm.Model.End (fieldOf)
open ProverX64V3Clmul.Shim.DecodeOp (u32At u64At)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat unm_of_kept rtpost_mono)
open ProverAsm.Runtime.LibcWitness (wordAt_of_byteOf)

set_option Elab.async false

@[expose] public section

/-- `vec_with::<u32>`'s symbol. -/
abbrev vwSym : Label := ProverX64V3Clmul.Prove.VecWithU32.entryLabel

/-- `arm`'s pointer advanced past the count (`(r8) ← (r8) + 8 n`). -/
def armA0 : Sym := .bin .add .W64 (.load 2 0 8) (.bin .mul .W64 (.load 3 32 8) (.lit 8))

/-- `arm`'s count less the count (`8(r8) ← 8(r8) - n`). -/
def armA1 : Sym := .bin .sub .W64 (.load 2 8 8) (.load 3 32 8)

/-- The ghosts at `vwRet` from the call: R15 the count, the frame's word at `56` the sizes'
pointer. -/
def σVw : List (Nat × Sym) := [(45, .load 3 32 8), (46, .load 2 0 8)]

/-- `vec_with`'s result words at `vwRet`: the frame's words at `8`, `16`, `24`. -/
def resVw : List (Nat × Nat × Nat) := [(0, 8, 42), (0, 16, 43), (0, 24, 44)]

/-- The call leaf's writes: the return address, the sizes' pointer, `arm`. -/
def limVw : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 56, 64), (2, 0, 16)]

end

public section

/-! ## Words -/

/-- An 8-byte write of `v` at `o` in region `r`. -/
theorem u64_reg [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d)
    {r : Nat} {b : BitVec 64} {n : Nat} (hr : env.regions[r]? = some (b, n)) {o : Nat}
    (ho : o + 8 ≤ n) {v : Sym} (hf : ∀ i < 8, findWrite r (o + i) Sy.mem = some (v, i)) :
    wordOf d.dmem (b + BitVec.ofNat 64 o) 8 = (v.eval env).toNat := by
  refine (wordAt_of_byteOf fun i hi ↦ ?_).2
  simp only [List.length_map, List.length_range] at hi
  rw [addr_add, hm.mem r b n hr (o + i) (by omega)]
  unfold memByte
  rw [hf i hi]
  simp

/-- The bytes `4, 0, 0, 0` are the `u32` `4`. -/
theorem u32_four {d : DataMem} {a : BitVec 64} (h : BytesAt d a [4, 0, 0, 0]) :
    wordOf d a 4 = 4 := by
  refine (wordAt_of_digits (v := 4) (by decide) fun i hi ↦ ?_).2
  rw [h i (by simpa using hi)]
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals rfl

/-- A word's low `u32`, the `u32` there. -/
theorem wordOf_low {d : DataMem} {a : BitVec 64} :
    wordOf d a 8 % 2 ^ 32 = wordOf d a 4 := by
  have := u32_of_u64 d a 0
  unfold u32At u64At at this
  rw [BitVec.add_zero] at this
  exact this.symm

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k : Nat}

/-- **`vec_with`'s post as `VwOut`**, its `out` at `o`, the ghosts its words. -/
theorem vwOut_of {Sv : Nat} {σ1 : RtState} {d1 d2 : MachineData} {o : BitVec 64}
    (hmo : Mapped d2.dmem o 24) (hk1 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
    (hpre : DecodeHintPre rt S σ0 names arms m0) (hrsi : (reg d1 .rsi).toNat = w m0 4)
    (hres : (word d2.dmem o = BitVec.ofNat 64 (2 ^ 64 - 1) ∧ BytesAt d2.dmem (o + 8#64) [4, 0, 0, 0] ∧
        σ1.live = σ0.live) ∨
      (word d2.dmem o = reg d1 .rsi ∧ word d2.dmem (o + 16#64) = 0#64 ∧
        (((reg d1 .rsi).toNat = 0 ∧ word d2.dmem (o + 8#64) = BitVec.ofNat 64 4 ∧ σ1.live = σ0.live) ∨
          ((reg d1 .rsi).toNat ≠ 0 ∧ word d2.dmem (o + 8#64) ≠ 0 ∧
            (word d2.dmem (o + 8#64)).toNat % 4 = 0 ∧ 4 * (reg d1 .rsi).toNat + 4 ≤ 2 ^ 63 ∧
            Handed Sv σ0 σ1 (fun _ ↦ False) d1 d2 (word d2.dmem (o + 8#64)) (4 * (reg d1 .rsi).toNat) ∧
            σ1.live = (word d2.dmem (o + 8#64), 4 * (reg d1 .rsi).toNat) :: σ0.live)))) :
    VwOut S σ0 σ1 m0 d2 (w m0 4) (word d2.dmem o).toNat (word d2.dmem (o + 8#64)).toNat
      (word d2.dmem (o + 16#64)).toNat := by
  have hw : ∀ t, t + 8 ≤ 24 → word d2.dmem (o + BitVec.ofNat 64 t) =
      BitVec.ofNat 64 (wordOf d2.dmem (o + BitVec.ofNat 64 t) 8) := fun t ht ↦
    word_wordOf fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hmo _ (by omega)
  rcases hres with ⟨h0, h8, hlv⟩ | ⟨h0, h16, hc⟩
  · refine .inl ⟨by rw [h0, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by decide), ?_, hlv⟩
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hw 8 (by decide), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (LibcWitness.wordOf_lt _ _), wordOf_low, u32_four h8]
    rfl
  · refine .inr ⟨by rw [h0, hrsi], by rw [h16]; rfl, ?_⟩
    rcases hc with ⟨hn, hq, hlv⟩ | ⟨hn, hq0, hal, hb, hH, hlv⟩
    · exact .inl ⟨by rw [← hrsi, hn], by rw [hq]; rfl, hlv⟩
    · refine .inr ⟨by rw [← hrsi]; exact hn, fun h ↦ hq0 (BitVec.eq_of_toNat_eq h), hal,
        by rw [← hrsi]; exact hb, ?_, ?_⟩
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hrsi]
        exact Callees.handed_up_off hpre.1 (Callees.oldOk_nil _ _ _) (G := fun _ ↦ False)
          (G' := fun _ ↦ False) (fun _ h ↦ h) (fun _ h ↦ h.elim) hk1 hH
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hrsi]; exact hlv

omit [Host] in
/-- **`arm` past the count**: the leaf's words `A0` and `A1` at `arm`, the count at most the sizes
left. -/
theorem armAt_of_writes {d : DataMem} {n : Nat} (hn : n ≤ arms.length)
    (h0 : wordOf d (reg m0 .r8) 8 = (szp m0 + 8 * n) % 2 ^ 64)
    (h1 : wordOf d (reg m0 .r8 + BitVec.ofNat 64 8) 8 = arms.length - n) :
    ArmAt m0 arms (arms.drop n) d := by
  refine ⟨?_, ?_⟩
  · unfold fieldOf; rw [h1, List.length_drop]
  · unfold fieldOf
    rw [Nat.mul_zero, BitVec.add_zero, h0, List.length_drop,
      show arms.length - (arms.length - n) = n by omega]
    unfold szp fieldOf
    rw [Nat.mul_zero, BitVec.add_zero]

/-- **The call of `vec_with::<u32>`** from `AllocArm`'s block: its precondition from
`decode_hint`'s, and its result at `vwRet`. -/
theorem vw_call (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S) {Sv : Nat}
    (hvw : VwU32Spec rt Sv) (hSv : Sv + frameSize ≤ S) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m0 frameSize (OutD σ0 S m0) NoH (arm 50) (ArmP rt σ0 m0) g st (rtRel σ0.own)) {Sy : SState}
    (hm : Match ((arm 50).envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok ((arm 50).envAt k g st.data) k st1 (.call vwSym 66))
    (hK : w m0 1 = 4) (hn : w m0 4 < 2 ^ 32) (hle : w m0 4 ≤ arms.length)
    (hrsi : Sy.reg .rsi = some (.load 3 32 8)) (hrdi : Sy.reg .rdi = some (.ptr 0 8))
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hwl : writesWithin Sy limVw = true)
    (hA0 : ∀ i < 8, findWrite 2 (0 + i) Sy.mem = some (armA0, i))
    (hA1 : ∀ i < 8, findWrite 2 (8 + i) Sy.mem = some (armA1, i))
    (hok : callOk2 σVw [] resVw (arm 50) vwRet 8 Sy limVw [(0, 8, 32)] [] = true)
    (hcv : ((arm 50).dirty ++ limVw ++ [(0, 8, 32)]).all
      (covered σVw (exOf [] resVw) (arm 50) vwRet) = true) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 k m0 frameSize (OutD σ0 S m0) (HU m0) vwRet
      (VwP rt S σ0 arms m0) (gC σVw [] resVw ((arm 50).envAt k g st.data) st2.data) st2 (rtRel σ0.own)) st1 := by
  obtain ⟨hdf, hrt⟩ := hA.p
  obtain ⟨hS0, hS1, -⟩ := hpre.1.2.1.1
  have hfs : frameSize = 112 := rfl
  set E := (arm 50).envAt k g st.data with hE
  have hreg : E.regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hb0 : E.base 0 = rspOf m0 - BitVec.ofNat 64 frameSize :=
    Env.base_eq (n := frameSize + 8) (by rw [hreg]; rfl)
  have hr2 : E.regions[2]? = some (reg m0 .r8, 16) := by rw [hreg]; rfl
  have hR : ∀ o, o % 8 = 0 → o < 88 → ((Sym.load 3 o 8).eval E).toNat = w m0 (o / 8) :=
    fun o h1 h2 ↦ toNat_rec hpre hS hA hreg (by decide) (fun _ h ↦ h.elim) h1 h2
  -- `arm`'s words at the block: the entry's
  have harm : ∀ o, o % 8 = 0 → o < 16 →
      ((Sym.load 2 o 8).eval E).toNat = fieldOf m0.dmem (reg m0 .r8) (o / 8) := fun o h1 h2 ↦ by
    show (E.load 2 o 8).toNat = _
    rw [Callees.load8, Env.base_eq hr2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (LibcWitness.wordOf_lt _ _)]
    unfold fieldOf
    rw [show 8 * (o / 8) = o by omega]
    exact ProverAsm.Runtime.wordOf_congr fun t ht ↦ by
      rw [addr_add]
      exact arm_kept hpre hS hA hreg rfl (fun _ h ↦ h.elim) (by omega)
  -- the walk to the call: the runtime, memory kept, RSP and RDI
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk
  have hrt1 := leaf_rtW hpre hS hA hreg hm hwl (wr := [1, 2]) (by decide) (by decide) hrt
  have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 frameSize := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, BitVec.ofInt_ofNat, BitVec.add_zero]
  have hrdi1 : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 frameSize + 8#64 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show E.base 0 + BitVec.ofInt 64 8 = _
    rw [hb0]
    rfl
  have hrsi1 : (reg st1.data .rsi).toNat = w m0 4 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    exact hR 32 rfl (by decide)
  have hRt : RtPre rt Sv σ0 st1.data :=
    Callees.rtpre_callee_off hpre.1 hSv (by decide) hrsp1 hk1 hrt1.1.1 hrt1.1.2.2.1.1
  have hsr : ∀ a, scratchRet st1.data Sv a → scratchRet m0 S a := fun a ha ↦ by
    unfold scratchRet at ha ⊢
    rw [hrsp1] at ha
    have hf := rsp_sub (x := rspOf m0) (n := frameSize) (by omega)
    rw [inRange_iff (by rw [rsp_sub (by rw [hf]; omega), hf]; omega), rsp_sub (by rw [hf]; omega), hf] at ha
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  have hPc : Callees.FPre rt Sv σ0 [(.rdi, 24)] st1.data := by
    refine ⟨hm.df.trans hdf, hRt, ?_, List.pairwise_singleton _ _⟩
    intro o ho
    simp only [objAddrs, List.map_cons, List.map_nil, List.mem_singleton] at ho
    subst ho
    dsimp only
    rw [hrdi1]
    refine ⟨fun t ht ↦ hk1.getRt (out8_byte hpre hS ht).2.1 (out8_byte hpre hS ht).1, ?_, ?_, fun t ht ↦ (out8_byte hpre hS ht).2.1, ?_⟩
    · unfold NoWrap
      rw [out8_toNat hpre hS]
      have := (rspOf m0).isLt
      omega
    · unfold Apart
      rw [hrsp1, out8_toNat hpre hS]
      rw [hfs] at hSv hS ⊢
      have hf := rsp_sub (x := rspOf m0) (n := 112) (by omega)
      rw [rsp_sub (by rw [hf]; omega), hf]
      omega
    · intro l hl t ht h
      exact hpre.1.2.1.2.2.2.2.2 l hl t ht (out8_scr hpre hS h).1
  -- the bytes of `decode_hint`'s regions at the call: the function's
  have hentE : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ t < n, Ent σ0 S frameSize m0 [] (b + BitVec.ofNat 64 t) := by
    intro r b n hr t ht
    rw [hreg, List.append_nil] at hr
    exact (regs8_ent hpre hS _ (List.mem_of_getElem? hr)).2 t ht
  -- `arm` past the count at the call
  have hArm1 : ArmAt m0 arms (arms.drop (w m0 4)) st1.data.dmem := by
    refine armAt_of_writes hle ?_ ?_
    · have := u64_reg hm hr2 (o := 0) (by decide) hA0
      rw [BitVec.add_zero] at this
      rw [this]
      show (BinOp.apply .add .W64 ((Sym.load 2 0 8).eval E)
        (BinOp.apply .mul .W64 ((Sym.load 3 32 8).eval E) (BitVec.ofNat 64 8))).toNat = _
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [harm 0 rfl (by decide), hR 32 rfl (by decide), Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by decide),
        Nat.mod_eq_of_lt (show w m0 4 * 8 < 2 ^ 64 from
          Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hn (by decide)) (by decide))]
      unfold szp
      rw [Nat.mul_comm (w m0 4) 8]
    · rw [u64_reg hm hr2 (o := 8) (by decide) hA1]
      show (BinOp.apply .sub .W64 ((Sym.load 2 8 8).eval E) ((Sym.load 3 32 8).eval E)).toNat = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.toNat_sub_of_le (by
          rw [BitVec.le_def, harm 8 rfl (by decide), hR 32 rfl (by decide)]
          show w m0 4 ≤ fieldOf m0.dmem (reg m0 .r8) 1
          rw [hpre.2.2.2.1]; exact hle),
        harm 8 rfl (by decide), hR 32 rfl (by decide)]
      show fieldOf m0.dmem (reg m0 .r8) 1 - w m0 4 = _
      rw [hpre.2.2.2.1]
  refine Eventually.mono (At2.call hA hm hpc (hvw σ0) hPc rfl (B := vwRet) (σ := σVw) (res := [])
    (resM := resVw) (p := 8) (lim := limVw) (clim := [(0, 8, 32)]) (cp := [])
    (Rc := fun a ↦ σ0.own a ∨ scratch st1.data Sv a ∨ (st1.data.dmem.get? a).isNone) hok ?_)
    fun st2 h ↦ h
  intro st2 ⟨hdf2, σ1, hrp, hown, hhole, hres⟩
  -- `out`'s bytes: region `0` from `8` to `32`
  have hgift : ∀ a, InRange (reg st1.data .rdi) 24 a → InLim E [(0, 8, 32)] a := by
    intro a h
    rw [hrdi1] at h
    have hnw : NoWrap (rspOf m0 - BitVec.ofNat 64 frameSize + 8#64) 24 := by
      unfold NoWrap; rw [out8_toNat hpre hS]; have := (rspOf m0).isLt; omega
    rw [inRange_nat hnw, out8_toNat hpre hS] at h
    have hf := rsp_sub (x := rspOf m0) (n := frameSize) (by rw [hfs] at hS ⊢; omega)
    refine ⟨(0, 8, 32), List.mem_singleton_self _, _, _, (by rw [hreg]; rfl), ?_, ?_⟩ <;>
      simp only <;> rw [hf, hfs] <;> omega
  have hE1 : ∀ a, InLim E ((arm 50).dirty ++ limVw ++ [(0, 8, 32)]) a →
      InLim (vwRet.envAt k (gC σVw [] resVw E st2.data) st2.data) vwRet.dirty a :=
    fun a h ↦ covered_all (gC_gok _ _ _ _ _) hcv h
  -- `arm`'s bytes across the call: none of the runtime's, the stack's or `out`'s
  have harm2 : ∀ i < 16, st2.data.dmem.get? (reg m0 .r8 + BitVec.ofNat 64 i) =
      st1.data.dmem.get? (reg m0 .r8 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have he := hentE 2 _ _ hr2 i hi
    refine hrp.2.2.2.1 _ fun h ↦ ?_
    rcases h with h | h | h | h
    · exact he.2 (.inl h)
    · exact he.2 (Callees.scratch_out hpre.1 hSv hrsp1 h)
    · obtain ⟨q, hq, b, sz, hb', h1, h2⟩ := hgift _ h
      rw [List.mem_singleton] at hq
      subst hq
      rw [hreg] at hb'
      simp only [regs8, frameRs, List.cons_append, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, -⟩ := hb'
      exact arm_not_scr hpre hi (frame_scr hpre hS (by simp only at h1; omega) (by simp only at h2; omega))
    · have := hk1.getRt (fun ho ↦ he.2 (.inl ho)) he.1
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  refine ⟨⟨hrp.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ ?_, fun r b n hr t ht h ↦ ?_,
      hrp.keep.call fun _ h ↦ ⟨.inl h, .inl h⟩,
      hrp.1.1⟩, (fun c hc ↦ by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq ↦ by cases hq),
    (fun q hq ↦ by cases hq), fun a h ↦ .inl (hE1 a (h.elim id False.elim)), ?_⟩
  · rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inl (hgift a h)
    · exact .inr (.inl (.inr (.inr h)))
  · rcases h with h | h | h
    · exact .inl (.inl h)
    · exact .inl (Callees.scratch_out hpre.1 hSv hrsp1 h)
    · exact hk1.out (fun _ ho ↦ .inl ho) h
  · have he := hentE r b n hr t ht
    rcases h with h | h | h
    · exact he.2 (.inl h)
    · exact he.2 (Callees.scratch_out hpre.1 hSv hrsp1 h)
    · have := hk1.getRt (fun ho ↦ he.2 (.inl ho)) he.1
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · -- `VwP`: the count, the runtime, the result's words
    have hrt2 : RtH rt σ0 m0 σ1 st2.data := ⟨⟨hrp.2.1, hrp.2.2.1, ⟨hrp.got, hrp.threads⟩,
      fun a ha ↦ (hown a ha).elim .inl fun h ↦ (hk1.isNoneRt h).elim .inl fun h ↦ .inr (.inl h)⟩, hrt1.2.trans hhole⟩
    have hng' : NoGift σ0 σ1 m0 := fun a ha ↦ (hown a ha).elim .inl hk1.isNoneRt
    set o := reg st1.data .rdi with hodef
    have hmo : Mapped st2.data.dmem o 24 := fun t ht ↦
      have hob := hPc.2.2.1 (o, 24) (by simp [objAddrs, hodef])
      hrp.keep.getRt (hob.2.2.2.1 t ht) (hob.1 t ht)
    have hb0' : E.base 0 = o - 8#64 := by rw [hb0, hrdi1, BitVec.add_sub_cancel]
    have hg : ∀ t, E.base 0 + BitVec.ofNat 64 (8 + t) = o + BitVec.ofNat 64 t := fun t ↦ by
      rw [hb0', BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    have e42 : gC σVw [] resVw E st2.data 42 = word st2.data.dmem o := by
      show word _ (E.base 0 + BitVec.ofNat 64 8) = _
      rw [hg 0, BitVec.add_zero]
    have e43 : gC σVw [] resVw E st2.data 43 = word st2.data.dmem (o + 8#64) := by
      show word _ (E.base 0 + BitVec.ofNat 64 16) = _
      rw [hg 8]
    have e44 : gC σVw [] resVw E st2.data 44 = word st2.data.dmem (o + 16#64) := by
      show word _ (E.base 0 + BitVec.ofNat 64 24) = _
      rw [hg 16]
    have e45 : (gC σVw [] resVw E st2.data 45).toNat = w m0 4 := hR 32 rfl (by decide)
    have e46 : (gC σVw [] resVw E st2.data 46).toNat = szp m0 := harm 0 rfl (by decide)
    refine ⟨hdf2, ⟨hK, hn, hle, hArm1.congr fun i hi ↦ harm2 i hi⟩, e45, e46, σ1, hrt2, hng', ?_⟩
    rw [e42, e43, e44]
    exact vwOut_of hmo hk1 hpre hrsi1 hres

end

end

end ProverX64V3Clmul.Shim.DecodeHint
