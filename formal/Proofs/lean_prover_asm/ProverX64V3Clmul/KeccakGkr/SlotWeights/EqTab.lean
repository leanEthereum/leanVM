module

public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Eq
public import ProverX64V3Clmul.Mle.FillTab.There
public import ProverX64V3Clmul.Mle.EqTabSer.Facts

/-!
# `eq_table`'s contract at `slot_weights`' call

`eqCall_of_spec`: `eq_table`'s contract (`EqTab.EqTableSpec`) gives `EqCall`, the hypothesis
`edgeEntry` takes. At the call, `SwPre` at the entry and the call's facts (`EqCallPre`) give
`EqTabPre` (`eqTabPre_of`).

- `shared_iff`, `w_iff`: the dispatch's shared bytes, and those it writes, are the entry's at the
  call (they are off the stack, the only memory written before it).
- `Area.fill_sub`: a range of the precondition that is none of the shared bytes is, from any offset,
  a `FillTab.Area` at the call; `out_fill`: so is `eq_table`'s `Vec` in the frame.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotWeights

open NativeRustcX64 ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverAsm.Runtime hiding Disp
open ProverAsm.Model.KeccakGkr (Shape)
open LeanVM.Protocol.Verifier
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Mle.EqTab (EqTableSpec EqTabPre EqTabPost)

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {D : BitVec 64 → Prop} {sh : Shape} {c : KeccakClaim}
  {pp wp : BitVec 64} {first count : Nat} {m0 m : MachineData}

/-- **The dispatch's shared bytes keep their values up to the call**: they are off the stack. -/
theorem shared_get (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hc : EqCallPre rt S σ D m0 sh c pp m) {q : BitVec 64} (hq : X.Shared lines m0.dmem q) :
    m.dmem.get? q = m0.dmem.get? q :=
  hc.same q fun hf ↦ hpre.stackX q (frame_scratchRet hpre.rt.1 hf) hq

/-- The dispatch's shared bytes at the call are the entry's. -/
theorem shared_iff (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hc : EqCallPre rt S σ D m0 sh c pp m) (q : BitVec 64) :
    X.Shared lines m.dmem q ↔ X.Shared lines m0.dmem q :=
  Mle.FillTab.Disp.shared_congr
    (fun hT _ hp ↦ shared_get hpre hc (Mle.FillTab.Disp.shared_of_array hT hp)) q

/-- The bytes the dispatch may write at the call are the entry's. -/
theorem w_iff (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hc : EqCallPre rt S σ D m0 sh c pp m) (q : BitVec 64) :
    X.W lines m.dmem q ↔ X.W lines m0.dmem q :=
  Mle.FillTab.Disp.W_congr
    (fun hT _ hp ↦ shared_get hpre hc (Mle.FillTab.Disp.shared_of_array hT hp)) q

/-- The call's stack, as numbers: `128` bytes below the entry's RSP. -/
theorem call_geo (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hc : EqCallPre rt S σ D m0 sh c pp m) :
    (rspOf m).toNat = (rspOf m0).toNat - frameBytes ∧ S + frameBytes ≤ (rspOf m0).toNat ∧
      (rspOf m0).toNat + 8 ≤ 2 ^ 64 := by
  have hT := hpre.rt.1.1
  refine ⟨?_, hT, hpre.rt.1.2.1⟩
  rw [hc.rsp, toNat_sub_of_le (by unfold frameBytes at *; omega)]

/-- The call's stack, with its return address, is the entry's. -/
theorem scratchRet_call (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hc : EqCallPre rt S σ D m0 sh c pp m) {q : BitVec 64} (h : scratchRet m S q) :
    scratchRet m0 (S + frameBytes) q := by
  obtain ⟨h1, h2, h3⟩ := call_geo hpre hc
  rw [scratchRet_iff (by rw [h1]; unfold frameBytes at *; omega)
    (by rw [h1]; unfold frameBytes at *; omega), h1] at h
  rw [scratchRet_iff h2 h3]
  unfold frameBytes at *
  omega

/-- **A range of the precondition** that is none of the dispatch's shared bytes is, from offset
`j`, `k` bytes of a `FillTab.Area` at the call. -/
theorem Area.fill_sub (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hc : EqCallPre rt S σ D m0 sh c pp m) {b : BitVec 64} {n j k : Nat} (h : Area S σ D m0 b n)
    (hs : ∀ i < n, ¬ X.Shared lines m0.dmem (b + BitVec.ofNat 64 i)) (hjk : j + k ≤ n) :
    Mle.FillTab.Area S σ X lines m (b + BitVec.ofNat 64 j) k := by
  obtain ⟨h1, h2, h3⟩ := call_geo hpre hc
  have hnw : b.toNat + n ≤ 2 ^ 64 := h.2.1
  have hap := h.2.2.1
  unfold Apart at hap
  rw [stack_toNat hpre] at hap
  -- The bytes are the range's: `b + j + i` is `b + (j + i)`.
  have hidx : ∀ i, b + BitVec.ofNat 64 j + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (j + i) :=
    fun i ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  -- The start, unless the range ends at `2^64` with nothing left (`k = 0`).
  have hstart : (b + BitVec.ofNat 64 j).toNat = b.toNat + j ∨
      ((b + BitVec.ofNat 64 j).toNat = 0 ∧ k = 0) := by
    rcases Nat.lt_or_ge (b.toNat + j) (2 ^ 64) with hl | hl
    · exact .inl (toNat_add_of_lt hl)
    · refine .inr ⟨?_, by omega⟩
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, show b.toNat + j = 2 ^ 64 by omega,
        Nat.mod_self]
  refine ⟨fun i hi ↦ by rw [hidx]; exact hc.kept _ (h.1 _ (by omega)), ?_, ?_, ?_, fun i hi ↦ ?_⟩
  · unfold NoWrap
    rcases hstart with hs0 | ⟨hs0, hk0⟩ <;> rw [hs0] <;> omega
  · intro i hi hs
    rw [scratchRet_iff (by rw [h1]; unfold frameBytes at *; omega)
      (by rw [h1]; unfold frameBytes at *; omega), h1, hidx,
      toNat_add_of_lt (by omega)] at hs
    unfold frameBytes at *
    omega
  · intro l hl i hi hin
    rcases hstart with hs0 | ⟨-, rfl⟩
    · rw [inRange_num hs0 (by omega)] at hin
      refine h.2.2.2.1 l hl i hi ?_
      rw [inRange_num rfl hnw]
      omega
    · exact Nat.not_lt_zero _ hin
  · rw [hidx]
    refine ⟨(h.2.2.2.2 _ (by omega)).1, ?_⟩
    rw [shared_iff hpre hc]
    exact hs _ (by omega)

/-- **An `AreaX` of the precondition** is a `FillTab.Area` at the call. -/
theorem AreaX.fill (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hc : EqCallPre rt S σ D m0 sh c pp m) {b : BitVec 64} {n : Nat}
    (h : AreaX S σ X lines D m0 b n) : Mle.FillTab.Area S σ X lines m b n := by
  have := Area.fill_sub hpre hc h.1 h.2 (j := 0) (k := n) (by omega)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- `eq_table`'s `Vec`, `40` above the call's RSP, is on the entry's stack. -/
theorem out_scratchRet (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hc : EqCallPre rt S σ D m0 sh c pp m) :
    (reg m .rdi).toNat = (rspOf m0).toNat - 88 ∧
      ∀ p, InRange (reg m .rdi) 24 p → scratchRet m0 (S + frameBytes) p := by
  obtain ⟨h1, h2, h3⟩ := call_geo hpre hc
  have hb : (reg m .rdi).toNat = (rspOf m0).toNat - 88 := by
    rw [hc.rdi, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl,
      toNat_add_of_lt (by rw [h1]; unfold frameBytes at *; omega), h1]
    unfold frameBytes at *
    omega
  refine ⟨hb, fun p hp ↦ ?_⟩
  rw [inRange_num hb (by omega)] at hp
  rw [scratchRet_iff h2 h3]
  unfold frameBytes at *
  omega

/-- **`eq_table`'s `Vec`** is a `FillTab.Area` at the call. -/
theorem out_fill (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hc : EqCallPre rt S σ D m0 sh c pp m) :
    Mle.FillTab.Area S σ X lines m (reg m .rdi) 24 := by
  obtain ⟨h1, h2, h3⟩ := call_geo hpre hc
  obtain ⟨hb, hin⟩ := out_scratchRet hpre hc
  have hst := hpre.rt.1
  have hs0 := stack_toNat hpre
  have hbyte : ∀ i < 24, InRange (reg m .rdi) 24 (reg m .rdi + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [inRange_num hb (by omega), toNat_add_of_lt (by omega), hb]
    omega
  refine ⟨fun i hi ↦ hc.kept _ (Mle.EqTabSer.Mapped.sub hst.2.2
      (by rw [hs0, hb]; unfold frameBytes at *; omega)
      (by rw [hs0, hb]; unfold frameBytes at *; omega)
      (by rw [hs0]; unfold frameBytes at *; omega) i hi), ?_, ?_,
    fun l hl i hi hp ↦ hpre.rt.2.2.2.2.2 l hl i hi (hin _ hp), fun i hi ↦ ?_⟩
  · unfold NoWrap
    omega
  · intro i hi hs
    rw [scratchRet_iff (by rw [h1]; unfold frameBytes at *; omega)
      (by rw [h1]; unfold frameBytes at *; omega), h1, toNat_add_of_lt (by omega), hb] at hs
    unfold frameBytes at *
    omega
  · have hp := hin _ (hbyte i hi)
    exact ⟨hpre.rt.2.2.2.1 _ hp, by rw [shared_iff hpre hc]; exact hpre.stackX _ hp⟩

/-- **`eq_table`'s precondition at the call**, from `slot_weights`' at the entry. -/
theorem eqTabPre_of (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hc : EqCallPre rt S σ D m0 sh c pp m) : EqTabPre rt S Sc σ X lines D (rOf sh c) m := by
  have hlen : (rOf sh c).length = c.point.length - sh.packVars := List.length_drop
  have hpv := hc.pv
  obtain ⟨h1, -, -⟩ := call_geo hpre hc
  obtain ⟨hb, -⟩ := out_scratchRet hpre hc
  have hrA : Mle.FillTab.Area S σ X lines m (reg m .rsi) (24 * (rOf sh c).length) := by
    rw [hc.rsi]
    exact Area.fill_sub hpre hc hpre.pointA hpre.pointS (by rw [hlen]; omega)
  have hwd : ∀ {a : BitVec 64} {n v : Nat}, AreaX S σ X lines D m0 a n → WordAt m0.dmem a n v →
      WordAt m.dmem a n v := fun ha hw ↦ hw.of_agree fun i hi ↦ Area.same hpre ha.1 hc.same hi
  refine ⟨hc.rt, hc.df, hc.rsp16, by rw [hlen]; exact hpre.eqStack, hpre.hSc, hc.len, hc.rdx,
    hc.rAt, hrA, out_fill hpre hc, ?_, hwd hpre.oneA hpre.one, (AreaX.fill hpre hc hpre.oneA).ro,
    hwd hpre.s32A hpre.s32, hpre.s32Al, (AreaX.fill hpre hc hpre.s32A).ro, hwd hpre.s16A hpre.s16,
    hpre.s16Al, (AreaX.fill hpre hc hpre.s16A).ro,
    hpre.disp.of_kept hc.kept fun q hq ↦ shared_get hpre hc hq,
    fun q hq hsh ↦ hpre.stackX q (scratchRet_call hpre hc hq) ((shared_iff hpre hc q).mp hsh),
    fun hT ↦ (hpre.there hT).next ((hpre.there hT).entryOk hpre.rt hpre.disp hpre.stackX (hpre.disp.vtOk hpre.stackX)) hT
      (hpre.disp.since_write hT hc.kept fun q hq ↦ shared_get hpre hc hq) (hpre.disp.of_kept hc.kept fun q hq ↦ shared_get hpre hc hq)
      (fun _ hb _ _ ↦ hb) fun q hq ↦ shared_get hpre hc (Mle.FillTab.Disp.shared_of_ro hT hq),
    fun q hq ↦ hpre.dW q ((w_iff hpre hc q).mp hq)⟩
  -- The `Vec` in the frame and the point in the claim's buffer are apart.
  rcases Nat.eq_zero_or_pos (rOf sh c).length with h0 | hpos
  · exact .inr h0
  left
  have hnw : pp.toNat + 24 * c.point.length ≤ 2 ^ 64 := hpre.pointA.2.1
  have hap := hpre.pointA.2.2.1
  unfold Apart at hap ⊢
  rw [stack_toNat hpre] at hap
  rw [hb, hc.rsi, toNat_add_of_lt (by rw [hlen] at hpos; omega)]
  rw [hlen] at hpos ⊢
  unfold frameBytes at *
  omega

end

public section

variable [Host] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {D : BitVec 64 → Prop} {sh : Shape} {c : KeccakClaim}
  {pp wp : BitVec 64} {first count : Nat} {m0 : MachineData}

/-- **`eq_table`'s contract gives `EqCall`** at `slot_weights`' call. -/
theorem eqCall_of_spec (hspec : EqTableSpec rt Sc X)
    (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0) :
    EqCall rt S σ X lines D m0 sh c pp :=
  fun m hc ↦ hspec S σ lines D (rOf sh c) m (eqTabPre_of hpre hc)

end

end ProverX64V3Clmul.KeccakGkr.SlotWeights
