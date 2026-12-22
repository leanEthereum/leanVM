module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Check.Frame
public import NativeRustcVm.Transcript.Update

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcVmX64.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm (Region EWsAt)
open NativeRustcVm.KeccakGkr (ClaimAt KeccakOutAt claimBytes outBytes slicesOff rowsBytes)
open LeanVM.Protocol.Verifier
set_option linter.concreteInstances false

@[expose] public section

/-- An arithmetic argument in caller memory, with both its extent and contents. -/
structure CheckArray (m0 d : MachineData) (p n : BitVec 64) (xs : Array EW) : Prop where
  ok : SliceOk m0 p n N
  contents : EWsAt d.dmem p xs.toList
  count : n.toNat = xs.size

end

public section

variable {m0 d d' : MachineData} {p n : BitVec 64} {xs : Array EW}

theorem CheckArray.keep (h : CheckArray m0 d p n xs) (hst : StackOk m0 N) {os : List Nat}
    (hk : CheckKeep m0 os d d') : CheckArray m0 d' p n xs := by
  refine ⟨h.ok, hk.bytes hst h.contents ?_ h.ok.1.2 h.ok.2, h.count⟩
  rw [NativeRustcVm.length_ewsBytes, Array.length_toList, h.count]

theorem CheckArray.slice (h : CheckArray m0 d p n xs) : NativeRustcVmX64.slice d p n = xs := by
  unfold NativeRustcVmX64.slice
  rw [h.count, ← Array.length_toList, NativeRustcVm.ewsOf_of_ewsAt h.contents, Array.toArray_toList]

variable [Kraken.Labels] {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW}
  {x : OpenData}

omit [Kraken.Labels] in
theorem check_output_region :
    (⟨oA m0, outBytes⟩ : Region) ∈ openWrites m0 := .tail _ (.head _)

theorem check_claim_region : (⟨reg m0 .r8, claimBytes⟩ : Region) ∈ reads a inst m0 :=
  .tail _ (.tail _ (.tail _ (.head _)))

theorem check_claim (h : PreOk a s inst first claim iw m0) (hb : Body m0 d) :
    ClaimAt d.dmem (reg m0 .r8) claim := by
  have hn : NativeRustcVm.NoWrap (reg m0 .r8) claimBytes :=
    (Areas.ok h.areas (List.mem_append_right _ check_claim_region)).2
  have keep {p : Nat} {bs : List UInt8} (hB : NativeRustcVm.BytesAt m0.dmem (off (reg m0 .r8) p) bs)
      (hle : p + bs.length ≤ claimBytes) : NativeRustcVm.BytesAt d.dmem (off (reg m0 .r8) p) bs := by
    refine bytesAt_congr hB fun i hi ↦ read_kept h hb.same check_claim_region ?_
    change InRange (reg m0 .r8) claimBytes _
    rw [off_add]
    unfold NativeRustcVm.NoWrap at hn
    exact inRange_off_self (by omega) (by omega)
  obtain ⟨hv, ⟨hmn, hmw, hma⟩, ⟨hpn, hpw, hpa⟩⟩ := h.claimAt
  refine ⟨?_, ⟨hmn, ?_, ?_⟩, ⟨hpn, ?_, ?_⟩⟩
  · rw [← off_zero (reg m0 .r8)] at hv ⊢
    exact keep (p := 0) hv (by simp [NativeRustcVm.length_ewBytes, claimBytes])
  · exact keep (p := 24) hmw (by rw [NativeRustcVm.length_wordBytes]; decide)
  · change EWsAt _ (off (off (reg m0 .r8) 24) 8) _ at hma ⊢
    rw [off_off] at hma ⊢
    refine keep (p := 32) (bs := claim.mu.toList.flatMap NativeRustcVm.ewBytes) hma ?_
    rw [NativeRustcVm.length_ewsBytes]
    change 32 + 24 * _ ≤ 1144
    change _ ≤ 16 at hmn
    omega
  · exact keep (p := 416) hpw (by rw [NativeRustcVm.length_wordBytes]; decide)
  · change EWsAt _ (off (off (reg m0 .r8) 416) 8) _ at hpa ⊢
    rw [off_off] at hpa ⊢
    refine keep (p := 424) (bs := claim.point.toList.flatMap NativeRustcVm.ewBytes) hpa ?_
    rw [NativeRustcVm.length_ewsBytes]
    change 424 + 24 * _ ≤ 1144
    change _ ≤ 30 at hpn
    omega

theorem check_inst (h : PreOk a s inst first claim iw m0) (hb : Body m0 d) :
    CheckArray m0 d (reg m0 .rsi) (BitVec.ofNat 64 inst.size) inst := by
  have hm : ewsRegion (reg m0 .rsi) inst.size ∈ reads a inst m0 := .tail _ (.head _)
  have hn := (Areas.ok h.areas (List.mem_append_right _ hm)).2
  have hs : inst.size < 2 ^ 64 := by have := h.instMax; omega
  refine ⟨?_, bytesAt_congr h.instAt (fun i hi ↦ read_kept h hb.same hm ?_), toNat_ofNat_lt hs⟩
  · simpa only [off_zero] using check_region h.areas (Or.inr hm) (p := 0) (n := inst.size) (by simp) hs
  · rw [NativeRustcVm.length_ewsBytes, Array.length_toList] at hi
    change InRange (reg m0 .rsi) (24 * inst.size) _
    change (reg m0 .rsi).toNat + 24 * inst.size ≤ 2 ^ 64 at hn
    exact inRange_off_self hi (by omega)

omit [Kraken.Labels] in
theorem check_take (n : Nat) (he : EWsAt d.dmem p xs.toList) :
    EWsAt d.dmem p (xs.extract 0 n).toList := by
  rw [Array.toList_extract]
  simpa [List.extract] using he.take n

omit [Kraken.Labels] in
theorem check_extract (l r : Nat) (he : EWsAt d.dmem p xs.toList) :
    EWsAt d.dmem (off p (24 * l)) (xs.extract l r).toList := by
  rw [Array.toList_extract]
  simpa only [List.extract] using (he.drop l).take (r - l)

theorem check_out_slice (h : PreOk a s inst first claim iw m0) (hI : Ready a inst claim x m0 d)
    {l r : Nat} (hl : l ≤ r) (hr : r ≤ x.pt.size) :
    CheckArray m0 d (off (oA m0) (8 + 24 * l)) (BitVec.ofNat 64 (r - l)) (x.pt.extract l r) := by
  have hp := hI.out.1.1
  rw [Array.length_toList] at hp
  have hp' : x.pt.size ≤ 36 := hp
  have hn : r - l < 2 ^ 64 := by omega
  refine ⟨check_region h.areas (.inl check_output_region) (by change _ ≤ 2408; omega) hn, ?_, ?_⟩
  · rw [← off_off]
    exact check_extract l r hI.out.1.2.2
  · rw [toNat_ofNat_lt hn, Array.size_extract, Nat.min_eq_left hr]

omit [Kraken.Labels] in
private theorem keep_out {p : BitVec 64} {pt sl : Array EW} {os : List Nat}
    (hst : StackOk m0 N) (hn : NativeRustcVm.NoWrap p outBytes) (ha : OffStack m0 p outBytes N)
    (hk : CheckKeep m0 os d d') (hOut : KeccakOutAt d.dmem p pt sl) :
    KeccakOutAt d'.dmem p pt sl := by
  have keep {o : Nat} {bs : List UInt8} (hB : NativeRustcVm.BytesAt d.dmem (off p o) bs)
      (hle : o + bs.length ≤ outBytes) : NativeRustcVm.BytesAt d'.dmem (off p o) bs :=
    hk.bytes hst hB (n := outBytes - o) (by omega)
      (NativeRustcVm.NoWrap.sub hn (by omega)) (Whir.OffStack.sub ha hn (by omega))
  obtain ⟨⟨hp, hw, he⟩, hsl, hs⟩ := hOut
  refine ⟨⟨hp, ?_, ?_⟩, hsl, ?_⟩
  · exact hk.bytes hst hw (by rw [NativeRustcVm.length_wordBytes]; decide) hn ha
  · exact keep (o := 8) (bs := pt.toList.flatMap NativeRustcVm.ewBytes) he
      (by rw [NativeRustcVm.length_ewsBytes]; change _ ≤ 2408; change _ ≤ 36 at hp; omega)
  · exact keep (o := slicesOff) (bs := sl.toList.flatMap NativeRustcVm.ewBytes) hs
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hsl]; decide)

theorem check_out_keep (h : PreOk a s inst first claim iw m0) {os : List Nat}
    (hk : CheckKeep m0 os d d') (hOut : KeccakOutAt d.dmem (oA m0) x.pt x.sl) :
    KeccakOutAt d'.dmem (oA m0) x.pt x.sl := by
  let r : Region := ⟨oA m0, outBytes⟩
  have hr : r ∈ openWrites m0 := check_output_region
  have hmem : r ∈ openWrites m0 ++ reads a inst m0 := List.mem_append_left _ hr
  have hn := (Areas.ok h.areas hmem).2
  have ha := Areas.apart_stack h.areas hr
  exact keep_out (p := oA m0) (pt := x.pt) (sl := x.sl) h.stack hn ha hk hOut

theorem check_ts_keep (h : PreOk a s inst first claim iw m0) {os : List Nat}
    (hk : CheckKeep m0 os d d') (ht : TStateAt d.dmem (tA m0) a x.state) :
    TStateAt d'.dmem (tA m0) a x.state := by
  have htMem : (⟨tA m0, tstateBytes⟩ : Region) ∈ openWrites m0 := .head _
  have haMem : a ∈ reads a inst m0 := .head _
  have hn := noWrap_stackBelow h.stack
  refine ht.frame hk.kept (fun q hq ↦ ⟨?_, ?_⟩) hk.same
  · exact not_inRange_of_apart (Areas.apart_stack h.areas htMem).symm hn
      (Areas.ok h.areas (List.mem_append_left _ htMem)).2 (inRange_mono hq (by omega))
  · exact not_inRange_of_apart (Areas.stack_read h.areas haMem) hn
      (Areas.ok h.areas (List.mem_append_right _ haMem)).2 (inRange_mono hq (by omega))

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
