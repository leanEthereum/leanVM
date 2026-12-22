module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.Index
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Mem
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Exit
import NativeVm.Math.Keccak.Facts

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm (EWAt EWsAt WordAt ewOf)
open NativeRustcVm.Transcript (off TStateAt)
open NativeRustcVm.KeccakGkr (eqOff)

@[expose] public section

abbrev wBase (m : MachineData) := stackBelow m frameBytes
abbrev wScratch (m : MachineData) := sA m + 76800#64
abbrev zScratch (m : MachineData) := sA m + 161280#64

/-- The accumulation phase writes these 1600 cubic weights in addition to the prior outputs. -/
def wWeights (m : MachineData) (p : BitVec 64) : Prop :=
  wFront m p ∨ InRange (wScratch m) 38400 p

/-- The three multiplier calls use only low local slots and stack below the frame. -/
def wLocal (m : MachineData) (p : BitVec 64) : Prop :=
  (stackBelow m verifyLayerStack).toNat ≤ p.toNat ∧ p.toNat < (wBase m).toNat + 112

/-- Between loop heads, only scratch results, low locals and the outgoing stack may change. -/
def wLoop (m : MachineData) (p : BitVec 64) : Prop :=
  wLocal m p ∨ InRange (wScratch m) 38400 p

/-- b65 additionally saves the result base at offset 136. -/
def wPhase (m : MachineData) (p : BitVec 64) : Prop :=
  wLoop m p ∨ InRange (off (wBase m) 136) 8 p

def laneFactor (lp : Array EW) (b : EW) (i : Nat) : EW :=
  (laneEq lp).getD i 0 + b * ((laneEq lp).getD (shiftedLane i 4) 0 +
    b * (laneEq lp).getD (shiftedLane i 3) 0)

structure WRun (m : MachineData) (before : DataMem) (lp : Array EW) (b : EW) (n : Nat)
    (d : MachineData) : Prop where
  body : Body m (wWeights m) 8 d
  mapped : Kept before d.dmem
  kept : SameOutside before d.dmem (wPhase m)
  base : WordAt d.dmem (off (wBase m) 136) (.ofBitVec (wScratch m))
  zptr : WordAt d.dmem (off (wBase m) 64) (.ofBitVec (zScratch m))
  filled : ∀ i < n, EWAt d.dmem (off (wScratch m) (24 * i)) ((layerWeights lp b).getD i 0)

structure WInputs (m : MachineData) (lp : Array EW) (b : EW) (d : DataMem) : Prop where
  size : lp.size = 11
  beta : EWAt d (off (wBase m) 552) b
  lane : EWsAt d (off (wBase m) 576) (laneEq lp).toList
  slice : EWsAt d (zScratch m) (sliceEq lp).toList
  zptr : WordAt d (off (wBase m) 64) (.ofBitVec (zScratch m))

structure LaneHead (m d : MachineData) (i : Nat) : Prop where
  lane : reg d .rsi = BitVec.ofNat 64 i
  count : reg d .rax = BitVec.ofNat 64 (1600 - 64 * i)
  dst : reg d .r13 = off (wScratch m) (1536 * i)
  tmp : reg d .r14 = off (wBase m) 16

structure SliceHead (m d : MachineData) (i z : Nat) (val : EW) : Prop where
  dst : reg d .r13 = off (wScratch m) (1536 * i)
  src : reg d .rbx = zScratch m
  idx : reg d .rbp = BitVec.ofNat 64 (24 * z)
  lane : ewArg (reg d .r15) (reg d .r12) (reg d .r14) = val
  laneIdx : WordAt d.dmem (off (wBase m) 48) i.toUInt64
  count : WordAt d.dmem (off (wBase m) 56) (1600 - 64 * i).toUInt64

end

public section

variable {m : MachineData}

theorem laneEq_size {p : Array EW} (h : p.size = 11) : (laneEq p).size = 32 := by
  simp [laneEq, NativeVm.Math.Keccak.eqKernel_size, h]

theorem sliceEq_size {p : Array EW} (h : p.size = 11) : (sliceEq p).size = 64 := by
  simp [sliceEq, NativeVm.Math.Keccak.eqKernel_size, h]

theorem layerWeights_size (p : Array EW) (b : EW) : (layerWeights p b).size = 1600 := by
  simp [layerWeights, keccakChiWeights, LeanVM.Protocol.Verifier.keccakBits]

theorem weight_value (p : Array EW) (b : EW) {i z : Nat} (hi : i < 25) (hz : z < 64) :
    (layerWeights p b).getD (64 * i + z) 0 = laneFactor p b i * (sliceEq p).getD z 0 := by
  have h : 64 * i + z < 1600 := by omega
  have hi' : (64 * i + z) / 64 = i := by omega
  have hz' : (64 * i + z) % 64 = z := by omega
  simp [layerWeights, keccakChiWeights, laneFactor, Array.getD, LeanVM.Protocol.Verifier.keccakBits,
    h, hi, hi', hz', shiftedLane_eq]

theorem weights_outs (g : Geo m) : ∀ q, wWeights m q → outs m q := by
  intro q hq
  rcases hq with h | h
  · rcases h with h | h
    · exact .inl h
    · refine .inr (.inr ?_)
      have hn := g.hs
      have ha : (off (sA m) eqOff).toNat = (sA m).toNat + 161280 := g.sa (by native_decide)
      have hl := g.lN
      change InRange (lA m) 124416 q
      rw [Sym.inRange_iff (by omega)]
      rw [Sym.inRange_iff (show NativeRustcVm.NoWrap (off (sA m) eqOff) 1536 by
        unfold NativeRustcVm.NoWrap; rw [ha]; omega), ha] at h
      omega
  · refine .inr (.inr ?_)
    have hn := g.hs
    have ha : (wScratch m).toNat = (sA m).toNat + 76800 := g.sa (by native_decide)
    have hl := g.lN
    change InRange (lA m) 124416 q
    rw [Sym.inRange_iff (by omega)]
    rw [Sym.inRange_iff (show NativeRustcVm.NoWrap (wScratch m) 38400 by
      unfold NativeRustcVm.NoWrap; rw [ha]; omega), ha] at h
    omega

theorem weight_body {d : MachineData} (hb : Body m (wFront m) 8 d) : Body m (wWeights m) 8 d :=
  ⟨hb.fr, fun p hp ↦ hb.same p (fun h ↦ hp (h.elim Or.inl (Or.inr ∘ Or.inl)))⟩

theorem weight_range (g : Geo m) {p : BitVec 64} {o n : Nat} (h : o + n ≤ 38400)
    (hn : 0 < n) (hp : InRange (off (wScratch m) o) n p) : InRange (wScratch m) 38400 p := by
  have hg := g.hs
  have hbase : (wScratch m).toNat = (sA m).toNat + 76800 := g.sa (by native_decide)
  have he : (off (wScratch m) o).toNat = (sA m).toNat + 76800 + o := by
    rw [off, NativeRustcVm.addr_add_add, g.sa (by omega)]
    omega
  rw [Sym.inRange_iff (by omega), hbase]
  rw [Sym.inRange_iff (by omega), he] at hp
  omega

theorem wPhase_frame (g : Geo m) {d d' : DataMem} (h : SameOutside d d' (wPhase m))
    {o n : Nat} (hlo : 112 ≤ o) (hhi : o + n ≤ 3928) (hmiss : o + n ≤ 136 ∨ 144 ≤ o) :
    FrSame m d d' o n := by
  intro i hi
  apply h
  have hq := g.fa (o := o + i) (by omega)
  have ha : (off (wBase m) 136).toNat = (rspOf m).toNat - 3920 + 136 := g.fa (by native_decide)
  have hbase := g.fbN
  have hn := g.hs
  have hs := g.hss
  have ht := g.top
  have hsa : (wScratch m).toNat = (sA m).toNat + 76800 := g.sa (by native_decide)
  rintro ((hw | hw) | hw)
  · unfold wLocal at hw
    rw [off, hq, hbase] at hw
    omega
  · rw [Sym.inRange_iff (by omega), hsa, off, hq] at hw
    omega
  · have hN := g.hN
    rw [Sym.inRange_iff (by rw [ha]; omega), ha, off, hq] at hw
    omega

theorem weights_ts [Labels] {a : NativeRustcVm.Region} {s s' : TState} {c : KeccakClaimW}
    {d d' : DataMem} (hpre : VerifyLayerPre a s c m)
    (h : SameOutside d d' (wPhase m)) (hk : Kept d d')
    (ht : TStateAt d (tA m) a s') : TStateAt d' (tA m) a s' := by
  have g := geo_of hpre
  refine ht.frame hk (fun p hw ↦ ?_) h
  have htn := g.ht
  have hs := g.hs
  have htstk := g.hts
  have hts := g.htsc
  have hn := g.hN
  have htop := g.top
  have hbase := g.fbN
  have ha : (off (wBase m) 136).toNat = (rspOf m).toNat - 3920 + 136 := g.fa (by native_decide)
  have hsa : (wScratch m).toNat = (sA m).toNat + 76800 := g.sa (by native_decide)
  have hl := g.lN
  have hsb := g.sbN
  have hstack : (stackBelow m verifyLayerStack).toNat + verifyLayerStack ≤ 2 ^ 64 := by
    rw [hsb, stack_eq]
    omega
  rcases hw with (hw | hw) | hw
  · unfold wLocal at hw
    rw [hbase, hsb] at hw
    refine ⟨fun hp ↦ ?_, chg_not_ro hpre (r := a) (by simp) (Or.inl ?_)⟩
    · change InRange (tA m) 728 p at hp
      rw [Sym.inRange_iff htn] at hp
      omega
    · rw [Sym.inRange_iff hstack, hsb, stack_eq]
      omega
  · rw [Sym.inRange_iff (by omega), hsa] at hw
    refine ⟨fun hp ↦ ?_, chg_not_ro hpre (r := a) (by simp) (Or.inr (Or.inr (Or.inr ?_)))⟩
    · change InRange (tA m) 728 p at hp
      rw [Sym.inRange_iff htn] at hp
      omega
    · change InRange (lA m) 124416 p
      rw [Sym.inRange_iff (by omega), hl]
      omega
  · rw [Sym.inRange_iff (by rw [ha]; omega), ha] at hw
    refine ⟨fun hp ↦ ?_, chg_not_ro hpre (r := a) (by simp) (Or.inl ?_)⟩
    · change InRange (tA m) 728 p at hp
      rw [Sym.inRange_iff htn] at hp
      omega
    · rw [Sym.inRange_iff hstack, hsb, stack_eq]
      omega

theorem wLocal_frame (g : Geo m) {d d' : DataMem} (h : SameOutside d d' (wLocal m))
    {o n : Nat} (hlo : 112 ≤ o) (hhi : o + n ≤ 3928) : FrSame m d d' o n := by
  intro i hi
  apply h
  intro hq
  have hs := g.fa (o := o + i) (by omega)
  have hb := g.fbN
  unfold wLocal at hq
  rw [off, hs, hb] at hq
  omega

theorem wLocal_scratch (g : Geo m) {o : Nat} (ho : o < 167400) : ¬wLocal m (off (sA m) o) := by
  have ha := g.sa ho
  have hb := g.fbN
  have hs := g.hss
  have hN := g.hN
  unfold wLocal
  rw [off, ha, g.sbN, hb]
  omega

theorem WRun.localStep (g : Geo m) {d d' : MachineData} {before : DataMem} {lp : Array EW}
    {b : EW} {n : Nat} (h : WRun m before lp b n d) (hb : Body m (wWeights m) 8 d')
    (hs : SameOutside d.dmem d'.dmem (wLocal m)) (hk : Kept d.dmem d'.dmem)
    (h64 : FrSame m d.dmem d'.dmem 64 8)
    (hn : n ≤ 1600) : WRun m before lp b n d' := by
  refine ⟨hb, fun q hq ↦ hk _ (h.mapped _ hq),
    fun q hq ↦ (hs _ (fun h ↦ hq (.inl (.inl h)))).trans (h.kept q hq),
    (wLocal_frame g hs (o := 136) (n := 8) (by native_decide) (by native_decide)).word h.base (by native_decide),
    h64.word h.zptr (by native_decide), ?_⟩
  intro i hi
  apply NativeRustcVm.BytesAt.of_sameOutside (h.filled i hi) hs
  intro j hj
  rw [NativeRustcVm.length_ewBytes] at hj
  change ¬wLocal m (sA m + BitVec.ofNat 64 76800 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j)
  rw [NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
  exact wLocal_scratch g (by omega)

theorem WRun.beta (g : Geo m) {d : MachineData} {before : DataMem} {lp : Array EW}
    {b : EW} {n : Nat} (h : WRun m before lp b n d) (hIn : WInputs m lp b before) :
    EWAt d.dmem (off (wBase m) 552) b :=
  (wPhase_frame g h.kept (by native_decide) (show 552 + 24 ≤ 3928 by native_decide) (.inr (by native_decide))).bytes
    hIn.beta (by rw [NativeRustcVm.length_ewBytes])

theorem WRun.lane (g : Geo m) {d : MachineData} {before : DataMem} {lp : Array EW}
    {b : EW} {n : Nat} (h : WRun m before lp b n d) (hIn : WInputs m lp b before) {i : Nat}
    (hi : i < 32) : EWAt d.dmem (off (wBase m) (laneSlot i)) ((laneEq lp).getD i 0) := by
  have hl := laneEq_size hIn.size
  have hrep := (wPhase_frame g h.kept (by native_decide) (show 576 + 768 ≤ 3928 by native_decide) (.inr (by native_decide))).ews
    hIn.lane (by rw [Array.length_toList, hl])
  have he := hrep.getElem (i := i) (by simpa only [Array.length_toList, hl] using hi)
  have hi' : i < (laneEq lp).size := hl ▸ hi
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi', Option.getD_some]
  rw [Array.getElem_toList] at he
  simpa only [off, NativeRustcVm.addr_add_add, laneSlot] using he

theorem WRun.slice (g : Geo m) {d : MachineData} {before : DataMem} {lp : Array EW}
    {b : EW} {n : Nat} (h : WRun m before lp b n d) (hIn : WInputs m lp b before) {z : Nat}
    (hz : z < 64) : EWAt d.dmem (off (zScratch m) (24 * z)) ((sliceEq lp).getD z 0) := by
  have hl := sliceEq_size hIn.size
  have he := hIn.slice.getElem (i := z) (by simpa only [Array.length_toList, hl] using hz)
  have hz' : z < (sliceEq lp).size := hl ▸ hz
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hz', Option.getD_some]
  rw [Array.getElem_toList] at he
  apply NativeRustcVm.BytesAt.of_sameOutside he h.kept
  intro j hj hq
  rw [NativeRustcVm.length_ewBytes] at hj
  have hg := g.hs
  have hs := g.hss
  have hb := g.fbN
  have hqN : (off (zScratch m) (24 * z) + BitVec.ofNat 64 j).toNat =
      (sA m).toNat + (161280 + 24 * z + j) := by
    rw [off, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add, g.sa (by omega)]
    omega
  have hwa : (wScratch m).toNat = (sA m).toNat + 76800 := g.sa (by native_decide)
  have hf : (off (wBase m) 136).toNat = (rspOf m).toNat - 3920 + 136 := g.fa (by native_decide)
  have hN := g.hN
  have htop := g.top
  rcases hq with (hq | hq) | hq
  · unfold wLocal at hq
    rw [g.sbN, hb, hqN] at hq
    omega
  · rw [Sym.inRange_iff (by omega), hwa, hqN] at hq
    omega
  · rw [Sym.inRange_iff (by rw [hf]; omega), hf, hqN] at hq
    omega

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
