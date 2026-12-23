module

public import NativeRustcVmArm.KeccakGkr.VerifyLayer.Challenge
public import Bridge.NativeRustcVmArm.Code.Vm.LinearTranspose.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmArm.Code.Vm.BufEW30Extend.Names
public import NativeRustcVmArm.Field.EWMem
public import NativeRustcVm.KeccakGkr.Transpose
public import NativeRustcVm.Layout.RepLemmas
public import NativeRustcVmArm.KeccakGkr.Common

/-! The inlined lane/slice weight construction and the final GKR claim. -/
namespace NativeRustcVmArm.KeccakGkr.VerifyLayer

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVmArm.Vm.VerifyLayer
open NativeVm.Model
open NativeRustcVm.Transcript (TStateAt tstateBytes)
open NativeRustcVm (Region EWAt EWsAt WordAt BufEWAt)
open LeanVM.Protocol.Verifier (keccakAlong keccakBits)
open NativeRustcVm.KeccakGkr (off weightsOff layerWeightsOff weightsBytes gOff columnsOff eqOff rowsOff)
open NativeRustcVm.KeccakGkr (claimBytes)

public section

/-- The state after the local equality check, ready to squeeze the batching challenge. -/
structure AtReduction (a : Region) (m0 m : MachineData) (s' : TState) (ch : EW)
    (point localPoint t : Array EW) : Prop where
  body : Body m0 m
  ts : TStateAt m.dmem (tA m0) a s'
  tr : WordAt m.dmem (loc m0 56) m0.regs.X0
  t0c0 : m.regs.X20 = (t.getD 0 0).c0
  t0c1 : m.regs.X23 = (t.getD 0 0).c1
  t0c2 : m.regs.X19 = (t.getD 0 0).c2
  t1c0 : m.regs.X24 = (t.getD 1 0).c0
  t1c1 : m.regs.X27 = (t.getD 1 0).c1
  t1c2 : m.regs.X25 = (t.getD 1 0).c2
  t2At : EWAt m.dmem (loc m0 2800) (t.getD 2 0)
  scratch : WordAt m.dmem (loc m0 72) m0.regs.X4
  weights : WordAt m.dmem (loc m0 80) (UInt64.ofBitVec (off (sA m0) weightsOff))
  claim : WordAt m.dmem (loc m0 88) m0.regs.X3
  muDest : WordAt m.dmem (loc m0 48) (UInt64.ofBitVec (off (cA m0) 24))
  muAt : BufEWAt m.dmem (loc m0 1352) 16 (keccakInstanceWeights ch).toList
  pointAt : EWsAt m.dmem (loc m0 1744) point.toList
  pointSize : point.size ≤ 30
  lenAt : WordAt m.dmem (loc m0 96) point.size.toUInt64
  laneAt : EWsAt m.dmem (loc m0 2824) (laneEq localPoint).toList
  sliceAt : EWsAt m.dmem (off (sA m0) eqOff) (sliceEq localPoint).toList
  laneSize : (laneEq localPoint).size = 32
  sliceSize : (sliceEq localPoint).size = 64
  x26 : m.regs.X26.toBitVec = off (sA m0) eqOff
  x28 : m.regs.X28.toBitVec = sA m0

private abbrev scr (m : MachineData) : Region :=
  ⟨sA m, NativeRustcVm.KeccakGkr.scratchBytes⟩
private abbrev clm (m : MachineData) : Region :=
  ⟨cA m, NativeRustcVm.KeccakGkr.claimBytes⟩
private abbrev trn (m : MachineData) : Region := ⟨tA m, tstateBytes⟩
private abbrev sub (r : Region) (o n : Nat) : Region := ⟨off r.addr o, n⟩
private abbrev frame (m : MachineData) : Region := ⟨base m frameBytes, frameBytes⟩

variable {a : Region} {s sj : TState} {c : KeccakClaimW} {m0 m m' : MachineData}
variable {ch beta : EW} {point localPoint t : Array EW}

private theorem sub_ok {d : DataMem} {r : Region} (h : r.Ok d) {o n : Nat} (hn : o + n ≤ r.size) :
    (sub r o n).Ok d :=
  ⟨NativeRustcVm.Mapped.sub h.1 hn, NativeRustcVm.NoWrap.sub h.2 hn⟩

private theorem sub_apart {r q : Region} {o n : Nat} (h : Apart r.addr r.size q.addr q.size)
    (hw : NoWrap r.addr r.size) (hn : o + n ≤ r.size) (hp : 0 < n) :
    Apart (sub r o n).addr n q.addr q.size := by
  have hw' : r.addr.toNat + r.size ≤ 2 ^ 64 := hw
  change _ ∨ _ at h
  change (r.addr + BitVec.ofNat 64 o).toNat + n ≤ q.addr.toNat ∨
    q.addr.toNat + q.size ≤ (r.addr + BitVec.ofNat 64 o).toNat
  rw [NativeRustcVm.toNat_add_ofNat (by omega)]
  omega

private theorem apart_subs {r : Region} (hw : NoWrap r.addr r.size) {o n p l : Nat}
    (hn : o + n ≤ r.size) (hl : p + l ≤ r.size) (ho : 0 < n) (hp : 0 < l)
    (h : o + n ≤ p ∨ p + l ≤ o) : Apart (sub r o n).addr n (sub r p l).addr l := by
  have hw' : r.addr.toNat + r.size ≤ 2 ^ 64 := hw
  change (r.addr + BitVec.ofNat 64 o).toNat + n ≤ (r.addr + BitVec.ofNat 64 p).toNat ∨
    (r.addr + BitVec.ofNat 64 p).toNat + l ≤ (r.addr + BitVec.ofNat 64 o).toNat
  rw [NativeRustcVm.toNat_add_ofNat (by omega), NativeRustcVm.toNat_add_ofNat (by omega)]
  omega

private theorem stay {d d' : DataMem} {r : Region} {bs : List UInt8}
    (hb : NativeRustcVm.BytesAt d r.addr bs) (hn : bs.length ≤ r.size) (hw : NoWrap r.addr r.size)
    {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (h : ∀ q, R q → ¬ InRange r.addr r.size q) : NativeRustcVm.BytesAt d' r.addr bs := by
  refine hb.of_sameOutside hs fun i hi hq ↦ h _ hq ?_
  exact NativeRustcVm.inRange_add (hi.trans_le hn) (by unfold NoWrap at hw; omega)

private theorem stack_sub [Labels] (h : VerifyLayerPre a s c m0) (hb : Body m0 m)
    {N o n : Nat} (hs : frameBytes + N ≤ verifyLayerStack) {r : Region} (hr : r ∈ writable m0)
    (hn : o + n ≤ r.size) (hp : 0 < n) : OffStack m (sub r o n).addr n N :=
  Bus.Fr.offStack hb h.1 (sub_apart (q := stackRegion m0 verifyLayerStack) (ws_stack h hr) (ws_ok h hr).2 hn hp) hs

private theorem frame_disjoint [Labels] (h : VerifyLayerPre a s c m0) {r : Region}
    (hr : r ∈ writable m0) : Apart r.addr r.size (frame m0).addr frameBytes := by
  change Apart r.addr r.size (base m0 frameBytes) frameBytes
  rw [← base_add bounds_frame h.1.2.1]
  exact (sub_apart (r := stackRegion m0 verifyLayerStack) (q := r) (ws_stack h hr).symm
    (Bus.stack_noWrap h.1) (show verifyLayerStack - frameBytes + frameBytes ≤ verifyLayerStack by native_decide)
    (show 0 < frameBytes by native_decide)).symm

private theorem stack_callee [Labels] (h : VerifyLayerPre a s c m0) (hb : Body m0 m)
    {N : Nat} (hn : frameBytes + N ≤ verifyLayerStack) {q : BitVec 64}
    (hq : InRange (stackBelow m N) N q) : InRange (base m0 verifyLayerStack) verifyLayerStack q := by
  have hN := hn.trans h.1.2.1
  rw [stackBelow_eq hb.sp hN, ← base_add hn h.1.2.1] at hq
  exact range_sub (Bus.stack_noWrap h.1) (show verifyLayerStack - (frameBytes + N) + N ≤ verifyLayerStack by omega) hq

private theorem retain_ts [Labels] (h : VerifyLayerPre a s c m0) (ht : TStateAt m.dmem (tA m0) a sj)
    (hk : Kept m.dmem m'.dmem) {R : BitVec 64 → Prop} (hm : SameOutside m.dmem m'.dmem R)
    (ho : ∀ q, R q → InRange (base m0 verifyLayerStack) verifyLayerStack q ∨
      InRange (sA m0) (scr m0).size q ∨ InRange (cA m0) (clm m0).size q) :
    TStateAt m'.dmem (tA m0) a sj := by
  have ht0 := ws_ok h (w := trn m0) (by simp)
  have ha := ro_ok h (r := a) (by simp)
  refine ht.frame hk (fun q hq ↦ ?_) hm
  rcases ho q hq with hq | hq | hq
  · exact ⟨fun hh ↦ NativeRustcVm.Apart.not_inRange (ws_stack h (w := trn m0) (by simp))
      ht0.2 (Bus.stack_noWrap h.1) hh hq, fun hh ↦ NativeRustcVm.Apart.not_inRange (ro_stack h (r := a) (by simp))
      ha.2 (Bus.stack_noWrap h.1) hh hq⟩
  · have hs := ws_ok h (w := scr m0) (by simp)
    exact ⟨fun hh ↦ NativeRustcVm.Apart.not_inRange
      (Areas.apart_ws (pre_areas h) (i := 0) (j := 2) (by simp) (by simp) (by native_decide))
      ht0.2 hs.2 hh hq, fun hh ↦ NativeRustcVm.Apart.not_inRange
      (ws_ro h (w := scr m0) (r := a) (by simp) (by simp)) hs.2 ha.2 hq hh⟩
  · have hc := ws_ok h (w := clm m0) (by simp)
    exact ⟨fun hh ↦ NativeRustcVm.Apart.not_inRange
      (Areas.apart_ws (pre_areas h) (i := 0) (j := 1) (by simp) (by simp) (by native_decide))
      ht0.2 hc.2 hh hq, fun hh ↦ NativeRustcVm.Apart.not_inRange
      (ws_ro h (w := clm m0) (r := a) (by simp) (by simp)) hc.2 ha.2 hq hh⟩

private theorem keep_local_range [Labels] (h : VerifyLayerPre a s c m0) (hb : Body m0 m)
    {N o n : Nat} (hn : frameBytes + N ≤ verifyLayerStack) (hle : o + n ≤ frameBytes)
    {X : BitVec 64 → Prop} (hx : ∀ i < n, ¬X (loc m0 (o + i)))
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m N) N q ∨ X q)) :
    NativeRustcVm.Layout.Same m.dmem m'.dmem (loc m0 o) n := by
  intro i hi
  rw [NativeRustcVm.addr_add_add]
  refine hs _ ?_
  rintro (hh | hh)
  · have hq : InRange (base m0 frameBytes) frameBytes (loc m0 (o + i)) :=
      NativeRustcVm.inRange_add (by omega) (by native_decide)
    have hn' := hn.trans h.1.2.1
    rw [stackBelow_eq hb.sp hn'] at hh
    have hna : NoWrap (base m0 frameBytes) frameBytes := (ctx h).noWrap_fr
    have hnb : NoWrap (base m0 (frameBytes + N)) N := NativeRustcVm.NoWrap.mono (base_noWrap hn') (by omega)
    exact NativeRustcVm.Apart.not_inRange (Or.inr (by
      rw [base_toNat (by omega : frameBytes ≤ m0.regs.SP.toNat), base_toNat hn']; omega))
      hna hnb hq hh
  · exact hx _ hi hh

private theorem outside_loc [Labels] (h : VerifyLayerPre a s c m0)
    {o n p l i : Nat} (hn : o + n ≤ frameBytes) (hl : p + l ≤ frameBytes)
    (hp : 0 < l) (hi : i < n) (ha : o + n ≤ p ∨ p + l ≤ o) :
    ¬InRange (loc m0 p) l (loc m0 (o + i)) := by
  have hr := (ctx h).noWrap_fr
  have qab := apart_subs (r := frame m0) hr hn hl (by omega) hp ha
  change ¬InRange (loc m0 p) l (base m0 frameBytes + BitVec.ofNat 64 (o + i))
  rw [← NativeRustcVm.addr_add_add]
  exact Bus.not_inRange_of_apart qab (NativeRustcVm.NoWrap.sub hr hn) (NativeRustcVm.NoWrap.sub hr hl) hi

private theorem block_range [Labels] {S : SState} {o n : Nat}
    (hm : Match (Env.ofMachine m [(base m0 frameBytes, frameBytes)]) S m')
    (hwf : (Env.ofMachine m [(base m0 frameBytes, frameBytes)]).WF)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ o ≤ w.off ∧ w.off + w.n ≤ o + n)
    (hn : o + n ≤ frameBytes) :
    SameOutside m.dmem m'.dmem (InRange (loc m0 o) n) := by
  refine NativeRustcVm.SameOutside.mono (hm.sameOutside hwf) fun q hq ↦ ?_
  obtain ⟨w, hw', b, sz, hr, hq₁, hq₂⟩ := hq
  obtain ⟨hr', hlo, hhi⟩ := hw w hw'
  rw [hr'] at hr
  change some (base m0 frameBytes, frameBytes) = some (b, sz) at hr
  cases hr
  have hfn := hwf.noWrap 0 (base m0 frameBytes) frameBytes rfl
  have hrw : (loc m0 o).toNat = (base m0 frameBytes).toNat + o := by
    change (base m0 frameBytes + BitVec.ofNat 64 o).toNat = _
    rw [NativeRustcVm.toNat_add_ofNat (by omega)]
  rw [Sym.inRange_iff (show NoWrap (loc m0 o) n by unfold NoWrap; omega), hrw]
  omega

private def redWords (m0 : MachineData) (t point : Array EW) : List (Nat × UInt64) :=
  [(8, (t.getD 1 0).c1), (16, (t.getD 1 0).c2), (24, (t.getD 1 0).c0),
    (32, (t.getD 0 0).c1), (40, (t.getD 0 0).c0), (64, (t.getD 0 0).c2),
    (72, m0.regs.X4), (80, UInt64.ofBitVec (off (sA m0) weightsOff)), (88, m0.regs.X3),
    (96, point.size.toUInt64), (48, UInt64.ofBitVec (off (cA m0) 24))]

private structure Live (a : Region) (m0 : MachineData) (sj : TState) (ch beta : EW)
    (point localPoint t : Array EW) (d : DataMem) : Prop where
  ts : TStateAt d (tA m0) a sj
  fw : Bus.FrameWords d (base m0 frameBytes) (redWords m0 t point)
  mu : BufEWAt d (loc m0 1352) 16 (keccakInstanceWeights ch).toList
  pt : EWsAt d (loc m0 1744) point.toList
  t2At : EWAt d (loc m0 2800) (t.getD 2 0)
  betaAt : EWAt d (loc m0 3760) beta
  lane : EWsAt d (loc m0 2824) (laneEq localPoint).toList
  slice : EWsAt d (off (sA m0) eqOff) (sliceEq localPoint).toList

private theorem Live.keep {d d' : DataMem} (h : Live a m0 sj ch beta point localPoint t d)
    (ht : TStateAt d' (tA m0) a sj)
    (hf : ∀ o n, o + n ≤ 3592 → NativeRustcVm.Layout.Same d d' (loc m0 o) n)
    (hbeta : NativeRustcVm.Layout.Same d d' (loc m0 3760) 24)
    (hsl : EWsAt d' (off (sA m0) eqOff) (sliceEq localPoint).toList)
    (hn : point.size ≤ 30) (hl : (laneEq localPoint).size = 32) :
    Live a m0 sj ch beta point localPoint t d' := by
  refine ⟨ht, ?_, NativeRustcVm.Layout.BufEWAt.of_same h.mu (hf 1352 392 (by native_decide)) (by native_decide),
    ?_, NativeRustcVm.Layout.EWAt.of_same h.t2At (hf 2800 24 (by native_decide)) (by native_decide),
    NativeRustcVm.Layout.EWAt.of_same h.betaAt hbeta (by native_decide), ?_, hsl⟩
  · intro p hp
    have hh : p.1 + 8 ≤ 3592 := by
      simp only [redWords, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact NativeRustcVm.Layout.WordAt.of_same (h.fw p hp) (hf p.1 8 hh) (by native_decide)
  · exact NativeRustcVm.Layout.BytesAt.of_same h.pt (hf 1744 720 (by native_decide))
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; omega)
  · exact NativeRustcVm.Layout.BytesAt.of_same h.lane (hf 2824 768 (by native_decide))
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hl])

private theorem retain_slice [Labels] (h : VerifyLayerPre a s c m0)
    (hv : EWsAt m.dmem (off (sA m0) eqOff) (sliceEq localPoint).toList)
    (hl : (sliceEq localPoint).size = 64) {R : BitVec 64 → Prop}
    (hm : SameOutside m.dmem m'.dmem R)
    (hn : ∀ q, R q → InRange (base m0 verifyLayerStack) verifyLayerStack q ∨
      InRange (tA m0) tstateBytes q ∨ InRange (off (sA m0) layerWeightsOff) weightsBytes q) :
    EWsAt m'.dmem (off (sA m0) eqOff) (sliceEq localPoint).toList := by
  have ho := ws_ok h (w := scr m0) (by simp)
  have hb : eqOff + 1536 ≤ NativeRustcVm.KeccakGkr.scratchBytes := by native_decide
  have hd : layerWeightsOff + weightsBytes ≤ NativeRustcVm.KeccakGkr.scratchBytes := by native_decide
  have hs : NoWrap (off (sA m0) eqOff) 1536 := NativeRustcVm.NoWrap.sub ho.2 hb
  refine stay (r := sub (scr m0) eqOff 1536) hv
    (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hl]) hs hm fun q hq hq' ↦ ?_
  rcases hn q hq with hq | hq | hq
  · exact NativeRustcVm.Apart.not_inRange (ws_stack h (w := scr m0) (by simp)) ho.2 (Bus.stack_noWrap h.1)
      (range_sub ho.2 hb hq') hq
  · exact NativeRustcVm.Apart.not_inRange
      (Areas.apart_ws (pre_areas h) (i := 0) (j := 2) (by simp) (by simp) (by native_decide))
      (ws_ok h (w := trn m0) (by simp)).2 ho.2 hq
      (range_sub ho.2 hb hq')
  · exact NativeRustcVm.Apart.not_inRange (apart_subs (r := scr m0) ho.2 hd hb
      (by native_decide) (by native_decide) (.inl (by native_decide))) (NativeRustcVm.NoWrap.sub ho.2 hd) hs hq hq'

private theorem frame_to_stack [Labels] (h : VerifyLayerPre a s c m0) {o n : Nat}
    (hn : o + n ≤ frameBytes) {q : BitVec 64} (hq : InRange (loc m0 o) n q) :
    InRange (base m0 verifyLayerStack) verifyLayerStack q :=
  (ctx h).inRange_frame (range_sub (ctx h).noWrap_fr hn hq)

private theorem save_squeeze [Host] {k : Nat} (hp : Placed code k)
    (h : VerifyLayerPre a s c m0)
    (hsq : ∀ s, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre s) (SqueezePost s))
    (ha : AtReduction a m0 m sj ch point localPoint t) {R : MachineState → Prop}
    (cont : ∀ z, Body m0 z →
      Live a m0 (sqS sj).2 ch (sqS sj).1 point localPoint t z.dmem →
      z.regs.X26.toBitVec = off (sA m0) eqOff → z.regs.X28.toBitVec = sA m0 →
      Eventually (step1 Host.exe) R ⟨z, Host.addrOf (k + b61Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b60Offset)⟩ := by
  have hf := wf_fr h ha.body
  refine block h ha.body (blk hp b60_in_code (by simp [b60])) e60 rfl rfl (by native_decide)
    fun st hb hm hpc ↦ ?_
  have hsame := block_range hm hf (o := 8) (n := 64) (by native_decide) (by native_decide)
  have htr := keep_ts_local h ha.body (N := 0) (by decide : frameBytes + 0 ≤ verifyLayerStack)
    (by decide : 8 + 64 ≤ frameBytes) (hm.kept hf)
    (NativeRustcVm.SameOutside.mono hsame fun _ hh ↦ Or.inr hh) ha.ts
  have fkeep (o n : Nat) (hl : 72 ≤ o) (hh : o + n ≤ frameBytes) :
      NativeRustcVm.Layout.Same m.dmem st.data.dmem (loc m0 o) n := by
    refine NativeRustcVm.Layout.Same.of_sameOutside hsame fun i hi ↦ ?_
    rw [NativeRustcVm.addr_add_add]
    exact outside_loc h hh (show 8 + 64 ≤ frameBytes by native_decide) (by native_decide) hi (.inr hl)
  have fw : Bus.FrameWords st.data.dmem (base m0 frameBytes) (redWords m0 t point) := by
    intro p hp
    simp only [redWords, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hreg : m.regs.getXReg .X27 = _ := ha.t1c1
      simpa only [Sym.eval, Env.ofMachine_regs, UInt64.ofBitVec_toBitVec, hreg] using
        Bus.wordAt_write hm (r := 0) (o := 8) (v := .reg .X27) rfl (by native_decide) (by native_decide)
    · have hreg : m.regs.getXReg .X25 = _ := ha.t1c2
      simpa only [Sym.eval, Env.ofMachine_regs, UInt64.ofBitVec_toBitVec, hreg] using
        Bus.wordAt_write hm (r := 0) (o := 16) (v := .reg .X25) rfl (by native_decide) (by native_decide)
    · have hreg : m.regs.getXReg .X24 = _ := ha.t1c0
      simpa only [Sym.eval, Env.ofMachine_regs, UInt64.ofBitVec_toBitVec, hreg] using
        Bus.wordAt_write hm (r := 0) (o := 24) (v := .reg .X24) rfl (by native_decide) (by native_decide)
    · have hreg : m.regs.getXReg .X23 = _ := ha.t0c1
      simpa only [Sym.eval, Env.ofMachine_regs, UInt64.ofBitVec_toBitVec, hreg] using
        Bus.wordAt_write hm (r := 0) (o := 32) (v := .reg .X23) rfl (by native_decide) (by native_decide)
    · have hreg : m.regs.getXReg .X20 = _ := ha.t0c0
      simpa only [Sym.eval, Env.ofMachine_regs, UInt64.ofBitVec_toBitVec, hreg] using
        Bus.wordAt_write hm (r := 0) (o := 40) (v := .reg .X20) rfl (by native_decide) (by native_decide)
    · have hreg : m.regs.getXReg .X19 = _ := ha.t0c2
      simpa only [Sym.eval, Env.ofMachine_regs, UInt64.ofBitVec_toBitVec, hreg] using
        Bus.wordAt_write hm (r := 0) (o := 64) (v := .reg .X19) rfl (by native_decide) (by native_decide)
    · exact NativeRustcVm.Layout.WordAt.of_same ha.scratch (fkeep 72 8 (by native_decide) (by native_decide)) (by native_decide)
    · exact NativeRustcVm.Layout.WordAt.of_same ha.weights (fkeep 80 8 (by native_decide) (by native_decide)) (by native_decide)
    · exact NativeRustcVm.Layout.WordAt.of_same ha.claim (fkeep 88 8 (by native_decide) (by native_decide)) (by native_decide)
    · exact NativeRustcVm.Layout.WordAt.of_same ha.lenAt (fkeep 96 8 (by native_decide) (by native_decide)) (by native_decide)
    · exact Bus.wordAt_keep hm (r := 0) (o := 48) rfl (by native_decide) (by native_decide) ha.muDest
  have h0 : st.data.regs.X0.toBitVec = loc m0 3760 := by
    rw [show st.data.regs.X0.toBitVec = (Sym.ptr 0 3760).eval _ from hm.regs .X0 _ rfl]
    rfl
  have h1 : st.data.regs.X1.toBitVec = tA m0 :=
    (hm.regs .X1 _ rfl).trans (NativeRustcVmArm.Field.load_word ha.tr)
  have hnext : b60Offset + b60.length = b61Offset := by native_decide
  rw [Nat.add_assoc, hnext] at hpc
  refine squeeze_call h hb htr (hsq sj.sponge) (by native_decide) hpc h0 h1 fun z hz hbeta hts hcs hsc ↦ ?_
  have hsN : frameBytes + squeezeStack ≤ verifyLayerStack := by native_decide
  have hfb : 3592 ≤ frameBytes := by native_decide
  have hsb : NativeRustcVm.Transcript.spongeBytes ≤ tstateBytes := by native_decide
  have hka (o n : Nat) (hon : o + n ≤ 3592) :
      NativeRustcVm.Layout.Same st.data.dmem z.dmem (loc m0 o) n := by
    refine keep_local_range h hb hsN (by have := hon; omega) (X := fun q ↦
      InRange (loc m0 3760) 24 q ∨ InRange (tA m0) NativeRustcVm.Transcript.spongeBytes q) ?_ hsc
    intro i hi
    rintro (hh | hh)
    · exact outside_loc h (by omega) (show 3760 + 24 ≤ frameBytes by native_decide) (by native_decide) hi (.inl (by omega)) hh
    · have hq : InRange (base m0 frameBytes) frameBytes (loc m0 (o + i)) :=
        NativeRustcVm.inRange_add (by omega) (by native_decide)
      exact (Bus.Gkr.frame_not_tstate (ctx h) hq).1
        (NativeRustcVm.InRange.mono hh (NativeRustcVm.NoWrap.mono htr.footprint.1.2 hsb)
          htr.footprint.1.2 le_rfl (Nat.add_le_add_left (by decide : NativeRustcVm.Transcript.spongeBytes ≤ tstateBytes) _))
  have fw' : Bus.FrameWords z.dmem (base m0 frameBytes) (redWords m0 t point) := by
    intro p hp'
    have hh : p.1 + 8 ≤ 3592 := by
      simp only [redWords, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact NativeRustcVm.Layout.WordAt.of_same (fw p hp') (hka p.1 8 hh) (by native_decide)
  have hs₁ := retain_slice h ha.sliceAt ha.sliceSize hsame
    (fun _ q ↦ .inl (frame_to_stack h (show 8 + 64 ≤ frameBytes by native_decide) q))
  have hs₂ := retain_slice h hs₁ ha.sliceSize hsc fun q qq ↦ by
    rcases qq with qq | qq | qq
    · exact .inl (stack_callee h hb hsN qq)
    · exact .inl (frame_to_stack h (show 3760 + 24 ≤ frameBytes by native_decide) qq)
    · exact .inr (.inl (NativeRustcVm.InRange.mono qq
        (NativeRustcVm.NoWrap.mono htr.footprint.1.2 hsb) htr.footprint.1.2 le_rfl
        (Nat.add_le_add_left (by decide : NativeRustcVm.Transcript.spongeBytes ≤ tstateBytes) _)))
  refine cont z hz ⟨hts, fw', ?_, ?_, ?_, hbeta, ?_, hs₂⟩ ?_ ?_
  · exact NativeRustcVm.Layout.BufEWAt.of_same ha.muAt
      ((fkeep 1352 392 (by native_decide) (by native_decide)).trans (hka 1352 392 (by native_decide))) (by native_decide)
  · exact NativeRustcVm.Layout.BytesAt.of_same ha.pointAt
      ((fkeep 1744 720 (by native_decide) (by native_decide)).trans (hka 1744 720 (by native_decide)))
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; have := ha.pointSize; omega)
  · exact NativeRustcVm.Layout.EWAt.of_same ha.t2At
      ((fkeep 2800 24 (by native_decide) (by native_decide)).trans (hka 2800 24 (by native_decide))) (by native_decide)
  · exact NativeRustcVm.Layout.BytesAt.of_same ha.laneAt
      ((fkeep 2824 768 (by native_decide) (by native_decide)).trans (hka 2824 768 (by native_decide)))
      (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, ha.laneSize])
  · exact (congrArg UInt64.toBitVec (hcs .X26 rfl)).trans ((hm.regs .X26 _ rfl).trans ha.x26)
  · exact (congrArg UInt64.toBitVec (hcs .X28 rfl)).trans ((hm.regs .X28 _ rfl).trans ha.x28)

private abbrev wAddr (m : MachineData) := off (sA m) layerWeightsOff
private abbrev zAddr (m : MachineData) := off (sA m) eqOff
private abbrev colNear (l : Nat) : Nat := 5 * (l / 5) + (l % 5 + 4) % 5
private abbrev colFar (l : Nat) : Nat := 5 * (l / 5) + (l % 5 + 3) % 5

private def laneWeight (localPoint : Array EW) (beta : EW) (l : Nat) : EW :=
  let e := laneEq localPoint
  e.getD l 0 + beta * (e.getD (colNear l) 0 + beta * e.getD (colFar l) 0)

private def Written (m0 m : MachineData) (localPoint : Array EW) (beta : EW) (endIdx : Nat) : Prop :=
  ∀ i < endIdx, EWAt m.dmem (off (wAddr m0) (24 * i))
    (laneWeight localPoint beta (i / 64) * (sliceEq localPoint).getD (i % 64) 0)

private theorem chi_entry (p : Array EW) (b : EW) (i : Nat) (hi : i < 1600) :
    (layerWeights p b).getD i 0 = laneWeight p b (i / 64) * (sliceEq p).getD (i % 64) 0 := by
  have hl : i / 64 < 25 := by omega
  have hc : ∀ l : Fin 25, keccakAlong (64 * l) 4 / 64 = colNear l ∧
      keccakAlong (64 * l) 3 / 64 = colFar l := by native_decide
  simp [layerWeights, keccakChiWeights, laneWeight, Array.getD_eq_getD_getElem?, hi, hl,
    keccakBits, (hc ⟨_, hl⟩).1, (hc ⟨_, hl⟩).2]

private theorem weight_len (p : Array EW) (b : EW) : (layerWeights p b).size = 1600 := by
  simp [layerWeights, keccakChiWeights, LeanVM.Protocol.Verifier.keccakBits]

private theorem Written.weights (hw : Written m0 m localPoint beta 1600) :
    EWsAt m.dmem (wAddr m0) (layerWeights localPoint beta).toList := by
  rw [NativeRustcVm.ewsAt_iff]
  intro i hi
  have hlen : (layerWeights localPoint beta).toList.length = 1600 := by
    rw [Array.length_toList, weight_len]
  have hb : i < 1600 := hlen ▸ hi
  have hc := chi_entry localPoint beta i hb
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi), Option.getD_some] at hc
  simpa only [Array.getElem_toList, hc] using hw i hb

private theorem read_el {d : DataMem} {b : BitVec 64} {xs : Array EW}
    (hx : EWsAt d b xs.toList) {j : Nat} (hj : j < xs.size) :
    EWAt d (off b (24 * j)) (xs.getD j 0) := by
  rw [NativeRustcVm.ewsAt_iff] at hx
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
  have hw := hx j (show j < xs.toList.length by simpa using hj)
  rw [Array.getElem_toList] at hw
  exact hw

private structure Outer (m0 m : MachineData) (l : Nat) : Prop where
  x20 : m.regs.X20.toBitVec = off (wAddr m0) (1536 * l)
  x21 : m.regs.X21.toBitVec = BitVec.ofNat 64 l
  x22 : m.regs.X22.toBitVec = 24#64
  x26 : m.regs.X26.toBitVec = zAddr m0
  x29 : m.regs.X29.toBitVec = BitVec.ofNat 64 (1600 - 64 * l)

private structure Inner (m0 m : MachineData) (l j : Nat) (w : EW) : Prop where
  outer : Outer m0 m l
  x24 : m.regs.X24.toBitVec = BitVec.ofNat 64 (24 * j)
  x25 : m.regs.X25.toBitVec = off (zAddr m0) (24 * j)
  x27 : m.regs.X27 = w.c0
  x28 : m.regs.X28 = w.c1
  x19 : m.regs.X19 = w.c2

private theorem save_layer_start [Host] {k : Nat} (hp : Placed code k)
    (h : VerifyLayerPre a s c m0) (hb : Body m0 m)
    (hl : Live a m0 sj ch beta point localPoint t m.dmem)
    (h26 : m.regs.X26.toBitVec = zAddr m0) (h28 : m.regs.X28.toBitVec = sA m0)
    (hn : point.size ≤ 30) (hnl : (laneEq localPoint).size = 32) (hns : (sliceEq localPoint).size = 64)
    {R : MachineState → Prop}
    (cont : ∀ z, Body m0 z → Live a m0 sj ch beta point localPoint t z.dmem →
      WordAt z.dmem (loc m0 56) (UInt64.ofBitVec (wAddr m0)) →
      Outer m0 z 0 → Eventually (step1 Host.exe) R ⟨z, Host.addrOf (k + b62Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b61Offset)⟩ := by
  refine block h hb (blk hp b61_in_code (by simp [b61])) e61 rfl rfl (by native_decide) fun st hb' hm hpc ↦ ?_
  have hf := wf_fr h hb
  have hs := block_range hm hf (o := 56) (n := 8) (by native_decide) (by native_decide)
  have ht := retain_ts h hl.ts (hm.kept hf) hs fun _ hh ↦
    .inl (frame_to_stack h (show 56 + 8 ≤ frameBytes by native_decide) hh)
  have hz := retain_slice h hl.slice hns hs fun _ hh ↦
    .inl (frame_to_stack h (show 56 + 8 ≤ frameBytes by native_decide) hh)
  have hx : (Sym.bin .add .W64 (.reg .X28) (.lit 76800)).eval
      (Env.ofMachine m [(base m0 frameBytes, frameBytes)]) = wAddr m0 := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show (m.regs.getXReg .X28).toBitVec = _ from h28]
    rfl
  have h56 := Bus.wordAt_write hm (r := 0) (o := 56) (v := .bin .add .W64 (.reg .X28) (.lit 76800))
    rfl (by native_decide) (by native_decide)
  rw [hx] at h56
  have he (o n : Nat) (ho : o + n ≤ frameBytes) (ha : o + n ≤ 56 ∨ 64 ≤ o) :
      NativeRustcVm.Layout.Same m.dmem st.data.dmem (loc m0 o) n :=
    NativeRustcVm.Layout.Same.of_sameOutside hs fun i hi ↦ by
      rw [NativeRustcVm.addr_add_add]
      exact outside_loc h ho (show 56 + 8 ≤ frameBytes by native_decide) (by native_decide) hi ha
  have hLive : Live a m0 sj ch beta point localPoint t st.data.dmem := by
    refine ⟨ht, Bus.FrameWords.block hl.fw hm ?_, ?_, ?_, ?_, ?_, ?_, hz⟩
    · intro p hh
      simp only [redWords, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only <;> native_decide
    · exact NativeRustcVm.Layout.BufEWAt.of_same hl.mu (he 1352 392 (by native_decide) (.inr (by native_decide))) (by native_decide)
    · exact NativeRustcVm.Layout.BytesAt.of_same hl.pt (he 1744 720 (by native_decide) (.inr (by native_decide)))
        (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; omega)
    · exact NativeRustcVm.Layout.EWAt.of_same hl.t2At (he 2800 24 (by native_decide) (.inr (by native_decide))) (by native_decide)
    · exact NativeRustcVm.Layout.EWAt.of_same hl.betaAt (he 3760 24 (by native_decide) (.inr (by native_decide))) (by native_decide)
    · exact NativeRustcVm.Layout.BytesAt.of_same hl.lane (he 2824 768 (by native_decide) (.inr (by native_decide)))
        (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hnl])
  have ho : Outer m0 st.data 0 :=
    ⟨(hm.regs .X20 _ rfl).trans (hx.trans (by simp [off])),
      hm.regs .X21 _ rfl, hm.regs .X22 _ rfl, (hm.regs .X26 _ rfl).trans h26, hm.regs .X29 _ rfl⟩
  have hnext : b61Offset + b61.length = b62Offset := by native_decide
  simp only [PcOk, Nat.add_assoc, hnext] at hpc
  obtain ⟨z, pc⟩ := st
  change pc = Host.addrOf (k + b62Offset) at hpc
  subst pc
  exact cont z hb' hLive h56 ho

private theorem writeEW [Labels] {env : Env} {S : SState} (hm : Match env S m)
    {r o N : Nat} {b : BitVec 64} {x : EW} {v0 v1 v2 : Sym}
    (hb : env.regions[r]? = some (b, N)) (hn : o + 24 ≤ N)
    (h0 : ∀ i < 8, findWrite r (o + i) S.mem = some (v0, i))
    (h1 : ∀ i < 8, findWrite r (o + 8 + i) S.mem = some (v1, i))
    (h2 : ∀ i < 8, findWrite r (o + 16 + i) S.mem = some (v2, i))
    (e0 : v0.eval env = x.c0.toBitVec) (e1 : v1.eval env = x.c1.toBitVec)
    (e2 : v2.eval env = x.c2.toBitVec) : EWAt m.dmem (off b o) x := by
  have w0 := Bus.wordAt_write hm hb (by omega) h0
  have w1 := Bus.wordAt_write hm hb (by omega) h1
  have w2 := Bus.wordAt_write hm hb (by omega) h2
  rw [e0, UInt64.ofBitVec_toBitVec] at w0
  rw [e1, UInt64.ofBitVec_toBitVec] at w1
  rw [e2, UInt64.ofBitVec_toBitVec] at w2
  refine NativeRustcVm.ewAt_iff.mpr ⟨w0, ?_, ?_⟩
  · exact (NativeRustcVm.addr_add_add b o 8).symm ▸ w1
  · exact (NativeRustcVm.addr_add_add b o 16).symm ▸ w2

private theorem loadEW {m : MachineData} {rs : List (BitVec 64 × Nat)} {r o N : Nat} {b : BitVec 64}
    {x : EW} (hb : (Env.ofMachine m rs).regions[r]? = some (b, N))
    (hx : EWAt m.dmem (off b o) x) :
    (Env.ofMachine m rs).load r o 8 = x.c0.toBitVec ∧
      (Env.ofMachine m rs).load r (o + 8) 8 = x.c1.toBitVec ∧
      (Env.ofMachine m rs).load r (o + 16) 8 = x.c2.toBitVec := by
  have hh : (Env.ofMachine m rs).base r = b := by
    change rs[r]? = some (b, N) at hb
    simp [Env.base_ofMachine_eq, hb]
  refine ⟨NativeRustcVmArm.Field.load_word (env := Env.ofMachine m rs) (r := r) (o := o) ?_,
    NativeRustcVmArm.Field.load_word (env := Env.ofMachine m rs) (r := r) (o := o + 8) ?_,
    NativeRustcVmArm.Field.load_word (env := Env.ofMachine m rs) (r := r) (o := o + 16) ?_⟩
  · rw [hh]; exact hx.limb0
  · rw [hh, ← NativeRustcVm.addr_add_add]; exact hx.limb1
  · rw [hh, ← NativeRustcVm.addr_add_add]; exact hx.limb2

private theorem frame_word [Labels] {rs : List (BitVec 64 × Nat)} {S : SState} {r : XReg} {o : Nat} {v : UInt64}
    (hm : Match (Env.ofMachine m ((base m0 frameBytes, frameBytes) :: rs)) S m')
    (hr : S.reg r = some (.load 0 o 8)) (hw : WordAt m.dmem (loc m0 o) v) :
    (m'.regs.getXReg r).toBitVec = v.toBitVec :=
  (hm.regs r _ hr).trans (NativeRustcVmArm.Field.load_word hw)

private theorem mul_two_locals [Host] (h : VerifyLayerPre a s c m0) {st : MachineState}
    (hb : Body m0 st.data) {next : Int64}
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hpc : st.pc = Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel ∧ retOf st.data = next)
    {i j o : Nat} (hi : i + 24 ≤ frameBytes) (hj : j + 24 ≤ frameBytes) (ho : o + 24 ≤ localBytes)
    (h0 : st.data.regs.X0.toBitVec = loc m0 o) (h1 : st.data.regs.X1.toBitVec = loc m0 i)
    (h2 : st.data.regs.X2.toBitVec = loc m0 j) {x y : EW}
    (hx : EWAt st.data.dmem (loc m0 i) x) (hy : EWAt st.data.dmem (loc m0 j) y)
    {R : MachineState → Prop}
    (cont : ∀ z, Body m0 z → EWAt z.dmem (loc m0 o) (x * y) →
      (∀ r, calleeSaved r = true → z.regs.getXReg r = st.data.regs.getXReg r) →
      Kept st.data.dmem z.dmem →
      SameOutside st.data.dmem z.dmem (fun q ↦ InRange (stackBelow st.data ewMulStack) ewMulStack q ∨
        InRange (loc m0 o) 24 q) → Eventually (step1 Host.exe) R ⟨z, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hn : frameBytes + ewMulStack ≤ verifyLayerStack := by native_decide
  have a1 := Bus.local_ok h.1 hn hi hb.kept hb.sp
  have a2 := Bus.local_ok h.1 hn hj hb.kept hb.sp
  exact mul_call h hb hmul ho hpc h0 (h1.symm ▸ hx) (h2.symm ▸ hy)
    (h1.symm ▸ a1.1.2) (h1.symm ▸ a1.2) (h2.symm ▸ a2.1.2) (h2.symm ▸ a2.2) cont

private theorem Live.keep_tmp [Host] (h : VerifyLayerPre a s c m0) (hb : Body m0 m)
    (hl : Live a m0 sj ch beta point localPoint t m.dmem)
    (hp : point.size ≤ 30) (hnl : (laneEq localPoint).size = 32) (hns : (sliceEq localPoint).size = 64)
    {N o n : Nat} (hn : frameBytes + N ≤ verifyLayerStack) (hle : o + n ≤ frameBytes)
    (ho : 3592 ≤ o) (hn0 : 0 < n) (hbeta : 3784 ≤ o ∨ o + n ≤ 3760)
    (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m N) N q ∨ InRange (loc m0 o) n q)) :
    Live a m0 sj ch beta point localPoint t m'.dmem := by
  have hfn : 3592 ≤ frameBytes := by native_decide
  refine hl.keep (keep_ts_local h hb hn hle hk hs hl.ts) (fun i j hij ↦ ?_) ?_ ?_ hp hnl
  · exact keep_local_range h hb hn (hij.trans hfn)
      (fun z hz ↦ outside_loc h (hij.trans hfn) hle hn0 hz (.inl (hij.trans ho))) hs
  · exact keep_local_range h hb hn (by native_decide)
      (fun z hz ↦ outside_loc h (by native_decide) hle hn0 hz hbeta) hs
  · exact retain_slice h hl.slice hns hs fun _ hh ↦
      .inl (hh.elim (stack_callee h hb hn) (frame_to_stack h hle))

private theorem Written.keep_stack [Labels] {endIdx : Nat} (h : VerifyLayerPre a s c m0)
    (hw : Written m0 m localPoint beta endIdx) (hi : endIdx ≤ 1600)
    {R : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem R)
    (hr : ∀ q, R q → InRange (base m0 verifyLayerStack) verifyLayerStack q) :
    Written m0 m' localPoint beta endIdx := by
  intro i hii
  have hsc := ws_ok h (w := scr m0) (by simp)
  have hlim : layerWeightsOff + 24 * i + 24 ≤ NativeRustcVm.KeccakGkr.scratchBytes := by
    change 76800 + 24 * i + 24 ≤ 167400
    omega
  have he : off (wAddr m0) (24 * i) = off (sA m0) (layerWeightsOff + 24 * i) :=
    NativeRustcVm.addr_add_add ..
  rw [he]
  have hi' := hw i hii
  rw [he] at hi'
  refine stay (r := sub (scr m0) (layerWeightsOff + 24 * i) 24) hi'
    (by rw [NativeRustcVm.length_ewBytes]) (NativeRustcVm.NoWrap.sub hsc.2 hlim) hs fun q hq hq' ↦ ?_
  exact NativeRustcVm.Apart.not_inRange (ws_stack h (w := scr m0) (by simp)) hsc.2 (Bus.stack_noWrap h.1)
    (range_sub hsc.2 hlim hq') (hr q hq)

private structure LoopLive (a : Region) (m0 m : MachineData) (sj : TState) (ch beta : EW)
    (point localPoint t : Array EW) (n : Nat) : Prop where
  body : Body m0 m
  live : Live a m0 sj ch beta point localPoint t m.dmem
  w56 : WordAt m.dmem (loc m0 56) (UInt64.ofBitVec (wAddr m0))
  written : Written m0 m localPoint beta n

private theorem LoopLive.keep_tmp [Host] {i : Nat} (h : VerifyLayerPre a s c m0)
    (hl : LoopLive a m0 m sj ch beta point localPoint t i) (hb : Body m0 m')
    (hp : point.size ≤ 30) (hnl : (laneEq localPoint).size = 32) (hns : (sliceEq localPoint).size = 64)
    (hidx : i ≤ 1600) {N o n : Nat} (hn : frameBytes + N ≤ verifyLayerStack) (hle : o + n ≤ frameBytes)
    (ho : 3592 ≤ o) (hn0 : 0 < n) (hbeta : 3784 ≤ o ∨ o + n ≤ 3760)
    (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m N) N q ∨ InRange (loc m0 o) n q)) :
    LoopLive a m0 m' sj ch beta point localPoint t i :=
  ⟨hb, hl.live.keep_tmp h hl.body hp hnl hns hn hle ho hn0 hbeta hk hs,
    NativeRustcVm.Layout.WordAt.of_same hl.w56 (keep_local_range h hl.body hn (show 56 + 8 ≤ frameBytes by native_decide)
      (fun z hz ↦ outside_loc h (show 56 + 8 ≤ frameBytes by native_decide) hle hn0 hz (.inl (by omega))) hs) (by native_decide),
    hl.written.keep_stack h hidx hs fun _ hh ↦ hh.elim (stack_callee h hl.body hn) (frame_to_stack h hle)⟩

private theorem Outer.kept {l : Nat} (h : Outer m0 m l) (hr : ∀ r, calleeSaved r = true →
    m'.regs.getXReg r = m.regs.getXReg r) : Outer m0 m' l :=
  ⟨(congrArg UInt64.toBitVec (hr .X20 rfl)).trans h.x20, (congrArg UInt64.toBitVec (hr .X21 rfl)).trans h.x21,
    (congrArg UInt64.toBitVec (hr .X22 rfl)).trans h.x22, (congrArg UInt64.toBitVec (hr .X26 rfl)).trans h.x26,
    (congrArg UInt64.toBitVec (hr .X29 rfl)).trans h.x29⟩

private theorem Inner.kept {l j : Nat} {w : EW} (h : Inner m0 m l j w)
    (hr : ∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r) : Inner m0 m' l j w :=
  ⟨h.outer.kept hr, (congrArg UInt64.toBitVec (hr .X24 rfl)).trans h.x24,
    (congrArg UInt64.toBitVec (hr .X25 rfl)).trans h.x25, (hr .X27 rfl).trans h.x27,
    (hr .X28 rfl).trans h.x28, (hr .X19 rfl).trans h.x19⟩

private theorem sc_cell {i : Nat} (hi : i < 1600) :
    layerWeightsOff + 24 * i + 24 ≤ NativeRustcVm.KeccakGkr.scratchBytes := by
  change 76800 + 24 * i + 24 ≤ 167400
  omega

private theorem sc_cell_range [Labels] (h : VerifyLayerPre a s c m0) {i : Nat} (hi : i < 1600)
    {q : BitVec 64} (hq : InRange (off (wAddr m0) (24 * i)) 24 q) :
    InRange (wAddr m0) weightsBytes q :=
  range_sub (NativeRustcVm.NoWrap.sub (ws_ok h (w := scr m0) (by simp)).2
    (show layerWeightsOff + weightsBytes ≤ NativeRustcVm.KeccakGkr.scratchBytes by native_decide))
    (show 24 * i + 24 ≤ weightsBytes by change 24 * i + 24 ≤ 38400; omega) hq

private theorem sc_cell_out [Labels] (h : VerifyLayerPre a s c m0) {i : Nat} (hi : i < 1600)
    {q : BitVec 64} (hq : InRange (off (wAddr m0) (24 * i)) 24 q) : outs m0 q := by
  right; right
  have hw : weightsOff + (rowsOff - weightsOff) ≤ NativeRustcVm.KeccakGkr.scratchBytes := by native_decide
  have he : off (wAddr m0) (24 * i) = off (off (sA m0) weightsOff) (38400 + 24 * i) := by
    simp only [off, NativeRustcVm.addr_add_add]
    congr 2
    change 76800 + 24 * i = 38400 + (38400 + 24 * i)
    omega
  rw [he] at hq
  exact range_sub (NativeRustcVm.NoWrap.sub (ws_ok h (w := scr m0) (by simp)).2 hw)
    (show 38400 + 24 * i + 24 ≤ rowsOff - weightsOff by change _ ≤ 124416; omega) hq

private theorem LoopLive.store [Labels] {i : Nat} (h : VerifyLayerPre a s c m0)
    (hl : LoopLive a m0 m sj ch beta point localPoint t i) (hb : Body m0 m') (hi : i < 1600)
    (hp : point.size ≤ 30) (hnl : (laneEq localPoint).size = 32) (hns : (sliceEq localPoint).size = 64)
    (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (InRange (off (wAddr m0) (24 * i)) 24))
    (hw : EWAt m'.dmem (off (wAddr m0) (24 * i))
      (laneWeight localPoint beta (i / 64) * (sliceEq localPoint).getD (i % 64) 0)) :
    LoopLive a m0 m' sj ch beta point localPoint t (i + 1) := by
  have hsc := ws_ok h (w := scr m0) (by simp)
  have hlim : layerWeightsOff + weightsBytes ≤ NativeRustcVm.KeccakGkr.scratchBytes := by native_decide
  have hr q (hq : InRange (off (wAddr m0) (24 * i)) 24 q) : InRange (sA m0) (scr m0).size q :=
    range_sub hsc.2 hlim (sc_cell_range h hi hq)
  have ht := retain_ts h hl.live.ts hk hs fun q hq ↦ .inr (.inl (hr q hq))
  have hslice := retain_slice h hl.live.slice hns hs fun _ hq ↦ .inr (.inr (sc_cell_range h hi hq))
  have hloc (o n : Nat) (hn : o + n ≤ frameBytes) : NativeRustcVm.Layout.Same m.dmem m'.dmem (loc m0 o) n :=
    NativeRustcVm.Layout.Same.of_sameOutside hs fun j hj hj' ↦
      NativeRustcVm.Apart.not_inRange (frame_disjoint h (r := scr m0) (by simp)) hsc.2 (ctx h).noWrap_fr
        (hr _ hj') (by rw [NativeRustcVm.addr_add_add]; exact NativeRustcVm.inRange_add (by omega) (by native_decide))
  refine ⟨hb, hl.live.keep ht (fun o n hn ↦ hloc o n (hn.trans (by native_decide))) (hloc 3760 24 (by native_decide))
    hslice hp hnl, NativeRustcVm.Layout.WordAt.of_same hl.w56 (hloc 56 8 (by native_decide)) (by native_decide), ?_⟩
  intro j hj
  by_cases hj' : j = i
  · subst j; exact hw
  · have hjlt : j < i := by omega
    have hn' : NoWrap (wAddr m0) weightsBytes := NativeRustcVm.NoWrap.sub hsc.2 hlim
    have hjb : 24 * j + 24 ≤ weightsBytes := by change _ ≤ 38400; omega
    have hib : 24 * i + 24 ≤ weightsBytes := by change _ ≤ 38400; omega
    refine stay (r := sub ⟨wAddr m0, weightsBytes⟩ (24 * j) 24) (hl.written j hjlt)
      (by rw [NativeRustcVm.length_ewBytes]) (NativeRustcVm.NoWrap.sub hn' hjb) hs fun q hq hq' ↦ ?_
    exact NativeRustcVm.Apart.not_inRange (apart_subs (r := ⟨wAddr m0, weightsBytes⟩) hn' hjb hib
      (by native_decide) (by native_decide) (.inl (by omega))) (NativeRustcVm.NoWrap.sub hn' hjb)
      (NativeRustcVm.NoWrap.sub hn' hib) hq' hq

private theorem mem_region [Labels] {rs : List (BitVec 64 × Nat)} {S : SState} {r : Nat}
    {b : BitVec 64} {n : Nat} (hm : Match (Env.ofMachine m rs) S m')
    (hwf : (Env.ofMachine m rs).WF)
    (hr : (Env.ofMachine m rs).regions[r]? = some (b, n))
    (h : ∀ w ∈ S.mem, w.r = r ∧ w.off + w.n ≤ n) :
    SameOutside m.dmem m'.dmem (InRange b n) := by
  refine NativeRustcVm.SameOutside.mono (hm.sameOutside hwf) fun q hq ↦ ?_
  obtain ⟨w, hw, b', sz, hR, hq₁, hq₂⟩ := hq
  have ho := h w hw
  rw [ho.1, hr] at hR
  cases hR
  rw [Sym.inRange_iff (hwf.noWrap _ _ _ hr)]
  omega

private theorem block_cs [Labels] {S : SState} {rs : List (BitVec 64 × Nat)}
    (hm : Match (Env.ofMachine m rs) S m')
    (h : ∀ r, calleeSaved r = true → S.reg r = some (.reg r)) :
    ∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r :=
  fun r hr ↦ UInt64.toBitVec_inj.mp (hm.regs r _ (h r hr))

private theorem nat_bv_lt (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x == BitVec.ofNat 64 y) = decide (x = y) := by
  by_cases h : x = y
  · simp [h]
  · have hn : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun he ↦ h (by
      have hh := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hh
      exact hh)
    simp [hn, h]

private theorem inner_step [Host] {k l j : Nat} (hp : Placed code k)
    (h : VerifyLayerPre a s c m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hl : LoopLive a m0 m sj ch beta point localPoint t (64 * l + j))
    (hi : Inner m0 m l j (laneWeight localPoint beta l)) (hlb : l < 25) (hjb : j < 64)
    (hpt : point.size ≤ 30) (hnl : (laneEq localPoint).size = 32) (hns : (sliceEq localPoint).size = 64)
    {R : MachineState → Prop}
    (cont : ∀ z, LoopLive a m0 z sj ch beta point localPoint t (64 * l + (j + 1)) →
      Inner m0 z l (j + 1) (laneWeight localPoint beta l) →
      Eventually (step1 Host.exe) R ⟨z, if j + 1 < 64 then Host.addrOf (k + b65Offset)
        else Host.addrOf (k + b67Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b65Offset)⟩ := by
  let w := laneWeight localPoint beta l
  let p := 64 * l + j
  let ac := off (wAddr m0) (24 * p)
  let az := off (zAddr m0) (24 * j)
  have hidx : p < 1600 := by dsimp [p]; omega
  have hsN : frameBytes + ewMulStack ≤ verifyLayerStack := by native_decide
  have hsc := ws_ok h (w := scr m0) (by simp)
  refine block h hl.body (blk hp b65_in_code (by simp [b65])) e65 rfl rfl (by native_decide)
    fun st hb hm hpc ↦ ?_
  have hf := wf_fr h hl.body
  have ho : Inner m0 st.data l j w :=
    ⟨⟨(hm.regs .X20 _ rfl).trans hi.outer.x20, (hm.regs .X21 _ rfl).trans hi.outer.x21,
       (hm.regs .X22 _ rfl).trans hi.outer.x22, (hm.regs .X26 _ rfl).trans hi.outer.x26,
       (hm.regs .X29 _ rfl).trans hi.outer.x29⟩,
      (hm.regs .X24 _ rfl).trans hi.x24, (hm.regs .X25 _ rfl).trans hi.x25,
      (UInt64.toBitVec_inj.mp (hm.regs .X27 _ rfl)).trans hi.x27,
      (UInt64.toBitVec_inj.mp (hm.regs .X28 _ rfl)).trans hi.x28,
      (UInt64.toBitVec_inj.mp (hm.regs .X19 _ rfl)).trans hi.x19⟩
  have hsame := block_range hm hf (o := 3784) (n := 24) (by native_decide) (by native_decide)
  have hl' := hl.keep_tmp h hb hpt hnl hns hidx.le (N := 0) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (.inl (by native_decide)) (hm.kept hf)
    (NativeRustcVm.SameOutside.mono hsame fun _ hh ↦ .inr hh)
  have h0 : st.data.regs.X0.toBitVec = loc m0 3664 := by
    rw [show st.data.regs.X0.toBitVec = (Sym.ptr 0 3664).eval _ from hm.regs .X0 _ rfl]; rfl
  have h1 : st.data.regs.X1.toBitVec = loc m0 3784 := by
    rw [show st.data.regs.X1.toBitVec = (Sym.ptr 0 3784).eval _ from hm.regs .X1 _ rfl]; rfl
  have h2 : st.data.regs.X2.toBitVec = az := (hm.regs .X2 _ rfl).trans hi.x25
  have hx23 : st.data.regs.X23.toBitVec = ac := by
    rw [show st.data.regs.X23.toBitVec = (Sym.bin .add .W64 (.reg .X20) (.reg .X24)).eval _ from hm.regs .X23 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs]
    rw [show (m.regs.getXReg .X20).toBitVec = _ from hi.outer.x20,
      show (m.regs.getXReg .X24).toBitVec = _ from hi.x24]
    unfold ac off p
    rw [NativeRustcVm.addr_add_add]
    congr 2
    omega
  have hw : EWAt st.data.dmem (loc m0 3784) w := by
    refine writeEW hm (r := 0) (o := 3784) (v0 := .reg .X27) (v1 := .reg .X28) (v2 := .reg .X19)
      rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide) ?_ ?_ ?_
    · exact congrArg UInt64.toBitVec hi.x27
    · exact congrArg UInt64.toBitVec hi.x28
    · exact congrArg UInt64.toBitVec hi.x19
  have hy := read_el hl'.live.slice (by rw [hns]; exact hjb)
  have hzlim : eqOff + 24 * j + 24 ≤ NativeRustcVm.KeccakGkr.scratchBytes := by
    change 161280 + 24 * j + 24 ≤ 167400
    omega
  have hza : az = off (sA m0) (eqOff + 24 * j) := NativeRustcVm.addr_add_add ..
  have hzn : NoWrap az 24 := hza ▸ NativeRustcVm.NoWrap.sub hsc.2 hzlim
  have hzs : OffStack st.data az 24 ewMulStack :=
    hza ▸ stack_sub h hb hsN (r := scr m0) (by simp) hzlim (by native_decide)
  have hon := Bus.local_ok h.1 hsN (show 3784 + 24 ≤ frameBytes by native_decide) hb.kept hb.sp
  simp only [PcOk, Nat.add_assoc, b65_next] at hpc
  refine mul_call h hb hmul (by native_decide) hpc h0 (by rw [h1]; exact hw) (by rw [h2]; exact hy)
    (h1.symm ▸ hon.1.2) (h1.symm ▸ hon.2) (h2.symm ▸ hzn) (h2.symm ▸ hzs) fun z hz hx hg hk hs ↦ ?_
  have lh := hl'.keep_tmp h hz hpt hnl hns hidx.le hsN (by native_decide) (by native_decide) (by native_decide)
    (.inr (by native_decide)) hk hs
  have rI : Inner m0 z l j w := ho.kept hg
  have rz : z.regs.X23.toBitVec = ac := (congrArg UInt64.toBitVec (hg .X23 rfl)).trans hx23
  have ha : ac = off (sA m0) (layerWeightsOff + 24 * p) := NativeRustcVm.addr_add_add ..
  have haok : Readable m0 ac 24 := ha ▸ sub_ok hsc (sc_cell hidx)
  have haap : OffStack m0 ac 24 verifyLayerStack :=
    ha ▸ sub_apart (r := scr m0) (q := stackRegion m0 verifyLayerStack) (ws_stack h (by simp)) hsc.2
      (sc_cell hidx) (by native_decide)
  let env := Env.ofMachine z [(base m0 frameBytes, frameBytes), (ac, 24)]
  have wf : env.WF := Bus.wf_frame2 h.1 bounds_frame hz.kept haok haap
  have hmatch : Match env storeS z := by
    apply match_ofMachine (regions := [(base m0 frameBytes, frameBytes), (ac, 24)])
    · exact ⟨rfl, fun _ ↦ Bus.base_aligned h.1 bounds_frame (by native_decide), rfl, nofun, trivial⟩
    · simp [Sym.eval, Env.base_ofMachine_eq, hz.sp]
    · refine ⟨?_, trivial⟩
      show (z.regs.getXReg .X23).toBitVec = (Sym.ptr 1 0).eval env
      rw [show (z.regs.getXReg .X23).toBitVec = ac from rz]
      simp [Sym.eval, env, Env.base_ofMachine_eq]
    · trivial
    · trivial
    · trivial
  refine exec_at (blk hp b66_in_code (by simp [b66])) e66 wf rfl hmatch fun st2 hm2 pc ↦ ?_
  have hb2 : Body m0 st2.data := by
    refine Fr.ofBlockW hz hmatch hm2 wf rfl rfl (fun _ hh ↦ by cases hh) rfl bounds_frame h.1.2.1 slots_hi ?_
    intro w hw'
    have hh : w.r = 1 ∧ w.off + w.n ≤ 24 := (by decide : ∀ w : Write, w ∈
        [{ r := 1, off := 16, n := 8, v := .load 0 3680 8 },
         { r := 1, off := 8, n := 8, v := .load 0 3672 8 },
         { r := 1, off := 0, n := 8, v := .load 0 3664 8 }] → w.r = 1 ∧ w.off + w.n ≤ 24) _ hw'
    refine .inr ⟨by simp [hh.1], fun b n hr ↦ ?_⟩
    rw [hh.1] at hr
    change some (ac, 24) = some (b, n) at hr
    cases hr
    exact ⟨hh.2, fun i hq ↦ sc_cell_out h hidx (NativeRustcVm.inRange_add hq (by native_decide))⟩
  have hsame2 := mem_region hm2 wf (r := 1) (b := ac) (n := 24) rfl (by native_decide)
  have he := loadEW (rs := [(base m0 frameBytes, frameBytes), (ac, 24)]) (r := 0) (o := 3664)
    (N := frameBytes) rfl hx
  have hv := writeEW hm2 (r := 1) (o := 0) (b := ac) (N := 24)
    (v0 := .load 0 3664 8) (v1 := .load 0 3672 8) (v2 := .load 0 3680 8)
    rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide) he.1 he.2.1 he.2.2
  have hword : EWAt st2.data.dmem ac (laneWeight localPoint beta (p / 64) * (sliceEq localPoint).getD (p % 64) 0) := by
    have hdiv : p / 64 = l := by dsimp [p]; omega
    have hmod : p % 64 = j := by dsimp [p]; omega
    simpa only [hdiv, hmod, off, BitVec.add_zero] using hv
  have hl2 := lh.store h hb2 hidx hpt hnl hns (hm2.kept wf) hsame2 hword
  have n24 : st2.data.regs.X24.toBitVec = BitVec.ofNat 64 (24 * (j + 1)) := by
    rw [show st2.data.regs.X24.toBitVec = (Sym.bin .add .W64 (.reg .X24) (.lit 24)).eval env from hm2.regs .X24 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env]
    rw [show (z.regs.getXReg .X24).toBitVec = _ from rI.x24, ← BitVec.ofNat_add]
    congr 1
  have n25 : st2.data.regs.X25.toBitVec = off (zAddr m0) (24 * (j + 1)) := by
    rw [show st2.data.regs.X25.toBitVec = (Sym.bin .add .W64 (.reg .X25) (.lit 24)).eval env from hm2.regs .X25 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env]
    rw [show (z.regs.getXReg .X25).toBitVec = _ from rI.x25, off, NativeRustcVm.addr_add_add]
    congr 2
  have ho2 : Inner m0 st2.data l (j + 1) w :=
    ⟨⟨(hm2.regs .X20 _ rfl).trans rI.outer.x20, (hm2.regs .X21 _ rfl).trans rI.outer.x21,
       (hm2.regs .X22 _ rfl).trans rI.outer.x22, (hm2.regs .X26 _ rfl).trans rI.outer.x26,
       (hm2.regs .X29 _ rfl).trans rI.outer.x29⟩, n24, n25,
      (UInt64.toBitVec_inj.mp (hm2.regs .X27 _ rfl)).trans rI.x27,
      (UInt64.toBitVec_inj.mp (hm2.regs .X28 _ rfl)).trans rI.x28,
      (UInt64.toBitVec_inj.mp (hm2.regs .X19 _ rfl)).trans rI.x19⟩
  have hflag : SBool.eval env (.not (.cmp .eq .W64 (.bin .add .W64 (.reg .X24) (.lit 24)) (.lit 1536))) =
      decide (j + 1 < 64) := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env]
    rw [show (z.regs.getXReg .X24).toBitVec = _ from rI.x24, ← BitVec.ofNat_add,
      nat_bv_lt _ _ (by omega) (by native_decide)]
    by_cases hj : j + 1 < 64
    · simp [hj, show 24 * j + 24 ≠ 1536 by omega]
    · simp [hj, show 24 * j + 24 = 1536 by omega]
  have hlabel : Labels.label label_32 = Host.addrOf (k + b65Offset) := by
    rw [hp.label label_32_at]
    rfl
  simp only [PcOk, hflag, decide_eq_true_eq, hlabel, Nat.add_assoc, b66_next] at pc
  obtain ⟨z', q⟩ := st2
  change q = _ at pc
  subst q
  exact cont z' hl2 ho2

private structure Lanes (m : MachineData) (x y : EW) : Prop where
  x0 : m.regs.X19 = x.c0
  x1 : m.regs.X25 = x.c1
  x2 : m.regs.X23 = x.c2
  y0 : m.regs.X24 = y.c0
  y1 : m.regs.X27 = y.c1
  y2 : m.regs.X28 = y.c2

private theorem Lanes.kept {x y : EW} (h : Lanes m x y)
    (hg : ∀ r, calleeSaved r = true → m'.regs.getXReg r = m.regs.getXReg r) : Lanes m' x y :=
  ⟨(hg .X19 rfl).trans h.x0, (hg .X25 rfl).trans h.x1, (hg .X23 rfl).trans h.x2,
    (hg .X24 rfl).trans h.y0, (hg .X27 rfl).trans h.y1, (hg .X28 rfl).trans h.y2⟩

private theorem ewx0 (x y : EW) : (x + y).c0.toBitVec = x.c0.toBitVec ^^^ y.c0.toBitVec :=
  UInt64.toBitVec_xor _ _
private theorem ewx1 (x y : EW) : (x + y).c1.toBitVec = x.c1.toBitVec ^^^ y.c1.toBitVec :=
  UInt64.toBitVec_xor _ _
private theorem ewx2 (x y : EW) : (x + y).c2.toBitVec = x.c2.toBitVec ^^^ y.c2.toBitVec :=
  UInt64.toBitVec_xor _ _

set_option maxHeartbeats 400000 in

private theorem lane_horner [Host] {k l : Nat} (hp : Placed code k)
    (h : VerifyLayerPre a s c m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hl : LoopLive a m0 m sj ch beta point localPoint t (64 * l)) (ho : Outer m0 m l) (hlb : l < 25)
    (hpt : point.size ≤ 30) (hnl : (laneEq localPoint).size = 32) (hns : (sliceEq localPoint).size = 64)
    (hln : Lanes m ((laneEq localPoint).getD l 0) ((laneEq localPoint).getD (colNear l) 0))
    (hprod : EWAt m.dmem (loc m0 3784) (beta * (laneEq localPoint).getD (colFar l) 0))
    {R : MachineState → Prop}
    (cont : ∀ z, LoopLive a m0 z sj ch beta point localPoint t (64 * l) →
      Inner m0 z l 0 (laneWeight localPoint beta l) →
      Eventually (step1 Host.exe) R ⟨z, Host.addrOf (k + b65Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b63Offset)⟩ := by
  let e := laneEq localPoint
  let g := e.getD (colNear l) 0 + beta * e.getD (colFar l) 0
  have hidx : 64 * l ≤ 1600 := by omega
  have hsN : frameBytes + ewMulStack ≤ verifyLayerStack := by native_decide
  refine block h hl.body (blk hp b63_in_code (by simp [b63])) e63 rfl rfl (by native_decide)
    fun st hb hm hpc ↦ ?_
  have hf := wf_fr h hl.body
  have hsame := block_range hm hf (o := 3664) (n := 24) (by native_decide) (by native_decide)
  have hl₁ := hl.keep_tmp h hb hpt hnl hns hidx (N := 0) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (.inr (by native_decide)) (hm.kept hf)
    (NativeRustcVm.SameOutside.mono hsame fun _ hh ↦ .inr hh)
  have hg := block_cs hm (by intro r hr; cases r <;> first | rfl | cases hr)
  have h0 : st.data.regs.X0.toBitVec = loc m0 3784 := by
    rw [show st.data.regs.X0.toBitVec = (Sym.ptr 0 3784).eval _ from hm.regs .X0 _ rfl]; rfl
  have h1 : st.data.regs.X1.toBitVec = loc m0 3760 := by
    rw [show st.data.regs.X1.toBitVec = (Sym.ptr 0 3760).eval _ from hm.regs .X1 _ rfl]; rfl
  have h2 : st.data.regs.X2.toBitVec = loc m0 3664 := by
    rw [show st.data.regs.X2.toBitVec = (Sym.ptr 0 3664).eval _ from hm.regs .X2 _ rfl]; rfl
  have he := loadEW (rs := [(base m0 frameBytes, frameBytes)]) (r := 0) (o := 3784)
    (N := frameBytes) rfl hprod
  have hgAt : EWAt st.data.dmem (loc m0 3664) g := by
    refine writeEW hm (r := 0) (o := 3664)
      (v0 := .bin .eor .W64 (.load 0 3784 8) (.reg .X24))
      (v1 := .bin .eor .W64 (.load 0 3792 8) (.reg .X27))
      (v2 := .bin .eor .W64 (.load 0 3800 8) (.reg .X28))
      rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide) ?_ ?_ ?_
    · have hreg : m.regs.getXReg .X24 = _ := hln.y0
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, g, e, ewx0,
        he.1, hreg, BitVec.xor_comm]
    · have hreg : m.regs.getXReg .X27 = _ := hln.y1
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, g, e, ewx1,
        he.2.1, hreg, BitVec.xor_comm]
    · have hreg : m.regs.getXReg .X28 = _ := hln.y2
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, g, e, ewx2,
        he.2.2, hreg, BitVec.xor_comm]
  simp only [PcOk, Nat.add_assoc, b63_next] at hpc
  refine mul_two_locals h hb hmul hpc (by native_decide) (by native_decide) (by native_decide) h0 h1 h2 hl₁.live.betaAt hgAt
    fun z hz hpAt hcs hk hs ↦ ?_
  have hl₂ := hl₁.keep_tmp h hz hpt hnl hns hidx hsN (by native_decide) (by native_decide) (by native_decide)
    (.inl (by native_decide)) hk hs
  have ho₂ := (ho.kept hg).kept hcs
  have hl₂r := (hln.kept hg).kept hcs
  refine block h hz (blk hp b64_in_code (by simp [b64])) e64 rfl rfl (by native_decide)
    fun st2 hb2 hm2 pc ↦ ?_
  have hd := hm2.dmem_eq (wf_fr h hz) rfl
  have hword := loadEW (rs := [(base m0 frameBytes, frameBytes)]) (r := 0) (o := 3784)
    (N := frameBytes) rfl hpAt
  have hI : Inner m0 st2.data l 0 (laneWeight localPoint beta l) := by
    refine ⟨⟨(hm2.regs .X20 _ rfl).trans ho₂.x20, (hm2.regs .X21 _ rfl).trans ho₂.x21,
      (hm2.regs .X22 _ rfl).trans ho₂.x22, (hm2.regs .X26 _ rfl).trans ho₂.x26,
      (hm2.regs .X29 _ rfl).trans ho₂.x29⟩, hm2.regs .X24 _ rfl,
      (hm2.regs .X25 _ rfl).trans (ho₂.x26.trans (by simp [off])), ?_, ?_, ?_⟩
    · apply UInt64.toBitVec_inj.mp
      rw [show st2.data.regs.X27.toBitVec = (Sym.bin .eor .W64 (.load 0 3784 8) (.reg .X19)).eval _
        from hm2.regs .X27 _ rfl]
      have hr : z.regs.getXReg .X19 = _ := hl₂r.x0
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, hword.1, hr,
        laneWeight, ewx0, BitVec.xor_comm, g, e]
    · apply UInt64.toBitVec_inj.mp
      rw [show st2.data.regs.X28.toBitVec = (Sym.bin .eor .W64 (.load 0 3792 8) (.reg .X25)).eval _
        from hm2.regs .X28 _ rfl]
      have hr : z.regs.getXReg .X25 = _ := hl₂r.x1
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, hword.2.1, hr,
        laneWeight, ewx1, BitVec.xor_comm, g, e]
    · apply UInt64.toBitVec_inj.mp
      rw [show st2.data.regs.X19.toBitVec = (Sym.bin .eor .W64 (.load 0 3800 8) (.reg .X23)).eval _
        from hm2.regs .X19 _ rfl]
      have hr : z.regs.getXReg .X23 = _ := hl₂r.x2
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, hword.2.2, hr,
        laneWeight, ewx2, BitVec.xor_comm, g, e]
  simp only [PcOk, Nat.add_assoc, b64_next] at pc
  obtain ⟨z', q⟩ := st2
  change q = _ at pc
  subst q
  exact cont z' ⟨hb2, hd.symm ▸ hl₂.live, hd.symm ▸ hl₂.w56, fun i hi ↦ hd.symm ▸ hl₂.written i hi⟩ hI

private def div5S : Sym := .un (.ubfm 32 63) .W64 (.bin .mul .W64 (.reg .X21) (.lit 858993460))
private def rowS : Sym := .bin .add .W32 div5S (.un (.shift .LSL 2) .W32 div5S)
private def remS : Sym := .bin .sub .W32 (.reg .X21) rowS
private def prevS : Sym :=
  .ite (.cmp .eq .W32 (.reg .X21) rowS) (.lit 4) (.bin .sub .W64 remS (.lit 1))
private def nearS : Sym := .bin .add .W64
  (.bin .mul .W64 (.bin .sub .W64 (.reg .X21) remS) (.reg .X22))
  (.bin .add .W64 (.bin .mul .W64 prevS (.reg .X22)) (.ptr 0 2824))

private def rowV (x : BitVec 64) : BitVec 64 :=
  let q := UnOp.apply (.ubfm 32 63) .W64 (x * 858993460#64)
  BinOp.apply .add .W32 q (UnOp.apply (.shift .LSL 2) .W32 q)
private def remV (x : BitVec 64) : BitVec 64 := BinOp.apply .sub .W32 x (rowV x)
private def prevV (x : BitVec 64) : BitVec 64 :=
  if CmpOp.apply .eq .W32 x (rowV x) then 4#64 else remV x - 1#64
private def left2 (x : BitVec 64) : Bool := CmpOp.apply .ult .W32 (remV x) 2#64

/-- Check the fixed 25-lane address arithmetic of the multiply-high and conditional selects. -/
private theorem lane_bounds : ∀ l : Fin 25,
    let x := BitVec.ofNat 64 l
    (x - remV x) * 24#64 + prevV x * 24#64 = BitVec.ofNat 64 (24 * colNear l) ∧
      BitVec.ofNat 64 (24 * l) + (if left2 x then 72#64 else -48#64) = BitVec.ofNat 64 (24 * colFar l) ∧
      colNear l < 25 ∧ colFar l < 25 ∧ colNear l ≠ l := by native_decide

set_option maxRecDepth 1800 in
private theorem lane_begin [Host] {k l : Nat} (hp : Placed code k)
    (h : VerifyLayerPre a s c m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hl : LoopLive a m0 m sj ch beta point localPoint t (64 * l)) (ho : Outer m0 m l) (hlb : l < 25)
    (hpt : point.size ≤ 30) (hnl : (laneEq localPoint).size = 32) (hns : (sliceEq localPoint).size = 64)
    {R : MachineState → Prop}
    (cont : ∀ z, LoopLive a m0 z sj ch beta point localPoint t (64 * l) →
      Inner m0 z l 0 (laneWeight localPoint beta l) →
      Eventually (step1 Host.exe) R ⟨z, Host.addrOf (k + b65Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b62Offset)⟩ := by
  let curr := loc m0 (2824 + 24 * l)
  let near := loc m0 (2824 + 24 * colNear l)
  let far := loc m0 (2824 + 24 * colFar l)
  have hn : (BitVec.ofNat 64 l - remV (BitVec.ofNat 64 l)) * 24#64 +
        prevV (BitVec.ofNat 64 l) * 24#64 = BitVec.ofNat 64 (24 * colNear l) ∧
      BitVec.ofNat 64 (24 * l) + (if left2 (BitVec.ofNat 64 l) then 72#64 else -48#64) =
        BitVec.ofNat 64 (24 * colFar l) ∧ colNear l < 25 ∧ colFar l < 25 ∧ colNear l ≠ l :=
    lane_bounds ⟨l, hlb⟩
  have hidx : 64 * l ≤ 1600 := by omega
  have hN : frameBytes + ewMulStack ≤ verifyLayerStack := by native_decide
  have ha : (b62.take 19).IsInfixAt b62 0 := ⟨b62.drop 19, (List.take_append_drop 19 b62).symm⟩
  have ha' : (b62.take 19).IsInfixAt code b62Offset := ha.trans b62_in_code (by native_decide)
  refine block h hl.body (blk hp ha' (by native_decide)) e62a rfl rfl (by native_decide)
    fun st hb hm hpc ↦ ?_
  let env := Env.ofMachine m [(base m0 frameBytes, frameBytes)]
  have hd := hm.dmem_eq (wf_fr h hl.body) rfl
  have h21 : env.regs .X21 = BitVec.ofNat 64 l := ho.x21
  have h22 : env.regs .X22 = 24#64 := ho.x22
  have hfptr : (Sym.ptr 0 2824).eval env = loc m0 2824 := by
    simp only [Sym.eval, env, Env.base_ofMachine_eq, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    rfl
  have hrow : rowS.eval env = rowV (env.regs .X21) := by
    simp only [rowS, div5S, Sym.eval, rowV, BinOp.apply, low_W64, ext_W64]
  have hrem : remS.eval env = remV (env.regs .X21) := by
    simp only [remS, Sym.eval, remV, hrow]
  have hprev : prevS.eval env = prevV (env.regs .X21) := by
    simp only [prevS, Sym.eval, SBool.eval, hrow, hrem, prevV, BinOp.apply, low_W64, ext_W64]
  have h10 : st.data.regs.X10.toBitVec = curr := by
    rw [show st.data.regs.X10.toBitVec =
      (Sym.bin .add .W64 (.bin .mul .W64 (.reg .X21) (.reg .X22)) (.ptr 0 2824)).eval env from hm.regs .X10 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [h21, h22, ← BitVec.ofNat_mul]
    have he : env.base 0 + BitVec.ofInt 64 2824 = loc m0 2824 := hfptr
    rw [he, BitVec.add_comm]
    change (base m0 frameBytes + BitVec.ofNat 64 2824) + BitVec.ofNat 64 (l * 24) = _
    rw [NativeRustcVm.addr_add_add, Nat.mul_comm l 24]
  have h9 : st.data.regs.X9.toBitVec = near := by
    rw [show st.data.regs.X9.toBitVec = nearS.eval env from hm.regs .X9 _ rfl]
    have he : env.base 0 + BitVec.ofInt 64 2824 = loc m0 2824 := hfptr
    simp only [nearS, Sym.eval, BinOp.apply, low_W64, ext_W64, hrem, hprev]
    rw [← BitVec.add_assoc, h21, h22, hn.1, he, BitVec.add_comm]
    change (base m0 frameBytes + BitVec.ofNat 64 2824) + BitVec.ofNat 64 (24 * colNear l) = _
    rw [NativeRustcVm.addr_add_add]
  have h8 : st.data.regs.X8.toBitVec = 72#64 := hm.regs .X8 _ rfl
  have hcarry : (!st.data.status.c) = left2 (BitVec.ofNat 64 l) := by
    let cflag : SBool := .not (.cmp .ult .W32 remS (.lit 2))
    have hc : st.data.status.c = cflag.eval env := congrArg (fun f : StatusFlags ↦ f.c) (hm.flags _ rfl)
    rw [hc]
    simp only [cflag, SBool.eval, hrem, Bool.not_not, h21, left2, Sym.eval]
  have x0 : st.data.regs.X0.toBitVec = loc m0 3784 := by
    rw [show st.data.regs.X0.toBitVec = (Sym.ptr 0 3784).eval env from hm.regs .X0 _ rfl]; rfl
  have x1 : st.data.regs.X1.toBitVec = loc m0 3760 := by
    rw [show st.data.regs.X1.toBitVec = (Sym.ptr 0 3760).eval env from hm.regs .X1 _ rfl]; rfl
  have beg : st.pc = Host.addrOf (k + (b62Offset + 19)) := by
    simpa only [PcOk, Nat.add_assoc, show (b62.take 19).length = 19 from by native_decide] using hpc
  have hb' : (b62.drop 19).IsInfixAt b62 19 := ⟨[], by simp⟩
  have hb'' : (b62.drop 19).IsInfixAt code (b62Offset + 19) := hb'.trans b62_in_code (by native_decide)
  have hcur : 2824 + 24 * l + 24 ≤ frameBytes := by change _ ≤ 3904; omega
  have hnear : 2824 + 24 * colNear l + 24 ≤ frameBytes := by
    have hn' := hn.2.2.1
    change _ ≤ 3904; omega
  have hfar : 2824 + 24 * colFar l + 24 ≤ frameBytes := by
    have hn' := hn.2.2.2.1
    change _ ≤ 3904; omega
  have f0 := Bus.local_ok h.1 hN hcur hb.kept hb.sp
  have f1 := Bus.local_ok h.1 hN hnear hb.kept hb.sp
  let env' := Env.ofMachine st.data [(curr, 24), (near, 24)]
  have hwf : env'.WF := by
    refine Env.wf_of ⟨f0.1, f1.1, trivial⟩ ?_
    refine List.Pairwise.cons ?_ (List.pairwise_singleton _ _)
    simp only [List.mem_singleton, forall_eq]
    exact apart_subs (r := frame m0) (ctx h).noWrap_fr hcur hnear (by native_decide) (by native_decide) (by
      have ne := hn.2.2.2.2
      omega)
  have hmatch : Match env' laneS st.data := by
    refine match_ofMachine (regions := [(curr, 24), (near, 24)]) ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl ?_
      trivial trivial trivial
    refine ⟨?_, ?_, trivial⟩
    · show (st.data.regs.getXReg .X10).toBitVec = (Sym.ptr 0 0).eval env'
      rw [show (st.data.regs.getXReg .X10).toBitVec = curr from h10]
      simp [Sym.eval, Env.base_ofMachine_eq, env']
    · show (st.data.regs.getXReg .X9).toBitVec = (Sym.ptr 1 0).eval env'
      rw [show (st.data.regs.getXReg .X9).toBitVec = near from h9]
      simp [Sym.eval, Env.base_ofMachine_eq, env']
  refine exec_at (blk hp hb'' (by native_decide)) e62b hwf beg hmatch fun st' hm' hc ↦ ?_
  have hd' := hm'.dmem_eq hwf rfl
  have heq : st'.data.dmem = m.dmem := hd'.trans hd
  have hb2 : Body m0 st'.data :=
    hb.step (W := fun _ ↦ False) (Match.sp_eq hmatch hm' rfl) (fun _ q ↦ by cases q)
      (hm'.kept hwf) (fun q _ ↦ congrArg (fun d : DataMem ↦ d.get? q) hd') (fun _ q ↦ False.elim q)
      (fun _ _ _ _ q ↦ False.elim q)
  have hO : Outer m0 st'.data l :=
    ⟨(hm'.regs .X20 _ rfl).trans ((hm.regs .X20 _ rfl).trans ho.x20),
      (hm'.regs .X21 _ rfl).trans ((hm.regs .X21 _ rfl).trans ho.x21),
      (hm'.regs .X22 _ rfl).trans ((hm.regs .X22 _ rfl).trans ho.x22),
      (hm'.regs .X26 _ rfl).trans ((hm.regs .X26 _ rfl).trans ho.x26),
      (hm'.regs .X29 _ rfl).trans ((hm.regs .X29 _ rfl).trans ho.x29)⟩
  have r0 : st'.data.regs.X0.toBitVec = loc m0 3784 := (hm'.regs .X0 _ rfl).trans x0
  have r1 : st'.data.regs.X1.toBitVec = loc m0 3760 := (hm'.regs .X1 _ rfl).trans x1
  have r2 : st'.data.regs.X2.toBitVec = far := by
    rw [show st'.data.regs.X2.toBitVec =
      (Sym.bin .add .W64 (.ptr 0 0) (.ite (.not .flagC) (.reg .X8) (.lit 18446744073709551568))).eval env'
      from hm'.regs .X2 _ rfl]
    simp only [Sym.eval, SBool.eval, BinOp.apply, low_W64, ext_W64, Env.base_ofMachine_eq, Env.ofMachine_regs,
      env', List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    change (curr + 0#64) + (if !st.data.status.c then (st.data.regs.getXReg .X8).toBitVec else -48#64) = far
    rw [BitVec.add_zero, hcarry, show (st.data.regs.getXReg .X8).toBitVec = 72#64 from h8]
    change base m0 frameBytes + BitVec.ofNat 64 (2824 + 24 * l) +
      (if left2 (BitVec.ofNat 64 l) then 72#64 else -48#64) =
        base m0 frameBytes + BitVec.ofNat 64 (2824 + 24 * colFar l)
    rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc, hn.2.1]
  have laAt (i : Nat) (hi : i < 25) : EWAt st.data.dmem (loc m0 (2824 + 24 * i)) ((laneEq localPoint).getD i 0) := by
    rw [show st.data.dmem = m.dmem from hd]
    change EWAt m.dmem (base m0 frameBytes + BitVec.ofNat 64 (2824 + 24 * i)) _
    rw [← NativeRustcVm.addr_add_add]
    exact read_el hl.live.lane (by rw [hnl]; omega)
  have cEW := loadEW (rs := [(curr, 24), (near, 24)]) (r := 0) (o := 0) (N := 24) rfl
    (by simpa only [off, BitVec.add_zero] using laAt l hlb)
  have nEW := loadEW (rs := [(curr, 24), (near, 24)]) (r := 1) (o := 0) (N := 24) rfl
    (by simpa only [off, BitVec.add_zero] using laAt (colNear l) hn.2.2.1)
  have rn : Lanes st'.data ((laneEq localPoint).getD l 0) ((laneEq localPoint).getD (colNear l) 0) :=
    ⟨UInt64.toBitVec_inj.mp ((hm'.regs .X19 _ rfl).trans cEW.1),
     UInt64.toBitVec_inj.mp ((hm'.regs .X25 _ rfl).trans cEW.2.1),
     UInt64.toBitVec_inj.mp ((hm'.regs .X23 _ rfl).trans cEW.2.2),
     UInt64.toBitVec_inj.mp ((hm'.regs .X24 _ rfl).trans nEW.1),
     UInt64.toBitVec_inj.mp ((hm'.regs .X27 _ rfl).trans nEW.2.1),
     UInt64.toBitVec_inj.mp ((hm'.regs .X28 _ rfl).trans nEW.2.2)⟩
  have hl' : LoopLive a m0 st'.data sj ch beta point localPoint t (64 * l) :=
    ⟨hb2, heq.symm ▸ hl.live, heq.symm ▸ hl.w56, fun i hi ↦ heq.symm ▸ hl.written i hi⟩
  have hnext : b62Offset + 19 + (b62.drop 19).length = b63Offset := by native_decide
  simp only [PcOk, Nat.add_assoc, show b62Offset + (19 + (b62.drop 19).length) = b63Offset by
    rw [← Nat.add_assoc, hnext]] at hc
  refine mul_two_locals h hb2 hmul hc (by native_decide) hfar (by native_decide) r0 r1 r2 hl'.live.betaAt
    (by rw [show st'.data.dmem = st.data.dmem from hd']; exact laAt (colFar l) hn.2.2.2.1)
    fun z hz hpAt hcs hk hs ↦ ?_
  exact lane_horner hp h hmul (hl'.keep_tmp h hz hpt hnl hns hidx hN (by native_decide) (by native_decide) (by native_decide)
    (.inl (by native_decide)) hk hs) (hO.kept hcs) hlb hpt hnl hns (rn.kept hcs) hpAt cont

private theorem run_slices [Host] {k l : Nat} (hp : Placed code k)
    (h : VerifyLayerPre a s c m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hlb : l < 25) (hpt : point.size ≤ 30) (hnl : (laneEq localPoint).size = 32)
    (hns : (sliceEq localPoint).size = 64) {R : MachineState → Prop}
    (cont : ∀ z, LoopLive a m0 z sj ch beta point localPoint t (64 * (l + 1)) → Outer m0 z l →
      Eventually (step1 Host.exe) R ⟨z, Host.addrOf (k + b67Offset)⟩)
    (j : Nat) (hjb : j < 64) (m : MachineData)
    (hl : LoopLive a m0 m sj ch beta point localPoint t (64 * l + j))
    (hi : Inner m0 m l j (laneWeight localPoint beta l)) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b65Offset)⟩ := by
  refine inner_step hp h hmul hl hi hlb hjb hpt hnl hns fun z hh hre ↦ ?_
  by_cases hn : j + 1 < 64
  · rw [ite_eq_left hn]
    exact run_slices hp h hmul hlb hpt hnl hns cont (j + 1) hn z hh hre
  · rw [ite_eq_right hn]
    have he : 64 * l + (j + 1) = 64 * (l + 1) := by omega
    exact cont z (he ▸ hh) hre.outer
termination_by 64 - j
decreasing_by omega

private theorem inc_lane [Host] {k l : Nat} (hp : Placed code k)
    (h : VerifyLayerPre a s c m0) (hlb : l < 25)
    (hl : LoopLive a m0 m sj ch beta point localPoint t (64 * (l + 1))) (ho : Outer m0 m l)
    {R : MachineState → Prop}
    (cont : ∀ z, LoopLive a m0 z sj ch beta point localPoint t (64 * (l + 1)) → Outer m0 z (l + 1) →
      Eventually (step1 Host.exe) R ⟨z, if l + 1 < 25 then Host.addrOf (k + b62Offset)
        else Host.addrOf (k + b68Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b67Offset)⟩ := by
  refine block h hl.body (blk hp b67_in_code (by simp [b67])) e67 rfl rfl (by native_decide)
    fun st hb hm hpc ↦ ?_
  let env := Env.ofMachine m [(base m0 frameBytes, frameBytes)]
  have hd := hm.dmem_eq (wf_fr h hl.body) rfl
  have h20 : st.data.regs.X20.toBitVec = off (wAddr m0) (1536 * (l + 1)) := by
    rw [show st.data.regs.X20.toBitVec =
      (Sym.bin .add .W64 (.reg .X20) (.lit 1536)).eval env from hm.regs .X20 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, env, Env.ofMachine_regs]
    rw [show (m.regs.getXReg .X20).toBitVec = _ from ho.x20, off, NativeRustcVm.addr_add_add]
    rfl
  have h21 : st.data.regs.X21.toBitVec = BitVec.ofNat 64 (l + 1) := by
    rw [show st.data.regs.X21.toBitVec =
      (Sym.bin .add .W64 (.reg .X21) (.lit 1)).eval env from hm.regs .X21 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, env, Env.ofMachine_regs]
    rw [show (m.regs.getXReg .X21).toBitVec = _ from ho.x21, BitVec.ofNat_add]
  have h29 : st.data.regs.X29.toBitVec = BitVec.ofNat 64 (1600 - 64 * (l + 1)) := by
    rw [show st.data.regs.X29.toBitVec =
      (Sym.bin .sub .W64 (.reg .X29) (.lit 64)).eval env from hm.regs .X29 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, env, Env.ofMachine_regs]
    rw [show (m.regs.getXReg .X29).toBitVec = _ from ho.x29,
      show 1600 - 64 * l = (1600 - 64 * (l + 1)) + 64 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
  have htest : SBool.eval env (.not (.cmp .eq .W64 (.reg .X29) (.lit 64))) = decide (l + 1 < 25) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    rw [show env.regs .X29 = _ from ho.x29, nat_bv_lt _ _ (by omega) (by native_decide)]
    by_cases hj : l + 1 < 25
    · simp [hj, show 1600 - 64 * l ≠ 64 by omega]
    · simp [hj, show 1600 - 64 * l = 64 by omega]
  have hlab : Labels.label label_31 = Host.addrOf (k + b62Offset) := by rw [hp.label label_31_at]; rfl
  change PcOk env (.cond (.not (.cmp .eq .W64 (.reg .X29) (.lit 64))) label_31)
    (Host.addrOf (k + b67Offset + b67.length)) st at hpc
  simp only [PcOk, htest, decide_eq_true_eq, hlab, Nat.add_assoc, b67_next] at hpc
  obtain ⟨z, pc⟩ := st
  change pc = _ at hpc
  subst pc
  exact cont z ⟨hb, hd.symm ▸ hl.live, hd.symm ▸ hl.w56, fun i hi ↦ hd.symm ▸ hl.written i hi⟩
    ⟨h20, h21, (hm.regs .X22 _ rfl).trans ho.x22, (hm.regs .X26 _ rfl).trans ho.x26, h29⟩

private theorem run_lanes [Host] {k : Nat} (hp : Placed code k)
    (h : VerifyLayerPre a s c m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hpt : point.size ≤ 30) (hnl : (laneEq localPoint).size = 32) (hns : (sliceEq localPoint).size = 64)
    {R : MachineState → Prop}
    (cont : ∀ z, LoopLive a m0 z sj ch beta point localPoint t 1600 →
      Eventually (step1 Host.exe) R ⟨z, Host.addrOf (k + b68Offset)⟩)
    (l : Nat) (hlb : l < 25) (m : MachineData)
    (hl : LoopLive a m0 m sj ch beta point localPoint t (64 * l)) (ho : Outer m0 m l) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b62Offset)⟩ := by
  refine lane_begin hp h hmul hl ho hlb hpt hnl hns fun z hZ hI ↦ ?_
  refine run_slices hp h hmul hlb hpt hnl hns ?_ 0 (by native_decide) z hZ hI
  intro z' hz' ho'
  refine inc_lane hp h hlb hz' ho' fun z'' hz'' ho'' ↦ ?_
  by_cases hn : l + 1 < 25
  · rw [ite_eq_left hn]
    exact run_lanes hp h hmul hpt hnl hns cont (l + 1) hn z'' hz'' ho''
  · rw [ite_eq_right hn]
    exact cont z'' ((show 64 * (l + 1) = 1600 by omega) ▸ hz'')
termination_by 25 - l
decreasing_by omega

private abbrev running (m : MachineData) := off (sA m) weightsOff
private abbrev gt (m : MachineData) := sub (scr m) gOff weightsBytes
private abbrev ct (m : MachineData) := sub (scr m) columnsOff 7680
private abbrev wt (m : MachineData) := sub (scr m) weightsOff weightsBytes
private abbrev lt (m : MachineData) := sub (scr m) layerWeightsOff weightsBytes
private abbrev tsWrites (m : MachineData) : List Region := [gt m, ct m, wt m]

private theorem transpose_areas [Labels] (h : VerifyLayerPre a s c m0) (hb : Body m0 m) :
    Areas m linearTransposeStack (tsWrites m0) [lt m0, rhoRegion] := by
  have hN : frameBytes + linearTransposeStack ≤ verifyLayerStack := by native_decide
  have hs := ws_ok h (w := scr m0) (by simp)
  have hsg : gOff + weightsBytes ≤ NativeRustcVm.KeccakGkr.scratchBytes := by native_decide
  have hsc : columnsOff + 7680 ≤ NativeRustcVm.KeccakGkr.scratchBytes := by native_decide
  have hsw : weightsOff + weightsBytes ≤ NativeRustcVm.KeccakGkr.scratchBytes := by native_decide
  have hsl : layerWeightsOff + weightsBytes ≤ NativeRustcVm.KeccakGkr.scratchBytes := by native_decide
  have wsg := stack_sub h hb hN (r := scr m0) (by simp) hsg (show 0 < weightsBytes by native_decide)
  have wsc := stack_sub h hb hN (r := scr m0) (by simp) hsc (show 0 < 7680 by native_decide)
  have wsw := stack_sub h hb hN (r := scr m0) (by simp) hsw (show 0 < weightsBytes by native_decide)
  have wsl := stack_sub h hb hN (r := scr m0) (by simp) hsl (show 0 < weightsBytes by native_decide)
  have hrg : Apart (gt m0).addr (gt m0).size rhoRegion.addr rhoRegion.size :=
    sub_apart (ws_ro h (w := scr m0) (r := rhoRegion) (by simp) (by simp)) hs.2 hsg (by native_decide)
  have hrc : Apart (ct m0).addr (ct m0).size rhoRegion.addr rhoRegion.size :=
    sub_apart (ws_ro h (w := scr m0) (r := rhoRegion) (by simp) (by simp)) hs.2 hsc (by native_decide)
  have hrw : Apart (wt m0).addr (wt m0).size rhoRegion.addr rhoRegion.size :=
    sub_apart (ws_ro h (w := scr m0) (r := rhoRegion) (by simp) (by simp)) hs.2 hsw (by native_decide)
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [tsWrites, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    have hm : r.Ok m0.dmem := by
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact sub_ok hs hsg
      · exact sub_ok hs hsc
      · exact sub_ok hs hsw
      · exact sub_ok hs hsl
      · exact ro_ok h (by simp)
    exact ⟨fun i hi ↦ hb.kept _ (hm.1 i hi), hm.2⟩
  · simp only [tsWrites, NativeRustcVm.disjoint_cons_iff, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, ?_, ?_, ?_, List.Pairwise.nil⟩
    · rintro w (rfl | rfl | rfl)
      · exact wsg.symm
      · exact wsc.symm
      · exact wsw.symm
    · rintro w (rfl | rfl)
      · exact apart_subs (r := scr m0) hs.2 hsg hsc (by native_decide) (by native_decide) (.inl (by native_decide))
      · exact apart_subs (r := scr m0) hs.2 hsg hsw (by native_decide) (by native_decide) (.inr (by native_decide))
    · rintro w rfl
      exact apart_subs (r := scr m0) hs.2 hsc hsw (by native_decide) (by native_decide) (.inr (by native_decide))
    · simp
  · intro w hw r hr
    simp only [tsWrites, List.mem_cons, List.not_mem_nil, or_false] at hw hr
    rcases hw with rfl | rfl | rfl | rfl <;> rcases hr with rfl | rfl
    · exact wsl.symm
    · exact (Bus.Fr.offStack hb h.1 (ro_stack h (r := rhoRegion) (by simp)) hN).symm
    · exact apart_subs (r := scr m0) hs.2 hsg hsl (by native_decide) (by native_decide) (.inr (by native_decide))
    · exact hrg
    · exact apart_subs (r := scr m0) hs.2 hsc hsl (by native_decide) (by native_decide) (.inr (by native_decide))
    · exact hrc
    · exact apart_subs (r := scr m0) hs.2 hsw hsl (by native_decide) (by native_decide) (.inl (by native_decide))
    · exact hrw

private theorem transpose_range {q : BitVec 64} (h : NoWrap (sA m0) (scr m0).size)
    (hg : NativeRustcVm.InAny (tsWrites m0) q) :
    InRange (running m0) (eqOff - weightsOff) q := by
  have hn : weightsOff + (eqOff - weightsOff) ≤ NativeRustcVm.KeccakGkr.scratchBytes := by native_decide
  have hw := NativeRustcVm.NoWrap.sub h hn
  simp only [tsWrites, NativeRustcVm.inAny_cons_iff, NativeRustcVm.inAny_nil, or_false,
    NativeRustcVm.Region.Holds] at hg
  rcases hg with hg | hg | hg
  · have he : (gt m0).addr = off (running m0) 76800 := by
      rw [show off (running m0) 76800 = off (sA m0) (weightsOff + 76800) from NativeRustcVm.addr_add_add ..]
      rfl
    change InRange (gt m0).addr weightsBytes q at hg
    rw [he] at hg
    exact range_sub hw (show 76800 + weightsBytes ≤ eqOff - weightsOff by native_decide) hg
  · have he : (ct m0).addr = off (running m0) 115200 := by
      rw [show off (running m0) 115200 = off (sA m0) (weightsOff + 115200) from NativeRustcVm.addr_add_add ..]
      rfl
    change InRange (ct m0).addr 7680 q at hg
    rw [he] at hg
    exact range_sub hw (show 115200 + 7680 ≤ eqOff - weightsOff by native_decide) hg
  · exact Nat.lt_of_lt_of_le hg (show weightsBytes ≤ eqOff - weightsOff by native_decide)

private theorem run_transpose [Host] {k : Nat} (hp : Placed code k)
    (h : VerifyLayerPre a s c m0)
    (hcall : ∀ ws, Spec (Labels.label NativeRustcVmArm.Vm.LinearTranspose.entryLabel)
      (LinearTransposePre ws) (LinearTransposePost ws))
    (hl : LoopLive a m0 m sj ch beta point localPoint t 1600)
    (hpt : point.size ≤ 30) (hnl : (laneEq localPoint).size = 32) (hns : (sliceEq localPoint).size = 64)
    {R : MachineState → Prop}
    (cont : ∀ z, Body m0 z → Live a m0 sj ch beta point localPoint t z.dmem →
      EWsAt z.dmem (running m0) (keccakLinearTranspose (layerWeights localPoint beta)).toList →
      Eventually (step1 Host.exe) R ⟨z, Host.addrOf (k + b69Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b68Offset)⟩ := by
  refine block h hl.body (blk hp b68_in_code (by simp [b68])) e68 rfl rfl (by native_decide) fun st hb hm hpc ↦ ?_
  let env := Env.ofMachine m [(base m0 frameBytes, frameBytes)]
  have hd := hm.dmem_eq (wf_fr h hl.body) rfl
  have h0 : st.data.regs.X0.toBitVec = wAddr m0 := frame_word hm (r := .X0) rfl hl.w56
  have hs72 := NativeRustcVmArm.Field.load_word (env := env) (r := 0) (o := 72)
    (hl.live.fw (72, m0.regs.X4) (by simp [redWords]))
  have h1 : st.data.regs.X1.toBitVec = (gt m0).addr := by
    rw [show st.data.regs.X1.toBitVec = (Sym.bin .add .W64 (.load 0 72 8) (.lit 115200)).eval env
      from hm.regs .X1 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hs72]
    rfl
  have h2 : st.data.regs.X2.toBitVec = (ct m0).addr := by
    rw [show st.data.regs.X2.toBitVec = (Sym.bin .add .W64 (.load 0 72 8) (.lit 153600)).eval env
      from hm.regs .X2 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hs72]
    rfl
  have h3 : st.data.regs.X3.toBitVec = running m0 :=
    frame_word hm (r := .X3) rfl (hl.live.fw (80, UInt64.ofBitVec (running m0)) (by simp [redWords]))
  have hs := ws_ok h (w := scr m0) (by simp)
  have hn : frameBytes + linearTransposeStack ≤ verifyLayerStack := by native_decide
  have hn' : weightsOff + (eqOff - weightsOff) ≤ NativeRustcVm.KeccakGkr.scratchBytes := by native_decide
  let writeR := InRange (running m0) (eqOff - weightsOff)
  have hrho : RhoAt st.data := keep_ro h hb (r := rhoRegion) (by simp)
    (by change rhoBytes.length ≤ 100; native_decide) h.2.2.2.1
  simp only [PcOk, Nat.add_assoc, b68_next] at hpc
  refine call_foot h hb hn (o := 0) (n := 0) (by native_decide) (X := writeR)
    (fun q hq ↦ .inl (.inr (.inr (Nat.lt_of_lt_of_le hq (by decide : eqOff - weightsOff ≤ rowsOff - weightsOff)))))
    (hcall (layerWeights localPoint beta)) hpc ?_ ?_ ?_
  · unfold LinearTransposePre
    rw [h0, h1, h2, h3]
    exact ⟨(ctx h).stackOk (hb.at_ h) hn, hrho, weight_len .., hd.symm ▸ hl.written.weights, transpose_areas h hb⟩
  · intro z ⟨_, hw, hsv⟩
    unfold Writes at hw
    rw [h1, h2, h3] at hw
    refine ⟨NativeRustcVm.SameOutside.mono hw (fun p hh ↦ ?_), hsv⟩
    rw [NativeRustcVm.inAny_cons_iff] at hh
    exact hh.elim Or.inl (fun he ↦ Or.inr (transpose_range hs.2 he))
  · intro z hz ⟨hout, _, hsv⟩ _ hw
    rw [h3] at hout
    have hlo : Live a m0 sj ch beta point localPoint t st.data.dmem := hd.symm ▸ hl.live
    have hTr := retain_ts h hlo.ts hsv.2.2 hw fun q hq ↦ hq.elim
      (fun he ↦ .inl (stack_callee h hb hn he)) (fun he ↦ .inr (.inl (range_sub hs.2 hn' he)))
    have hFr (o n : Nat) (hle : o + n ≤ frameBytes) : NativeRustcVm.Layout.Same st.data.dmem z.dmem (loc m0 o) n :=
      keep_local_range h hb hn hle (fun i hi he ↦ NativeRustcVm.Apart.not_inRange
        (frame_disjoint h (r := scr m0) (by simp)) hs.2 (ctx h).noWrap_fr (range_sub hs.2 hn' he)
        (NativeRustcVm.inRange_add (by omega) (by native_decide))) hw
    have hq : eqOff + 1536 ≤ NativeRustcVm.KeccakGkr.scratchBytes := by native_decide
    have hS : EWsAt z.dmem (zAddr m0) (sliceEq localPoint).toList := by
      refine stay (r := sub (scr m0) eqOff 1536) hlo.slice
        (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hns]) (NativeRustcVm.NoWrap.sub hs.2 hq) hw
        fun q he hf ↦ ?_
      rcases he with he | he
      · exact NativeRustcVm.Apart.not_inRange (ws_stack h (w := scr m0) (by simp)) hs.2
          (Bus.stack_noWrap h.1) (range_sub hs.2 hq hf) (stack_callee h hb hn he)
      · exact NativeRustcVm.Apart.not_inRange (apart_subs (r := scr m0) hs.2 hn' hq
          (by native_decide) (by native_decide) (.inl (by native_decide))) (NativeRustcVm.NoWrap.sub hs.2 hn')
          (NativeRustcVm.NoWrap.sub hs.2 hq) he hf
    exact cont z hz (hlo.keep hTr (fun o n he ↦ hFr o n (he.trans (by native_decide))) (hFr 3760 24 (by native_decide)) hS hpt hnl) hout

private abbrev finalWeights (p : Array EW) (b : EW) := keccakLinearTranspose (layerWeights p b)
private abbrev valueTail (ts : Array EW) (b : EW) := b * (ts.getD 1 0 + b * ts.getD 2 0)

private theorem retain_weights [Labels] (h : VerifyLayerPre a s c m0)
    (hw : EWsAt m.dmem (running m0) (finalWeights localPoint beta).toList)
    {R : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem R)
    (he : ∀ q, R q → InRange (base m0 verifyLayerStack) verifyLayerStack q ∨
      InRange (cA m0) (clm m0).size q) :
    EWsAt m'.dmem (running m0) (finalWeights localPoint beta).toList := by
  have hw₀ := ws_ok h (w := scr m0) (by simp)
  have hc := ws_ok h (w := clm m0) (by simp)
  have hx : weightsOff + weightsBytes ≤ NativeRustcVm.KeccakGkr.scratchBytes := by native_decide
  refine stay (r := wt m0) hw (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList,
    NativeRustcVm.KeccakGkr.linearTranspose_size']; change 24 * 1600 ≤ weightsBytes; native_decide)
    (NativeRustcVm.NoWrap.sub hw₀.2 hx) hs fun q hq hq' ↦ ?_
  have hin := range_sub hw₀.2 hx hq'
  rcases he q hq with he | he
  · exact NativeRustcVm.Apart.not_inRange (ws_stack h (w := scr m0) (by simp)) hw₀.2
      (Bus.stack_noWrap h.1) hin he
  · exact NativeRustcVm.Apart.not_inRange
      (Areas.apart_ws (pre_areas h) (i := 1) (j := 2) (by simp) (by simp) (by native_decide)) hc.2 hw₀.2 he hin

private theorem batch_value [Host] {k : Nat} (hp : Placed code k)
    (h : VerifyLayerPre a s c m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hb : Body m0 m) (hl : Live a m0 sj ch beta point localPoint t m.dmem)
    (hw : EWsAt m.dmem (running m0) (finalWeights localPoint beta).toList)
    (hpt : point.size ≤ 30) (hnl : (laneEq localPoint).size = 32) (hns : (sliceEq localPoint).size = 64)
    {R : MachineState → Prop}
    (cont : ∀ z, Body m0 z → Live a m0 sj ch beta point localPoint t z.dmem →
      EWsAt z.dmem (running m0) (finalWeights localPoint beta).toList →
      EWAt z.dmem (loc m0 3784) (valueTail t beta) →
      Eventually (step1 Host.exe) R ⟨z, Host.addrOf (k + b71Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b69Offset)⟩ := by
  let g := t.getD 1 0 + beta * t.getD 2 0
  have hsN : frameBytes + ewMulStack ≤ verifyLayerStack := by native_decide
  refine block h hb (blk hp b69_in_code (by simp [b69])) e69 rfl rfl (by native_decide)
    fun st hb1 hm hpc ↦ ?_
  have hd := hm.dmem_eq (wf_fr h hb) rfl
  have hl₁ : Live a m0 sj ch beta point localPoint t st.data.dmem := hd.symm ▸ hl
  have h0 : st.data.regs.X0.toBitVec = loc m0 3784 := by
    rw [show st.data.regs.X0.toBitVec = (Sym.ptr 0 3784).eval _ from hm.regs .X0 _ rfl]; rfl
  have h1 : st.data.regs.X1.toBitVec = loc m0 3760 := by
    rw [show st.data.regs.X1.toBitVec = (Sym.ptr 0 3760).eval _ from hm.regs .X1 _ rfl]; rfl
  have h2 : st.data.regs.X2.toBitVec = loc m0 2800 := by
    rw [show st.data.regs.X2.toBitVec = (Sym.ptr 0 2800).eval _ from hm.regs .X2 _ rfl]; rfl
  simp only [PcOk, Nat.add_assoc, b69_next] at hpc
  refine mul_two_locals h hb1 hmul hpc (by native_decide) (by native_decide) (by native_decide) h0 h1 h2 hl₁.betaAt hl₁.t2At
    fun z hz hu _ hk hs ↦ ?_
  have hl₂ := hl₁.keep_tmp h hb1 hpt hnl hns hsN (by native_decide) (by native_decide) (by native_decide) (.inl (by native_decide)) hk hs
  have hw₂ := retain_weights h (by rw [show st.data.dmem = m.dmem from hd]; exact hw) hs fun _ hh ↦
    .inl (hh.elim (stack_callee h hb1 hsN) (frame_to_stack h (show 3784 + 24 ≤ frameBytes by native_decide)))
  refine block h hz (blk hp b70_in_code (by simp [b70])) e70 rfl rfl (by native_decide)
    fun st2 hb2 hm2 pc ↦ ?_
  have hf2 := wf_fr h hz
  have hm2r := block_range hm2 hf2 (o := 3664) (n := 24) (by native_decide) (by native_decide)
  have hm2s : SameOutside z.dmem st2.data.dmem (fun q ↦
      InRange (stackBelow z 0) 0 q ∨ InRange (loc m0 3664) 24 q) :=
    NativeRustcVm.SameOutside.mono hm2r fun _ hh ↦ .inr hh
  have hl₃ := hl₂.keep_tmp h hz hpt hnl hns (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (.inr (by native_decide)) (hm2.kept hf2) hm2s
  have hw₃ := retain_weights h hw₂ hm2r fun _ hh ↦ .inl (frame_to_stack h (show 3664 + 24 ≤ frameBytes by native_decide) hh)
  let env := Env.ofMachine z [(base m0 frameBytes, frameBytes)]
  have ew := loadEW (rs := [(base m0 frameBytes, frameBytes)]) (r := 0) (o := 3784) (N := frameBytes) rfl hu
  have p0 := NativeRustcVmArm.Field.load_word (env := env) (r := 0) (o := 24)
    (hl₂.fw (24, (t.getD 1 0).c0) (by simp [redWords]))
  have p1 := NativeRustcVmArm.Field.load_word (env := env) (r := 0) (o := 8)
    (hl₂.fw (8, (t.getD 1 0).c1) (by simp [redWords]))
  have p2 := NativeRustcVmArm.Field.load_word (env := env) (r := 0) (o := 16)
    (hl₂.fw (16, (t.getD 1 0).c2) (by simp [redWords]))
  have hg : EWAt st2.data.dmem (loc m0 3664) g := by
    refine writeEW hm2 (r := 0) (o := 3664)
      (v0 := .bin .eor .W64 (.load 0 3784 8) (.load 0 24 8))
      (v1 := .bin .eor .W64 (.load 0 3792 8) (.load 0 8 8))
      (v2 := .bin .eor .W64 (.load 0 3800 8) (.load 0 16 8))
      rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide) ?_ ?_ ?_
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ew.1, g, ewx0, BitVec.xor_comm]
      rw [show (Env.ofMachine z [(base m0 frameBytes, frameBytes)]).load 0 24 8 =
        (t.getD 1 0).c0.toBitVec from p0]
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ew.2.1, g, ewx1, BitVec.xor_comm]
      rw [show (Env.ofMachine z [(base m0 frameBytes, frameBytes)]).load 0 8 8 =
        (t.getD 1 0).c1.toBitVec from p1]
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ew.2.2, g, ewx2, BitVec.xor_comm]
      rw [show (Env.ofMachine z [(base m0 frameBytes, frameBytes)]).load 0 16 8 =
        (t.getD 1 0).c2.toBitVec from p2]
  have t0 : st2.data.regs.X0.toBitVec = loc m0 3784 := by
    rw [show st2.data.regs.X0.toBitVec = (Sym.ptr 0 3784).eval _ from hm2.regs .X0 _ rfl]; rfl
  have t1 : st2.data.regs.X1.toBitVec = loc m0 3760 := by
    rw [show st2.data.regs.X1.toBitVec = (Sym.ptr 0 3760).eval _ from hm2.regs .X1 _ rfl]; rfl
  have t2 : st2.data.regs.X2.toBitVec = loc m0 3664 := by
    rw [show st2.data.regs.X2.toBitVec = (Sym.ptr 0 3664).eval _ from hm2.regs .X2 _ rfl]; rfl
  simp only [PcOk, Nat.add_assoc, b70_next] at pc
  refine mul_two_locals h hb2 hmul pc (by native_decide) (by native_decide) (by native_decide) t0 t1 t2 hl₃.betaAt hg
    fun z' hz' hout _ hk' hs' ↦ ?_
  exact cont z' hz' (hl₃.keep_tmp h hb2 hpt hnl hns hsN (by native_decide) (by native_decide) (by native_decide) (.inl (by native_decide)) hk' hs')
    (retain_weights h hw₃ hs' fun _ hh ↦
      .inl (hh.elim (stack_callee h hb2 hsN) (frame_to_stack h (show 3784 + 24 ≤ frameBytes by native_decide)))) hout

private abbrev cpEnv (m0 m : MachineData) :=
  Env.ofMachine m [(base m0 frameBytes, frameBytes), (cA m0, (clm m0).size)]

private theorem cp_wf [Labels] (h : VerifyLayerPre a s c m0) (hb : Body m0 m) :
    (cpEnv m0 m).WF :=
  Bus.wf_frame2 h.1 bounds_frame hb.kept (ws_ok h (w := clm m0) (by simp)) (ws_stack h (w := clm m0) (by simp))

private theorem cp_block [Labels] (h : VerifyLayerPre a s c m0) (hb : Body m0 m) {S T : SState}
    (h₁ : Match (cpEnv m0 m) S m) (h₂ : Match (cpEnv m0 m) T m') (hsp : T.sp = S.sp)
    (hw : ∀ w ∈ T.mem, w.r = 1 ∧ w.off + w.n ≤ claimBytes) : Body m0 m' := by
  have hlim : NativeRustcVm.KeccakGkr.claimBytes ≤ 2 ^ 64 := by native_decide
  refine Fr.ofBlockW hb h₁ h₂ (cp_wf h hb) rfl hsp (fun _ q ↦ by cases q) rfl bounds_frame h.1.2.1
    slots_hi fun w hq ↦ ?_
  obtain ⟨he, hn⟩ := hw w hq
  refine .inr ⟨by simp [he], fun b n hr ↦ ?_⟩
  rw [he] at hr
  change some (cA m0, (clm m0).size) = some (b, n) at hr
  cases hr
  exact ⟨hn, fun i hi ↦ .inr (.inl (NativeRustcVm.inRange_add hi hlim))⟩

private theorem cp_range [Labels] (h : VerifyLayerPre a s c m0) (hb : Body m0 m)
    {S : SState} (hm : Match (cpEnv m0 m) S m') {o n : Nat}
    (hwrite : ∀ w ∈ S.mem, w.r = 1 ∧ o ≤ w.off ∧ w.off + w.n ≤ o + n)
    (hn : o + n ≤ claimBytes) :
    SameOutside m.dmem m'.dmem (InRange (off (cA m0) o) n) := by
  have hw := (ws_ok h (w := clm m0) (by simp)).2
  refine NativeRustcVm.SameOutside.mono (hm.sameOutside (cp_wf h hb)) fun q hq ↦ ?_
  obtain ⟨w, hw', b, sz, hr, hq₁, hq₂⟩ := hq
  obtain ⟨he, h₁, h₂⟩ := hwrite w hw'
  rw [he] at hr
  change some (cA m0, (clm m0).size) = some (b, sz) at hr
  cases hr
  have hn' : (cA m0).toNat + claimBytes ≤ 2 ^ 64 := hw
  have ho : o < claimBytes := by omega
  rw [Sym.inRange_iff (NativeRustcVm.NoWrap.sub hw hn)]
  change (cA m0 + BitVec.ofNat 64 o).toNat ≤ q.toNat ∧ q.toNat < (cA m0 + BitVec.ofNat 64 o).toNat + n
  rw [NativeRustcVm.toNat_add_ofNat (by omega)]
  omega

private theorem cp_keep [Labels] (h : VerifyLayerPre a s c m0) {o n p l : Nat}
    (ho : o + n ≤ claimBytes) (hp : p + l ≤ claimBytes)
    (hn : 0 < n) (hl : 0 < l) (ha : p + l ≤ o ∨ o + n ≤ p)
    (hs : SameOutside m.dmem m'.dmem (InRange (off (cA m0) o) n)) :
    NativeRustcVm.Layout.Same m.dmem m'.dmem (off (cA m0) p) l := by
  have hc := (ws_ok h (w := clm m0) (by simp)).2
  exact NativeRustcVm.Layout.Same.of_sameOutside hs fun i hi ↦ Bus.not_inRange_of_apart
    (apart_subs (r := clm m0) hc hp ho hl hn ha) (NativeRustcVm.NoWrap.sub hc hp) (NativeRustcVm.NoWrap.sub hc ho) hi

private theorem cp_live [Labels] (h : VerifyLayerPre a s c m0) (hl : Live a m0 sj ch beta point localPoint t m.dmem)
    (hw : EWsAt m.dmem (running m0) (finalWeights localPoint beta).toList)
    (hpt : point.size ≤ 30) (hnl : (laneEq localPoint).size = 32) (hns : (sliceEq localPoint).size = 64)
    (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem (InRange (cA m0) (clm m0).size)) :
    Live a m0 sj ch beta point localPoint t m'.dmem ∧
      EWsAt m'.dmem (running m0) (finalWeights localPoint beta).toList := by
  have hc := (ws_ok h (w := clm m0) (by simp)).2
  have hsc := (ws_ok h (w := scr m0) (by simp)).2
  have hR : Apart (cA m0) (clm m0).size (sA m0) (scr m0).size :=
    Areas.apart_ws (pre_areas h) (i := 1) (j := 2) (by simp) (by simp) (by native_decide)
  have hq : eqOff + 1536 ≤ NativeRustcVm.KeccakGkr.scratchBytes := by native_decide
  have hsl := stay (r := sub (scr m0) eqOff 1536) hl.slice
    (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hns]) (NativeRustcVm.NoWrap.sub hsc hq) hs
    (fun q hp hq' ↦ NativeRustcVm.Apart.not_inRange hR hc hsc hp (range_sub hsc hq hq'))
  have hfr (o n : Nat) (he : o + n ≤ frameBytes) : NativeRustcVm.Layout.Same m.dmem m'.dmem (loc m0 o) n :=
    NativeRustcVm.Layout.Same.of_sameOutside hs fun i hi hc' ↦
      NativeRustcVm.Apart.not_inRange (frame_disjoint h (r := clm m0) (by simp)) hc (ctx h).noWrap_fr hc'
      (by rw [NativeRustcVm.addr_add_add]; exact NativeRustcVm.inRange_add (by omega) (by native_decide))
  exact ⟨hl.keep (retain_ts h hl.ts hk hs fun _ hh ↦ .inr (.inr hh))
    (fun o n he ↦ hfr o n (he.trans (by native_decide))) (hfr 3760 24 (by native_decide)) hsl hpt hnl,
    retain_weights h hw hs fun _ hh ↦ .inr hh⟩

private abbrev muA (m : MachineData) := off (cA m) 24
private abbrev ptA (m : MachineData) := off (cA m) 416
private abbrev answer (t : Array EW) (b : EW) := t.getD 0 0 + valueTail t b

private theorem return_layer [Host] {k : Nat} (hp : Placed code k)
    (h : VerifyLayerPre a s c m0)
    (hext : Spec (Labels.label NativeRustcVmArm.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    (hb : Body m0 m) (hl : Live a m0 sj ch beta point localPoint t m.dmem)
    (hi : m.regs.X19.toBitVec = cA m0)
    (hv : EWAt m.dmem (cA m0) (answer t beta))
    (hmu : BufEWAt m.dmem (muA m0) 16 (keccakInstanceWeights ch).toList)
    (hw : EWsAt m.dmem (running m0) (finalWeights localPoint beta).toList)
    (hpt : point.size ≤ 30) (hnl : (laneEq localPoint).size = 32) (hns : (sliceEq localPoint).size = 64)
    (hrun : runL s c m0 = some (newClaim ch point localPoint t beta, sj)) :
    Eventually (step1 Host.exe) (Goal a s c m0) ⟨m, Host.addrOf (k + b72Offset)⟩ := by
  have hcf := cp_wf h hb
  have hin : Match (cpEnv m0 m) claim19S m := by
    refine match_ofMachine (regions := [(base m0 frameBytes, frameBytes), (cA m0, (clm m0).size)])
      ⟨rfl, fun _ ↦ Bus.base_aligned h.1 bounds_frame (by native_decide), rfl, nofun, trivial⟩ ?_ ?_ trivial trivial trivial
    · simp [Sym.eval, Env.base_ofMachine_eq, hb.sp]
    · refine ⟨?_, trivial⟩
      show (m.regs.getXReg .X19).toBitVec = (Sym.ptr 1 0).eval (cpEnv m0 m)
      rw [show (m.regs.getXReg .X19).toBitVec = cA m0 from hi]
      simp [Sym.eval, Env.base_ofMachine_eq]
  refine exec_at (blk hp b72_in_code (by simp [b72])) e72 hcf rfl hin fun st hm hpc ↦ ?_
  have hB := cp_block h hb hin hm rfl (by native_decide)
  have hS := cp_range h hb hm (o := 416) (n := 8) (by native_decide) (by native_decide)
  have hs0 : SameOutside m.dmem st.data.dmem (InRange (cA m0) (clm m0).size) :=
    NativeRustcVm.SameOutside.mono hS fun _ q ↦
      range_sub (ws_ok h (w := clm m0) (by simp)).2 (show 416 + 8 ≤ NativeRustcVm.KeccakGkr.claimBytes by native_decide) q
  obtain ⟨hl', hw'⟩ := cp_live h hl hw hpt hnl hns (hm.kept hcf) hs0
  have hv' := NativeRustcVm.Layout.EWAt.of_same hv (by
    have hh := cp_keep h (o := 416) (n := 8) (p := 0) (l := 24)
      (by native_decide) (by native_decide) (by native_decide) (by native_decide) (.inl (by native_decide)) hS
    simpa [off] using hh) (by decide : 24 ≤ 24)
  have hmu' := NativeRustcVm.Layout.BufEWAt.of_same hmu
    (cp_keep h (o := 416) (n := 8) (p := 24) (l := 392) (by native_decide) (by native_decide) (by native_decide)
      (by native_decide) (.inl (by native_decide)) hS) (by native_decide)
  have htag : WordAt st.data.dmem (ptA m0) 0 :=
    Bus.wordAt_write hm (r := 1) (o := 416) (sz := claimBytes) (v := .lit 0) rfl (by native_decide) (by native_decide)
  have x0 : st.data.regs.X0.toBitVec = ptA m0 := by
    rw [show st.data.regs.X0.toBitVec = (Sym.ptr 1 416).eval _ from hm.regs .X0 _ rfl]; rfl
  have x1 : st.data.regs.X1.toBitVec = loc m0 1744 := by
    rw [show st.data.regs.X1.toBitVec = (Sym.ptr 0 1744).eval _ from hm.regs .X1 _ rfl]; rfl
  have x2 : st.data.regs.X2.toNat = point.size := by
    have he := frame_word hm (r := .X2) rfl (hl.fw (96, point.size.toUInt64) (by simp [redWords]))
    rw [← UInt64.toNat_toBitVec, show st.data.regs.X2.toBitVec = point.size.toUInt64.toBitVec from he]
    rw [UInt64.toNat_toBitVec, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hn : frameBytes + bufExtendStack ≤ verifyLayerStack := by native_decide
  have ha := ws_ok h (w := clm m0) (by simp)
  have cOK := sub_ok (r := clm m0) ha (o := 416) (n := 728)
    (show 416 + 728 ≤ NativeRustcVm.KeccakGkr.claimBytes by native_decide)
  have he : 1744 + 24 * point.size ≤ frameBytes := by change _ ≤ 3904; omega
  have sOK := Bus.local_ok h.1 hn he hB.kept hB.sp
  have csApart : Apart (ptA m0) 728 (loc m0 1744) (24 * point.size) := by
    have ca := sub_apart (r := clm m0) (q := frame m0) (frame_disjoint h (r := clm m0) (by simp)) ha.2
      (o := 416) (n := 728) (show 416 + 728 ≤ NativeRustcVm.KeccakGkr.claimBytes by native_decide) (by native_decide)
    exact NativeRustcVm.Apart.mono_right (sub_apart (r := frame m0) (q := sub (clm m0) 416 728)
      ca.symm (ctx h).noWrap_fr (show 1744 + 720 ≤ frameBytes by native_decide) (show 0 < 720 by native_decide)).symm
      le_rfl (Nat.add_le_add_left (show 24 * point.size ≤ 720 by omega) _)
  have pre : BufEWExtendPre 30 st.data := by
    unfold BufEWExtendPre
    rw [x0, x1, x2, NativeRustcVm.wordOf_of_wordAt htag]
    exact ⟨by native_decide, ⟨fun i hi ↦ hB.kept _ (cOK.1 i hi), cOK.2⟩, sOK.1, csApart⟩
  have hptRegion {q : BitVec 64} (hq : InRange (ptA m0) 728 q) : InRange (cA m0) (clm m0).size q :=
    range_sub ha.2 (show 416 + 728 ≤ NativeRustcVm.KeccakGkr.claimBytes by native_decide) hq
  simp only [PcOk, Nat.add_assoc, b72_next] at hpc
  refine call_foot h hB hn (o := 0) (n := 0) (by native_decide) (X := InRange (ptA m0) 728)
    (fun _ q ↦ .inl (.inr (.inl (hptRegion q)))) hext hpc pre ?_ ?_
  · intro z ⟨_, hw', hsv⟩
    unfold Changes at hw'
    rw [x0] at hw'
    exact ⟨NativeRustcVm.SameOutside.mono hw' fun _ he' ↦ he'.symm, hsv⟩
  · intro z hz hc _ hs
    obtain ⟨hc, _, hsv⟩ := hc
    rw [x0, x2, NativeRustcVm.wordOf_of_wordAt htag] at hc
    simp only [UInt64.toNat_zero, Nat.zero_add, hpt, ↓reduceIte] at hc
    obtain ⟨hr, hpoint⟩ := hc
    have hbuf : NativeRustcVm.bufEWOf st.data.dmem (ptA m0) = [] := by
      unfold NativeRustcVm.bufEWOf
      rw [NativeRustcVm.wordOf_of_wordAt htag]; rfl
    have hdata : (slice st.data st.data.regs.X1 st.data.regs.X2).toList = point.toList := by
      unfold slice
      rw [x1, x2, List.toList_toArray]
      have hh := NativeRustcVm.ewsOf_of_ewsAt hl'.pt
      rwa [Array.length_toList] at hh
    rw [hbuf, hdata, List.nil_append] at hpoint
    have hs' : SameOutside st.data.dmem z.dmem (InRange (ptA m0) 728) := NativeRustcVm.SameOutside.mono hs
      fun _ hh ↦ hh.elim (fun h0 ↦ absurd h0 (Bus.not_inRange_zero _ _)) id
    obtain ⟨hl'', hw''⟩ := cp_live h hl' hw' hpt hnl hns hsv.2.2
      (NativeRustcVm.SameOutside.mono hs' fun _ q ↦ hptRegion q)
    have hrV := NativeRustcVm.Layout.EWAt.of_same hv' (by
      have hh := cp_keep h (o := 416) (n := 728) (p := 0) (l := 24) (by native_decide) (by native_decide)
        (by native_decide) (by native_decide) (.inl (by native_decide)) hs'
      simpa [off] using hh) (by decide : 24 ≤ 24)
    have hrM := NativeRustcVm.Layout.BufEWAt.of_same hmu'
      (cp_keep h (o := 416) (n := 728) (p := 24) (l := 392) (by native_decide) (by native_decide)
        (by native_decide) (by native_decide) (.inl (by native_decide)) hs') (by native_decide)
    refine block h hz (blk hp b73_in_code (by simp [b73])) e73 rfl rfl (by native_decide)
      fun st2 hb2 hm2 pc ↦ ?_
    have d2 := hm2.dmem_eq (wf_fr h hz) rfl
    have hf : SBool.eval (Env.ofMachine z [(base m0 frameBytes, frameBytes)])
        (.cmp .eq .W32 (.reg .X0) (.lit 0)) = false := by
      simp only [SBool.eval, Sym.eval, Env.ofMachine_regs, show z.regs.getXReg .X0 = 1 from hr]
      rfl
    simp only [PcOk, hf, Bool.false_eq_true, ite_false, Nat.add_assoc, b73_next] at pc
    refine block h hb2 (blk hp b74_in_code (by simp [b74])) e74 pc rfl (by native_decide)
      fun st3 hb3 hm3 pc' ↦ ?_
    have d3 := hm3.dmem_eq (wf_fr h hb2) rfl
    simp only [PcOk, hp.label label_37_at] at pc'
    have pc'' : st3.pc = Host.addrOf (k + b76Offset) := pc'
    refine exit hp h pc'' hb3 ?_ fun c' s' h' ↦ ?_
    · rw [hrun]
      exact UInt64.toBitVec_inj.mp (hm3.regs .X0 _ rfl)
    · rw [hrun, Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rw [show st3.data.dmem = z.dmem from d3.trans d2]
      exact ⟨hl''.ts, ⟨hrV, hrM, hpoint⟩, NativeRustcVm.KeccakGkr.linearTranspose_size' _, hw''⟩

private theorem copy_mu [Host] {k : Nat} (hp : Placed code k)
    (h : VerifyLayerPre a s c m0)
    (hcp : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hext : Spec (Labels.label NativeRustcVmArm.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    (hb : Body m0 m) (hl : Live a m0 sj ch beta point localPoint t m.dmem)
    (hw : EWsAt m.dmem (running m0) (finalWeights localPoint beta).toList)
    (hv : EWAt m.dmem (loc m0 3784) (valueTail t beta))
    (hpt : point.size ≤ 30) (hnl : (laneEq localPoint).size = 32) (hns : (sliceEq localPoint).size = 64)
    (hrun : runL s c m0 = some (newClaim ch point localPoint t beta, sj)) :
    Eventually (step1 Host.exe) (Goal a s c m0) ⟨m, Host.addrOf (k + b71Offset)⟩ := by
  have hcf := cp_wf h hb
  have h88 := hl.fw (88, m0.regs.X3) (by simp [redWords])
  have e88 := NativeRustcVmArm.Field.load_word (env := cpEnv m0 m) (r := 0) (o := 88) h88
  have hin : Match (cpEnv m0 m) claimS m := by
    refine match_ofMachine (regions := [(base m0 frameBytes, frameBytes), (cA m0, (clm m0).size)])
      ⟨rfl, fun _ ↦ Bus.base_aligned h.1 bounds_frame (by native_decide), rfl, nofun, trivial⟩ ?_
      trivial trivial trivial ?_
    · simp [Sym.eval, Env.base_ofMachine_eq, hb.sp]
    · refine ⟨?_, trivial⟩
      change (cpEnv m0 m).load 0 88 8 = cA m0 + 0#64
      rw [e88, BitVec.add_zero]
  refine exec_at (blk hp b71_in_code (by simp [b71])) e71 hcf rfl hin fun st hm hpc ↦ ?_
  have hB := cp_block h hb hin hm rfl (by native_decide)
  have hmR := mem_region hm hcf (r := 1) (b := cA m0) (n := claimBytes) rfl (by native_decide)
  obtain ⟨hl', hw'⟩ := cp_live h hl hw hpt hnl hns (hm.kept hcf) hmR
  have ew := loadEW (rs := [(base m0 frameBytes, frameBytes), (cA m0, (clm m0).size)]) (r := 0)
    (o := 3784) (N := frameBytes) rfl hv
  have p0 := NativeRustcVmArm.Field.load_word (env := cpEnv m0 m) (r := 0) (o := 40)
    (hl.fw (40, (t.getD 0 0).c0) (by simp [redWords]))
  have p1 := NativeRustcVmArm.Field.load_word (env := cpEnv m0 m) (r := 0) (o := 32)
    (hl.fw (32, (t.getD 0 0).c1) (by simp [redWords]))
  have p2 := NativeRustcVmArm.Field.load_word (env := cpEnv m0 m) (r := 0) (o := 64)
    (hl.fw (64, (t.getD 0 0).c2) (by simp [redWords]))
  have hv' : EWAt st.data.dmem (cA m0) (answer t beta) := by
    have hV : EWAt st.data.dmem (off (cA m0) 0) (answer t beta) := by
      refine writeEW hm (r := 1) (o := 0) (N := claimBytes)
        (v0 := .bin .eor .W64 (.load 0 3784 8) (.load 0 40 8))
        (v1 := .bin .eor .W64 (.load 0 3792 8) (.load 0 32 8))
        (v2 := .bin .eor .W64 (.load 0 3800 8) (.load 0 64 8))
        rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide) ?_ ?_ ?_
      · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ew.1, p0, answer, ewx0, BitVec.xor_comm]
      · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ew.2.1, p1, answer, ewx1, BitVec.xor_comm]
      · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ew.2.2, p2, answer, ewx2, BitVec.xor_comm]
    simpa [off] using hV
  have h19 : st.data.regs.X19.toBitVec = cA m0 := frame_word hm (r := .X19) rfl h88
  have h0 : st.data.regs.X0.toBitVec = muA m0 :=
    frame_word hm (r := .X0) rfl (hl.fw (48, UInt64.ofBitVec (muA m0)) (by simp [redWords]))
  have h1 : st.data.regs.X1.toBitVec = loc m0 1352 := by
    rw [show st.data.regs.X1.toBitVec = (Sym.ptr 0 1352).eval _ from hm.regs .X1 _ rfl]; rfl
  have h2 : st.data.regs.X2.toNat = 392 := by
    rw [← UInt64.toNat_toBitVec, show st.data.regs.X2.toBitVec = 392#64 from hm.regs .X2 _ rfl]; rfl
  have hc := ws_ok h (w := clm m0) (by simp)
  have hlim : 24 + 392 ≤ NativeRustcVm.KeccakGkr.claimBytes := by native_decide
  have hcOK := sub_ok (r := clm m0) hc hlim
  have hfd : 1352 + 392 ≤ frameBytes := by native_decide
  have hfOK := Bus.local_ok h.1 (show frameBytes + 0 ≤ verifyLayerStack by native_decide) hfd hB.kept hB.sp
  have ha : Apart (muA m0) 392 (loc m0 1352) 392 :=
    (sub_apart (r := frame m0) (q := sub (clm m0) 24 392)
      (sub_apart (r := clm m0) (q := frame m0) (frame_disjoint h (r := clm m0) (by simp)) hc.2 hlim
        (show 0 < 392 by native_decide)).symm (ctx h).noWrap_fr hfd (by native_decide)).symm
  have pre : MemcpyPre st.data := by
    unfold MemcpyPre
    rw [h0, h1, h2]
    exact ⟨fun i hi ↦ hB.kept _ (hcOK.1 i hi), hfOK.1.1, hcOK.2, hfOK.1.2, ha⟩
  simp only [PcOk, Nat.add_assoc, b71_next] at hpc
  refine call_foot h hB (N := 0) (by native_decide) (o := 0) (n := 0) (by native_decide)
    (X := InRange (muA m0) 392)
    (fun _ q ↦ .inl (.inr (.inl (range_sub hc.2 hlim q)))) hcp hpc pre ?_ ?_
  · intro z ⟨_, _, hs, hsv⟩
    rw [h0, h2] at hs
    exact ⟨NativeRustcVm.SameOutside.mono hs fun _ hh ↦ .inr hh, hsv⟩
  · intro z hz ⟨_, hbytes, hs, hsv⟩ hg _
    rw [h0, h1, h2] at hbytes
    rw [h0, h2] at hs
    have hmC := NativeRustcVmArm.KeccakGkr.BufEWAt.copy hl'.mu hbytes
    obtain ⟨hlZ, hwZ⟩ := cp_live h hl' hw' hpt hnl hns hsv.2.2
      (NativeRustcVm.SameOutside.mono hs fun _ hh ↦ range_sub hc.2 hlim hh)
    have hvZ := NativeRustcVm.Layout.EWAt.of_same hv' (by
      have hh := cp_keep h (o := 24) (n := 392) (p := 0) (l := 24) (by native_decide)
        (by native_decide) (by native_decide) (by native_decide) (.inl (by native_decide)) hs
      simpa [off] using hh) (by decide : 24 ≤ 24)
    exact return_layer hp h hext hz hlZ ((congrArg UInt64.toBitVec (hg .X19 rfl)).trans h19)
      hvZ hmC hwZ hpt hnl hns hrun

/-- Batch the cubic values and transpose the factorized weights after the local check. -/
theorem reduction_run [Host] {k : Nat} (hp : Placed code k) (h : VerifyLayerPre a s c m0)
    (hsq : ∀ s, Spec (Labels.label NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre s) (SqueezePost s))
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (htranspose : ∀ ws, Spec (Labels.label NativeRustcVmArm.Vm.LinearTranspose.entryLabel)
      (LinearTransposePre ws) (LinearTransposePost ws))
    (hcp : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hext : Spec (Labels.label NativeRustcVmArm.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    (ha : AtReduction a m0 m sj ch point localPoint t)
    (hrun : runL s c m0 = rest6 ch point localPoint t sj) :
    Eventually (step1 Host.exe) (Goal a s c m0) ⟨m, Host.addrOf (k + b60Offset)⟩ := by
  refine save_squeeze hp h hsq ha fun z hz hl h26 h28 ↦ ?_
  refine save_layer_start hp h hz hl h26 h28 ha.pointSize ha.laneSize ha.sliceSize fun z' hz' hW h56 ho ↦ ?_
  refine run_lanes hp h hmul ha.pointSize ha.laneSize ha.sliceSize ?_ 0 (by native_decide) z'
    ⟨hz', hW, h56, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩ ho
  intro z'' hL
  refine run_transpose hp h htranspose hL ha.pointSize ha.laneSize ha.sliceSize fun zT hbT hT hw ↦ ?_
  refine batch_value hp h hmul hbT hT hw ha.pointSize ha.laneSize ha.sliceSize fun zB hbB hB hwB hvB ↦ ?_
  exact copy_mu hp h hcp hext hbB hB hwB hvB ha.pointSize ha.laneSize ha.sliceSize hrun


end
end NativeRustcVmArm.KeccakGkr.VerifyLayer
