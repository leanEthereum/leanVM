module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.FrontRun
public import NativeVm.Equiv.KeccakRmfe
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Sums

/-!
# `verify_layer` on x86-64: the projection's tools

The first check keeps the transcript and product untouched. Its accumulator uses
RBP and R14 for its low limbs and frame slot 64 for its high limb.
-/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (tstateBytes TStateAt off)
open NativeRustcVm.KeccakGkr (ClaimAt WeightsAt)
open LeanVM.Parameters LeanVM.Protocol.Verifier

@[expose] public section

/-- `1 << j`, as `b8` computes it from R13. -/
def bitJ (j : Nat) : BitVec 64 :=
  BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (UnOp.apply .trunc .W32 (BitVec.ofNat 64 j))

/-- The first check's state on success, immediately before the squeeze. -/
structure AfterA (m0 : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW)
    (p : Array EW) (s1 : TState) (d : MachineData) : Prop where
  body : Body m0 (wFront m0) 8 d
  ts : TStateAt d.dmem (tA m0) a s1
  prod : NativeRustcVm.EWsAt d.dmem (off (stackBelow m0 frameBytes) 2744) p.toList
  psize : p.size = productBits
  args : BackArgs m0 d.dmem
  pointPtr : reg d .r13 = off (cA m0) 424
  pointLen : reg d .r12 = BitVec.ofNat 64 c.point.size
  pointCount : NativeRustcVm.WordAt d.dmem (off (stackBelow m0 frameBytes) 120)
    (UInt64.ofBitVec (BitVec.ofNat 64 c.point.size))

/-- The spilled projection arguments and the unchanged transcript and product. -/
structure ProjData (m0 : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW)
    (p : Array EW) (s1 : TState) (o : Nat) (d : MachineData) : Prop where
  body : Body m0 (wFront m0) o d
  ts : TStateAt d.dmem (tA m0) a s1
  prod : NativeRustcVm.EWsAt d.dmem (off (stackBelow m0 frameBytes) 2744) p.toList
  step : NativeRustcVm.WordAt d.dmem (off (stackBelow m0 frameBytes) 40) (UInt64.ofBitVec (reg m0 .rdx))
  pack : NativeRustcVm.WordAt d.dmem (off (stackBelow m0 frameBytes) 48) (UInt64.ofNat ((reg m0 .rsi).toNat - 4))
  nMu : NativeRustcVm.WordAt d.dmem (off (stackBelow m0 frameBytes) 56) (UInt64.ofNat c.mu.size)
  mu : NativeRustcVm.WordAt d.dmem (off (stackBelow m0 frameBytes) 96) (UInt64.ofBitVec (off (cA m0) 32))
  muThird : NativeRustcVm.WordAt d.dmem (off (stackBelow m0 frameBytes) 120) (UInt64.ofBitVec (off (cA m0) 48))
  tape : NativeRustcVm.WordAt d.dmem (off (stackBelow m0 frameBytes) 104) (UInt64.ofBitVec (tA m0))
  scratch : NativeRustcVm.WordAt d.dmem (off (stackBelow m0 frameBytes) 112) (UInt64.ofBitVec (sA m0))
  claim : NativeRustcVm.WordAt d.dmem (off (stackBelow m0 frameBytes) 128) (UInt64.ofBitVec (cA m0))
  muHdr : NativeRustcVm.WordAt d.dmem (off (stackBelow m0 frameBytes) 208) (UInt64.ofBitVec (off (cA m0) 24))
  psize : p.size = productBits

/-- The outer loop's prefix sum and its two cursors. -/
structure PHead [Labels] (m0 : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW)
    (p : Array EW) (s1 : TState) (j : Nat) (d : MachineData) : Prop where
  core : ProjData m0 a c p s1 8 d
  offProduct : reg d .r15 = BitVec.ofNat 64 (24 * j)
  bit : reg d .r12 = BitVec.ofNat 64 j
  lenMask : reg d .r13 = BitVec.ofNat 64 (8 * c.mu.size)
  table : reg d .rbx = projectAddr
  accHi : ∃ w, NativeRustcVm.WordAt d.dmem (off (stackBelow m0 frameBytes) 64) w ∧
    ewArg (reg d .rbp) (reg d .r14) w.toBitVec = xs (projTerm c.mu p) j
  lt : j < productBits

end

public section

/-- **A projection's word and the mask** is zero exactly when the word's bit `j` is clear. -/
theorem projBit : ∀ i < 16, ∀ j < 47,
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (rmfeProjectW.getD i 0).toBitVec (bitJ j))
      (BitVec.ofNat 64 0) = !testBitW (rmfeProjectW.getD i 0) j := by
  rw [NativeVm.Equiv.rmfeProjectW_eq]
  native_decide

theorem projBit' : ∀ i < 16, ∀ j < 47,
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (bitJ j) (rmfeProjectW.getD i 0).toBitVec)
      (BitVec.ofNat 64 0) = !testBitW (rmfeProjectW.getD i 0) j := by
  rw [NativeVm.Equiv.rmfeProjectW_eq]
  native_decide

theorem eq0 {x : BitVec 64} (h : CmpOp.apply .eq .W64 x (BitVec.ofNat 64 0) = true) : x = 0#64 := by
  simpa [CmpOp.apply] using h

theorem ewArg_zero : ewArg 0#64 0#64 0#64 = 0 := rfl

theorem ewArg_ew (x : EW) : ewArg x.c0.toBitVec x.c1.toBitVec x.c2.toBitVec = x := by
  unfold ewArg
  simp

theorem ewArg_xor (a b c x y z : BitVec 64) :
    ewArg (a ^^^ x) (b ^^^ y) (c ^^^ z) = ewArg a b c + ewArg x y z := by
  rfl

theorem sel_false (x : EW) : sel false x = 0 := rfl

theorem sel_true (x : EW) : sel true x = x := rfl

theorem rmfeProjectW_size' : rmfeProjectW.size = 16 := by
  rw [NativeVm.Equiv.rmfeProjectW_eq]; rfl

variable {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}

/-- A region of the claim beside the frame. -/
theorem wfSub [Labels] (hpre : VerifyLayerPre a s c m0) {W : BitVec 64 → Prop} {o : Nat}
    {d : MachineData} (hb : Body m0 W o d) {x : BitVec 64} {n : Nat}
    (h1 : (cA m0).toNat ≤ x.toNat) (h2 : x.toNat + n ≤ (cA m0).toNat + 1144)
    {vars : Nat → BitVec 64} {ret : BitVec 64} : (envB m0 d [(x, n)] vars ret).WF := by
  have g := geo_of hpre
  have hc := g.hc; have := g.fbN; have := g.hN; have := g.hcs; have := g.top
  have hok := areas_ok (pre_areas hpre) (r := ⟨cA m0, 1144⟩) (.inl (by simp [NativeRustcVm.KeccakGkr.claimBytes]))
  refine wf1 (pre_stack hpre) hb (fun i hi ↦ ?_) (by unfold NativeRustcVm.NoWrap; dsimp only; omega) ?_
  · dsimp only at hi ⊢
    have hx : x + BitVec.ofNat 64 i = cA m0 + BitVec.ofNat 64 (x.toNat - (cA m0).toNat + i) := by
      apply BitVec.eq_of_toNat_eq
      have := g.hc
      rw [NativeRustcVm.toNat_add_ofNat (by omega), NativeRustcVm.toNat_add_ofNat (by omega)]
      omega
    rw [hx]
    exact hb.fr.kept _ (hok.1 _ (by dsimp only; omega))
  · unfold NativeRustcVm.Apart
    dsimp only [frameBytes]
    rw [show (stackBelow m0 3920).toNat = _ from g.fbN]
    omega

/-- A read-only region beside the frame. -/
theorem wfR [Labels] (hpre : VerifyLayerPre a s c m0) {W : BitVec 64 → Prop} {o : Nat}
    {d : MachineData} (hb : Body m0 W o d) {r : NativeRustcVm.Region}
    (hr : r ∈ readRegions a)
    {vars : Nat → BitVec 64} {ret : BitVec 64} : (envB m0 d [(r.addr, r.size)] vars ret).WF := by
  have g := geo_of hpre
  have hok := pre_rok hpre hr
  have h0 := pre_apart hpre (w := stackRegion m0 verifyLayerStack) (by simp) hr
  simp only [stackRegion] at h0
  refine wf1 (pre_stack hpre) hb (NativeRustcVm.Transcript.Mapped.keeps hok.1 hb.fr.kept) hok.2 ?_
  have := g.fbN; have hs := g.sbN; have := g.hN; have := g.top
  rw [hs] at h0
  unfold NativeRustcVm.Apart
  simp only [frameBytes, stack_eq] at h0 ⊢
  rw [show (stackBelow m0 3920).toNat = _ from g.fbN]
  omega

/-- `RMFE_PROJECT`'s word `i`, loaded. -/
theorem projLoad [Labels] (hpre : VerifyLayerPre a s c m0) {W : BitVec 64 → Prop}
    (hWo : ∀ q, W q → outs m0 q) {o : Nat} {d : MachineData} (hb : Body m0 W o d)
    {vars : Nat → BitVec 64} {ret : BitVec 64} {i : Nat} (hi : i < 16) :
    (envB m0 d [(projectAddr, 128)] vars ret).load 1 (8 * i) 8 =
      (rmfeProjectW.getD i 0).toBitVec := by
  have hw : NativeRustcVm.WordsAt d.dmem projectAddr rmfeProjectW.toList := by
    have := hb.keep_ro hpre hWo (r := projectRegion) (by simp) (bs := _) (pre_proj hpre)
      (by rw [NativeRustcVm.length_wordsBytes, Array.length_toList, rmfeProjectW_size']; rfl)
    exact this
  have := hw.getElem (i := i) (by rw [Array.length_toList, rmfeProjectW_size']; exact hi)
  rw [Array.getElem_toList] at this
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [rmfeProjectW_size']; exact hi),
    Option.getD_some]
  exact load_of_wordAt this

/-- A word from a frame slot, loaded by a symbolic block. -/
theorem fload8 {d : MachineData} {ex : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {o : Nat} {w : UInt64}
    (h : NativeRustcVm.WordAt d.dmem (off (stackBelow m0 frameBytes) o) w) :
    (envB m0 d ex vars ret).load 0 o 8 = w.toBitVec :=
  load_of_wordAt h


/-- The first check only reads the claim; none of its frame, tape or equality writes can alias it. -/
theorem Body.claim_first [Labels] (hpre : VerifyLayerPre a s c m0) {o : Nat} {d : MachineData}
    (hb : Body m0 (wFront m0) o d) : ClaimAt d.dmem (cA m0) c := by
  have g := geo_of hpre
  have he : (off (sA m0) 161280).toNat = (sA m0).toNat + 161280 := g.sa (by native_decide)
  have hs := g.hs; have ht := g.ht; have hcs := g.hcs; have htc := g.htc; have hsc := g.hcsc
  have hN := g.hN; have htop := g.top; have hsb := g.sbN
  have keep : ∀ {i : Nat} {bs : List UInt8}, i + bs.length ≤ 1144 →
      NativeRustcVm.BytesAt m0.dmem (off (cA m0) i) bs →
      NativeRustcVm.BytesAt d.dmem (off (cA m0) i) bs := by
    intro i bs hi hdata
    refine hdata.of_sameOutside hb.same fun j hj hq ↦ ?_
    have haddr : (off (cA m0) i + BitVec.ofNat 64 j).toNat = (cA m0).toNat + (i + j) := by
      change (off (off (cA m0) i) j).toNat = _
      rw [NativeRustcVm.Transcript.off_off]
      exact g.ca (by omega)
    rcases hq with hq | hq | hq
    · rw [Sym.inRange_iff (by rw [hsb, stack_eq]; omega), hsb, stack_eq, haddr] at hq; omega
    · change InRange _ 728 _ at hq
      rw [Sym.inRange_iff ht, haddr] at hq; omega
    · change InRange (off (sA m0) 161280) 1536 _ at hq
      rw [Sym.inRange_iff (by rw [he]; omega), he, haddr] at hq; omega
  obtain ⟨hv, ⟨hm, hmn, hms⟩, ⟨hp, hpn, hps⟩⟩ := pre_claim hpre
  have hm' : c.mu.size ≤ 16 := by simpa [NativeRustcVm.KeccakGkr.muCap] using hm
  have hp' : c.point.size ≤ 30 := by simpa [NativeRustcVm.KeccakGkr.claimPointCap] using hp
  have eMu : off (cA m0) 24 + 8#64 = off (cA m0) 32 := by rw [show off (cA m0) 24 + 8#64 = off (off (cA m0) 24) 8 from rfl, NativeRustcVm.Transcript.off_off]
  have ePoint : off (cA m0) 416 + 8#64 = off (cA m0) 424 := by rw [show off (cA m0) 416 + 8#64 = off (off (cA m0) 416) 8 from rfl, NativeRustcVm.Transcript.off_off]
  have hv' : NativeRustcVm.BytesAt m0.dmem (off (cA m0) 0) (NativeRustcVm.ewBytes c.value) := by
    simpa [off, NativeRustcVm.EWAt] using hv
  have hms' : NativeRustcVm.BytesAt m0.dmem (off (cA m0) 32)
      (c.mu.toList.flatMap NativeRustcVm.ewBytes) := by
    rw [show off (cA m0) 32 = _ from eMu.symm]
    exact hms
  have hps' : NativeRustcVm.BytesAt m0.dmem (off (cA m0) 424)
      (c.point.toList.flatMap NativeRustcVm.ewBytes) := by
    rw [show off (cA m0) 424 = _ from ePoint.symm]
    exact hps
  refine ⟨?_, ⟨hm, keep (i := 24) (by rw [NativeRustcVm.length_wordBytes]; native_decide) hmn, ?_⟩,
    ⟨hp, keep (i := 416) (by rw [NativeRustcVm.length_wordBytes]; native_decide) hpn, ?_⟩⟩
  · simpa [off, NativeRustcVm.EWAt] using keep (i := 0) (by rw [NativeRustcVm.length_ewBytes]; native_decide) hv'
  · have hh := keep (i := 32) (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; omega) hms'
    change NativeRustcVm.EWsAt _ (off (cA m0) 24 + 8#64) _
    rw [eMu]
    exact hh
  · have hh := keep (i := 424) (by rw [NativeRustcVm.length_ewsBytes, Array.length_toList]; omega) hps'
    change NativeRustcVm.EWsAt _ (off (cA m0) 416 + 8#64) _
    rw [ePoint]
    exact hh

/-- Frame-only writes of a first-check block preserve the decoded tape. -/
theorem tape_blk [Labels] (hpre : VerifyLayerPre a s c m0) {d d' : MachineData}
    {ex : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (envB m0 d ex vars ret).WF) (hm : Match (envB m0 d ex vars ret) S d')
    (h0 : S.mem.all (fun w ↦ w.r == 0) = true) (hbr : belowRet frameBytes S = true)
    {s1 : TState} (ht : TStateAt d.dmem (tA m0) a s1) : TStateAt d'.dmem (tA m0) a s1 := by
  have cx := ctx hpre (by decide : frameBytes ≤ verifyLayerStack)
  refine ht.frame (hm.kept hwf) (fun q hq ↦ cx.stack_not_t ?_) (fun _ hq ↦ hm.get?_mem0 hwf hq)
  have hc : Chg m0 (fun _ ↦ False) q := written_chg (geo_of hpre) hbr (hex0 h0) hq
  exact hc.elim id False.elim

/-- A word from a full-width frame store. -/
theorem frameWordWrite [Labels] {d d' : MachineData} {ex : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (envB m0 d ex vars ret) S d') {o : Nat} {v : Sym}
    (ho : o + 8 ≤ 3928) (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = some (v, i)) :
    NativeRustcVm.WordAt d'.dmem (off (stackBelow m0 frameBytes) o)
      (UInt64.ofBitVec (v.eval (envB m0 d ex vars ret))) :=
  wordAt_write hm (r := 0) rfl ho hw

/-- Read the instance-count header and initialize both projection cursors and the cubic sum. -/
theorem projStart [Host] {k : Nat} (hp : Placed code k) (hpre : VerifyLayerPre a s c m0)
    {p : Array EW} {s1 : TState} {d : MachineData} (h : ProductRead m0 a p s1 d)
    (hsize : p.size = productBits) {R : MachineState → Prop}
    (cont : ∀ d', PHead m0 a c p s1 0 d' →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b8Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b3Offset)⟩ := by
  let E := envB m0 d [(cA m0, 1144)] (fun _ ↦ 0) 0
  have hwf : E.WF := wfSub hpre h.frame (Nat.le_refl _) (Nat.le_refl _)
  have hm : Match E (claimS (.reg .r14)) d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.frame.rsp, trivial⟩ trivial trivial
      ⟨by change reg d .r14 = cA m0 + 0#64; rw [BitVec.add_zero, h.claim], trivial⟩
  have hmu := (h.frame.claim_first hpre).2.1
  have hn : c.mu.size ≤ 16 := by simpa [NativeRustcVm.KeccakGkr.muCap] using hmu.1
  have hload : E.load 1 24 8 = BitVec.ofNat 64 c.mu.size := by
    exact load_of_wordAt (env := E) (r := 1) (o := 24) hmu.2.1
  have hcmp : CmpOp.apply .ult .W64 (E.load 1 24 8) 17#64 = true := by
    rw [hload]
    change decide ((BitVec.ofNat 64 c.mu.size).toNat < (17#64).toNat) = true
    rw [decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.lt_succ_of_le hn
  have hp4 : 4 ≤ (reg m0 .rsi).toNat := (pre_seg hpre).2.2
  have hpack : (-4#64) + reg m0 .rsi = BitVec.ofNat 64 ((reg m0 .rsi).toNat - 4) := by
    rw [show (-4#64) + reg m0 .rsi = reg m0 .rsi - 4#64 by bv_omega]
    apply BitVec.eq_of_toNat_eq
    rw [NativeRustcVm.toNat_sub_ofNat hp4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have := (reg m0 .rsi).isLt; omega)]
  refine Body.blk (o' := 8) (geo_of hpre) h.frame hwf (blk hp b3_in_code (by native_decide)) e3
    (fun _ h ↦ nomatch h) hm (by native_decide) (hex0 (by native_decide)) ?_
  intro st hm' hpc hb _
  have e : st.pc = Host.addrOf (k + b8Offset) := hpc.trans (lbl hp b8_in_code (by native_decide))
  obtain ⟨d', pc⟩ := st
  dsimp only at e
  subst pc
  have hprod := (frSame_blk hwf hm' (by native_decide) (o := 2744) (n := 1128)
    (by native_decide) (by native_decide)).ews h.product (by rw [Array.length_toList, hsize]; native_decide)
  have hscratch := (frSame_blk hwf hm' (by native_decide) (o := 112) (n := 8)
    (by native_decide) (by native_decide)).word h.scratch (by native_decide)
  refine cont d' ⟨⟨hb, tape_blk hpre hwf hm' (by native_decide) (by native_decide) h.tape, hprod,
    ?_, ?_, ?_, ?_, ?_, ?_, hscratch, ?_, ?_, hsize⟩, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · have hh := frameWordWrite hm' (o := 40) (v := .reg .rbp) (by native_decide) (by native_decide)
    change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (reg d .rbp)) at hh
    rwa [h.step] at hh
  · have hh := frameWordWrite hm' (o := 48) (v := .bin .add .W64 (.lit 18446744073709551612) (.reg .r12))
      (by native_decide) (by native_decide)
    change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec ((-4#64) + reg d .r12)) at hh
    rwa [h.log, hpack] at hh
  · have hh := frameWordWrite hm' (o := 56)
      (v := .ite (.not (.cmp .ult .W64 (.load 1 24 8) (.lit 17))) (.lit 0) (.load 1 24 8))
      (by native_decide) (by native_decide)
    change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (if !(CmpOp.apply .ult .W64 (E.load 1 24 8) 17#64)
      then 0#64 else E.load 1 24 8)) at hh
    rw [hcmp] at hh
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hload] at hh
    exact hh
  · have hh := frameWordWrite hm' (o := 96)
      (v := .ite (.cmp .ult .W64 (.load 1 24 8) (.lit 17)) (.bin .add .W64 (.reg .r14) (.lit 32)) (.lit 8))
      (by native_decide) (by native_decide)
    change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (if CmpOp.apply .ult .W64 (E.load 1 24 8) 17#64
      then reg d .r14 + 32#64 else 8#64)) at hh
    simpa only [hcmp, h.claim, ↓reduceIte] using hh
  · have hh := frameWordWrite hm' (o := 120)
      (v := .ite (.cmp .ult .W64 (.load 1 24 8) (.lit 17))
        (.bin .add .W64 (.bin .add .W64 (.reg .r14) (.lit 32)) (.lit 16))
        (.bin .add .W64 (.lit 8) (.lit 16))) (by native_decide) (by native_decide)
    change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (if CmpOp.apply .ult .W64 (E.load 1 24 8) 17#64
      then reg d .r14 + 32#64 + 16#64 else 24#64)) at hh
    rw [hcmp, h.claim, BitVec.add_assoc] at hh
    exact hh
  · have hh := frameWordWrite hm' (o := 104) (v := .reg .r13) (by native_decide) (by native_decide)
    change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (reg d .r13)) at hh
    rwa [h.tapeReg] at hh
  · have hh := frameWordWrite hm' (o := 128) (v := .reg .r14) (by native_decide) (by native_decide)
    change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (reg d .r14)) at hh
    rwa [h.claim] at hh
  · have hh := frameWordWrite hm' (o := 208) (v := .bin .add .W64 (.reg .r14) (.lit 24)) (by native_decide) (by native_decide)
    change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (reg d .r14 + 24#64)) at hh
    rwa [h.claim] at hh
  · exact hm'.regs .r15 _ rfl
  · exact hm'.regs .r12 _ rfl
  · have hr := hm'.regs .r13
      (.bin .mul .W64 (.ite (.not (.cmp .ult .W64 (.load 1 24 8) (.lit 17))) (.lit 0) (.load 1 24 8)) (.lit 8))
      rfl
    change reg d' .r13 = (if !(CmpOp.apply .ult .W64 (E.load 1 24 8) 17#64)
      then 0#64 else E.load 1 24 8) * 8#64 at hr
    rw [hcmp] at hr
    simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hload, BitVec.ofNat_mul, Nat.mul_comm] using hr
  · exact hm'.regs .rbx _ rfl
  · refine ⟨0, frameWordWrite hm' (o := 64) (v := .lit 0) (by native_decide) (by native_decide), ?_⟩
    rw [show reg d' .rbp = 0#64 from hm'.regs .rbp _ rfl,
      show reg d' .r14 = 0#64 from hm'.regs .r14 _ rfl, xs_zero]
    rfl

end

end NativeRustcVmX64.KeccakGkr.VerifyLayer
