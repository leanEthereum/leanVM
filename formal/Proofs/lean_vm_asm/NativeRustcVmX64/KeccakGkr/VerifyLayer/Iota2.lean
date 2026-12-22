module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Iota1

/-! Native ι setup selects the first or running weights, preserving the projection and segment table. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (off TStateAt)
open NativeRustcVm (EWAt EWsAt WordAt)
open LeanVM.Parameters LeanVM.Protocol.Verifier

@[expose] public section

/-- The state live through both ι loops and the three-limb comparison. -/
structure ALive (m : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW)
    (p : Array EW) (s1 : TState) (o : Nat) (d : MachineData) : Prop where
  body : Body m (wFront m) o d
  tape : TStateAt d.dmem (tA m) a s1
  prod : EWsAt d.dmem (localAddr m 2744) p.toList
  psize : p.size = productBits
  args : BackArgs m d.dmem
  step : WordAt d.dmem (localAddr m 40) (UInt64.ofBitVec (reg m .rdx))
  muPtr : WordAt d.dmem (localAddr m 96) (UInt64.ofBitVec (off (cA m) 32))
  muCount : WordAt d.dmem (localAddr m 56) (UInt64.ofNat c.mu.size)
  seg : EWsAt d.dmem (localAddr m 456) (segK m c).toList
  pointPtr : reg d .r13 = off (cA m) 424
  accHi : ∃ w, WordAt d.dmem (localAddr m 64) w ∧
    ewArg (reg d .rbp) (reg d .r14) w.toBitVec = projectedOf c.mu p

end

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}
  {k : Nat} {p : Array EW} {s1 : TState}

omit [Host] in
/-- Preserve the live data with the point-count spill free for the first ι multiplication. -/
theorem ALive.keep {o o' : Nat} {d d' : MachineData} (h : ALive m0 a c p s1 o d)
    (hb : Body m0 (wFront m0) o' d') (ht : TStateAt d'.dmem (tA m0) a s1)
    (h₁ : FrSame m0 d.dmem d'.dmem 40 80) (h₂ : FrSame m0 d.dmem d'.dmem 128 88)
    (h₃ : FrSame m0 d.dmem d'.dmem 456 96) (h₄ : FrSame m0 d.dmem d'.dmem 2744 1128)
    (h13 : reg d' .r13 = reg d .r13) (hbp : reg d' .rbp = reg d .rbp) (h14 : reg d' .r14 = reg d .r14)
    (hsize : (segK m0 c).size ≤ 4) : ALive m0 a c p s1 o' d' := by
  obtain ⟨w, hw, hv⟩ := h.accHi
  have hw₁ {i v} (ho : 40 ≤ i) (hi : i + 8 ≤ 120) (h : WordAt d.dmem (localAddr m0 i) v) :
      WordAt d'.dmem (localAddr m0 i) v := (h₁.sub ho hi).word h (by native_decide)
  have hw₂ {i v} (ho : 128 ≤ i) (hi : i + 8 ≤ 216) (h : WordAt d.dmem (localAddr m0 i) v) :
      WordAt d'.dmem (localAddr m0 i) v := (h₂.sub ho hi).word h (by native_decide)
  refine ⟨hb, ht, h₄.ews h.prod (by rw [Array.length_toList, h.psize]; native_decide), h.psize,
    ⟨hw₁ (by native_decide) (by native_decide) h.args.oldWeights, hw₁ (by native_decide) (by native_decide) h.args.tape,
      hw₁ (by native_decide) (by native_decide) h.args.scratch, hw₂ (by native_decide) (by native_decide) h.args.claim,
      hw₂ (by native_decide) (by native_decide) h.args.weights, hw₂ (by native_decide) (by native_decide) h.args.point,
      hw₂ (by native_decide) (by native_decide) h.args.mu⟩,
    hw₁ (by native_decide) (by native_decide) h.step, hw₁ (by native_decide) (by native_decide) h.muPtr, hw₁ (by native_decide) (by native_decide) h.muCount,
    h₃.ews h.seg (by rw [Array.length_toList]; omega), h13.trans h.pointPtr, ⟨w, hw₁ (by native_decide) (by native_decide) hw, ?_⟩⟩
  rwa [hbp, h14]

/-- The segment table fits the four elements zeroed by `b14`. -/
theorem segBounds (hpre : VerifyLayerPre a s c m0) : 2 ≤ (segK m0 c).size ∧ (segK m0 c).size ≤ 4 := by
  have h := pre_seg hpre
  have hs : (segPoint m0 c).size = c.point.size - packN m0 := by rw [Array.size_extract, Nat.min_self]
  rw [NativeVm.Math.Keccak.eqKernel_size, hs]
  have hl : 1 ≤ c.point.size - packN m0 := by
    change 1 ≤ c.point.size - ((reg m0 .rsi).toNat - 4)
    have := h.1
    omega
  exact ⟨show 2 ^ 1 ≤ _ from Nat.pow_le_pow_right (by decide : 0 < 2) hl,
    Nat.pow_le_pow_right (by decide : 0 < 2) h.2.1⟩

/-- The read-only round-constant table, as the blocks load it. -/
theorem rcLoadA (hpre : VerifyLayerPre a s c m0) {o : Nat} {d : MachineData}
    (hb : Body m0 (wFront m0) o d) {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Nat} (hr : r < 24) :
    (envB m0 d [(rcAddr, 192)] vars ret).load 1 (8 * r) 8 = (rcW r).toBitVec := by
  have hw : NativeRustcVm.WordsAt d.dmem rcAddr keccakRC := by
    exact hb.keep_ro hpre (wFront_outs (geo_of hpre)) (r := rcRegion) (by simp) (pre_rc hpre).1
      (by rw [NativeRustcVm.length_wordsBytes]; change 8 * 24 ≤ 192; native_decide)
  have h := hw.getElem (i := r) (by change r < 24; exact hr)
  apply load_of_wordAt
  rw [show rcW r = keccakRC[r]'(by change r < 24; exact hr) by
    unfold rcW keccakRCW
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_eq_getElem]; rfl]
  exact h

omit [Host] in
/-- Encoded byte offsets for the round-constant table are exact for the supported steps. -/
theorem rcIndex : ∀ s < 12,
    (BinOp.apply .shl .W32 (BinOp.apply .sub .W32 11#64 (BitVec.ofNat 64 s)) 3#64).toNat = 8 * (11 - s) ∧
    (BinOp.apply .shl .W32 (BinOp.apply .sub .W32 23#64 (BitVec.ofNat 64 s)) 3#64).toNat = 8 * (23 - s) := by
  native_decide

omit [Host] in
/-- Only the low four bytes of the small step counter are used in `b23`. -/
theorem stepLoad4 [Labels] {d : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hs : stepN m0 < 12) (h : WordAt d.dmem (localAddr m0 40) (UInt64.ofBitVec (reg m0 .rdx))) :
    (envB m0 d [(rcAddr, 192)] vars ret).load 0 40 4 = reg m0 .rdx := by
  let E := envB m0 d [(rcAddr, 192)] vars ret
  have e : UInt64.ofBitVec (reg m0 .rdx) = UInt64.ofNat (stepN m0) := by
    apply UInt64.toBitVec_inj.mp
    change reg m0 .rdx = BitVec.ofNat 64 (stepN m0)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e] at h
  have hb : NativeRustcVm.BytesAt E.mem0 (E.base 0 + BitVec.ofNat 64 40)
      ((NativeRustcVm.wordBytes (UInt64.ofNat (stepN m0))).take 4) := fun i hi ↦ by
    have hi' : i < 8 := by rw [List.length_take, NativeRustcVm.length_wordBytes] at hi; omega
    rw [List.getElem_take]
    exact h i hi'
  have small : ∀ n < 12, BitVec.ofInt 64 (Int.ofBytes ((NativeRustcVm.wordBytes (UInt64.ofNat n)).take 4)) =
      BitVec.ofNat 64 n := by native_decide
  rw [Env.load_of_bytesAt (n := 4) (by rw [List.length_take, NativeRustcVm.length_wordBytes]; native_decide) hb,
    small _ hs, BitVec.ofNat_toNat, BitVec.setWidth_eq]

set_option maxRecDepth 4096 in
/-- The first loop starts with the constant for segment 0 and the right scratch weights. -/
theorem firstIota (hp : Placed code k) (hpre : VerifyLayerPre a s c m0) {d : MachineData}
    (h : IotaStart m0 a c p s1 d) {R : MachineState → Prop}
    (cont : ∀ d', ALive m0 a c p s1 8 d' → reg d' .r12 = BitVec.ofNat 64 c.point.size →
      ewArg (reg d' .rcx) (reg d' .rsi) (reg d' .rdi) = bitsOf c.weights (rcW (11 - stepN m0)) →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b22Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b16Offset)⟩ := by
  let E := envB m0 d [(rcAddr, 192)] (fun _ ↦ 0) 0
  let g := geo_of hpre
  have hS := pre_step hpre
  have hwf : E.WF := wfR hpre h.core.body (r := rcRegion) (by simp [readRegions])
  have hs : E.load 0 40 8 = reg m0 .rdx := fload8 h.core.step
  have hsc : E.load 0 112 8 = sA m0 := fload8 h.core.scratch
  have hi : ((rcIdx 11 8).eval E).toNat = 8 * (11 - stepN m0) := by
    change (BinOp.apply .shl .W32 (BinOp.apply .sub .W32 11#64 (E.load 0 40 8)) 3#64).toNat = _
    rw [hs, ← show BitVec.ofNat 64 (stepN m0) = reg m0 .rdx by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]]
    exact (rcIndex _ hS).1
  have hm : Match E (fr 8 [192] [(rcL, 1)] [(rcIdx 11 8, 89)]) d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.core.body.rsp, trivial⟩ ⟨rfl, trivial⟩
      ⟨by change ((rcIdx 11 8).eval E).toNat < 89; rw [hi]; omega, trivial⟩ trivial
  let test := SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 40 8) (.load 0 40 8)) (.lit 0)
  let old : Sym := .ite test (.load 0 112 8) (.bin .add .W64 (.load 0 112 8) (.lit 38400))
  have hold : old.eval E = oldWeights m0 := by
    change (if CmpOp.apply .eq .W64 (E.load 0 40 8 &&& E.load 0 40 8) 0#64 then E.load 0 112 8
      else E.load 0 112 8 + 38400#64) = _
    rw [hs, hsc, BitVec.and_self]
    simp only [CmpOp.apply, low_W64, beq_iff_eq]
    change (if reg m0 .rdx = 0#64 then sA m0 else sA m0 + 38400#64) = oldWeights m0
    change _ = off (sA m0) (if reg m0 .rdx = 0#64 then 0 else 38400)
    split
    · exact (BitVec.add_zero _).symm
    · rfl
  obtain ⟨w, hw, ha⟩ := h.accHi
  refine Body.blk (o' := 8) g h.core.body hwf (blk hp b16_in_code (by native_decide)) e16
    (fun _ e ↦ nomatch e) hm (by native_decide) (hex0 (by native_decide)) ?_
  intro st hm' hpc hb _
  have h48 := frameWordWrite hm' (o := 48) (v := old) (by native_decide) (by native_decide)
  rw [show old.eval (envB m0 d [(rcAddr, 192)] (fun _ ↦ 0) 0) = _ from hold] at h48
  have h192 := frameWordWrite hm' (o := 192) (v := .bin .add .W64 (.load 0 112 8) (.lit 38400)) (by native_decide) (by native_decide)
  change WordAt _ _ (UInt64.ofBitVec (E.load 0 112 8 + 38400#64)) at h192
  rw [hsc] at h192
  have h200 := frameWordWrite hm' (o := 200) (v := .bin .add .W64 (.reg .r15) (.lit 416)) (by native_decide) (by native_decide)
  change WordAt _ _ (UInt64.ofBitVec (reg d .r15 + 416#64)) at h200
  rw [h.point] at h200
  have hf₁ := frSame_blk hwf hm' (by native_decide) (o := 56) (n := 80) (by native_decide) (by native_decide)
  have hf₂ := frSame_blk hwf hm' (by native_decide) (o := 208) (n := 3664) (by native_decide) (by native_decide)
  have hw' := (hf₁.sub (n' := 8) (by native_decide) (by native_decide)).word hw (by native_decide)
  have hsize := (segBounds hpre).2
  have hl : ALive m0 a c p s1 8 st.data := by
    refine ⟨hb, tape_blk hpre hwf hm' (by native_decide) (by native_decide) h.core.ts,
      (hf₂.sub (n' := 1128) (by native_decide) (by native_decide)).ews h.core.prod (by rw [Array.length_toList, h.core.psize]; native_decide),
      h.core.psize, ⟨h48, ?_, ?_, ?_, h192, h200, ?_⟩, ?_, ?_, ?_,
      (hf₂.sub (n' := 96) (by native_decide) (by native_decide)).ews h.seg (by rw [Array.length_toList]; omega),
      (hm'.regs .r13 _ rfl).trans h.pointPtr, ⟨w, hw', ?_⟩⟩
    · exact (hf₁.sub (n' := 8) (by native_decide) (by native_decide)).word h.core.tape (by native_decide)
    · exact (hf₁.sub (n' := 8) (by native_decide) (by native_decide)).word h.core.scratch (by native_decide)
    · exact (hf₁.sub (n' := 8) (by native_decide) (by native_decide)).word h.core.claim (by native_decide)
    · exact (hf₂.sub (n' := 8) (by native_decide) (by native_decide)).word h.core.muHdr (by native_decide)
    · exact (frSame_blk hwf hm' (by native_decide) (o := 40) (n := 8) (by native_decide) (by native_decide)).word h.core.step (by native_decide)
    · exact (hf₁.sub (n' := 8) (by native_decide) (by native_decide)).word h.core.mu (by native_decide)
    · exact (hf₁.sub (n' := 8) (by native_decide) (by native_decide)).word h.core.nMu (by native_decide)
    · rw [show reg st.data .rbp = reg d .rbp from hm'.regs .rbp _ rfl, show reg st.data .r14 = reg d .r14 from hm'.regs .r14 _ rfl]
      exact ha
  have h12 := (hm'.regs .r12 _ rfl).trans h.pointLen
  have hr : reg st.data .rax = (rcW (11 - stepN m0)).toBitVec := by
    have e : reg st.data .rax = E.load 1 (0 + ((rcIdx 11 8).eval E).toNat) 8 := hm'.regs .rax _ rfl
    rw [e, hi, Nat.zero_add]
    exact rcLoadA hpre h.core.body (by omega)
  have hptr : reg st.data .rdx = off (oldWeights m0) 16 := by
    have e : reg st.data .rdx = (if test.eval E then E.load 0 112 8 + 16#64
      else (E.load 0 112 8 + 38400#64) + 16#64) := hm'.regs .rdx _ rfl
    rw [e, ← hold]
    cases htest : test.eval E <;> simp only [old, Sym.eval, htest, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hz : ewArg (reg st.data .rcx) (reg st.data .rsi) (reg st.data .rdi) = xs (bitSel c.weights (rcW (11 - stepN m0))) 0 := by
    rw [show reg st.data .rcx = 0#64 from hm'.regs .rcx _ rfl, show reg st.data .rsi = 0#64 from hm'.regs .rsi _ rfl,
      show reg st.data .rdi = 0#64 from hm'.regs .rdi _ rfl]
    rfl
  have ee : st.pc = Host.addrOf (k + b20Offset) := hpc.trans (lbl hp b20_in_code rfl)
  obtain ⟨d', pc⟩ := st
  dsimp only at ee
  subst pc
  refine iotaScan false hp hpre hl.body (i := 0) (by omega) (by native_decide) hr (hm'.regs .r8 _ rfl) hptr hz
    fun d'' hb' hm' hk hsum ↦ ?_
  refine cont d'' (hl.keep hb' (hm' ▸ hl.tape) (by rw [hm']; exact FrSame.refl _ _ _)
    (by rw [hm']; exact FrSame.refl _ _ _) (by rw [hm']; exact FrSame.refl _ _ _)
    (by rw [hm']; exact FrSame.refl _ _ _) (hk .r13 (by simp [outerRegs]))
    (hk .rbp (by simp [outerRegs])) (hk .r14 (by simp [outerRegs])) hsize)
    ((hk .r12 (by simp [outerRegs])).trans h12) hsum

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
