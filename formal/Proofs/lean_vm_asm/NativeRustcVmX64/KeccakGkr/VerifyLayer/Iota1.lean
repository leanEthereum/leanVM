module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.IotaDefs

/-! Both ι scans have the same four-block loop, differing only in branch targets. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (off TStateAt)
open LeanVM.Protocol.Verifier
open NativeRustcVm.KeccakGkr (scratchBytes)

@[expose] public section

abbrev scanHead (second : Bool) : Nat := if second then b27Offset else b20Offset
abbrev scanDone (second : Bool) : Nat := if second then b29Offset else b22Offset

end

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData} {k : Nat}

private abbrev testB (q : Bool) := if q then b27 else b20
private abbrev loadB (q : Bool) := if q then b25 else b18
private abbrev zeroB (q : Bool) := if q then b28 else b21
private abbrev addB (q : Bool) := if q then b26 else b19
private abbrev loadOff (q : Bool) := if q then b25Offset else b18Offset
private abbrev zeroOff (q : Bool) := if q then b28Offset else b21Offset
private abbrev addOff (q : Bool) := if q then b26Offset else b19Offset
private abbrev loadL (q : Bool) : Label := if q then ".LVerifyLayer_16" else ".LVerifyLayer_11"
private abbrev addL (q : Bool) : Label := if q then ".LVerifyLayer_17" else ".LVerifyLayer_12"
private abbrev doneL (q : Bool) : Label := if q then ".LVerifyLayer_20" else ".LVerifyLayer_15"
private abbrev outS (b : List Directive) (S : SState) : SState := ((exec b S).getD (S, .fall)).1

private theorem keepOuter {env : Env} {S : SState} {d d' d0 : MachineData} (hm : Match env S d')
    (hr : keepR S outerRegs = true) (he : ∀ r, env.regs r = reg d r)
    (hk : ∀ r ∈ outerRegs, reg d r = reg d0 r) : ∀ r ∈ outerRegs, reg d' r = reg d0 r :=
  fun r h ↦ (keepR_regs hm hr he r h).trans (hk r h)

/-- Geometry of the current cubic element in the appropriate scratch weight region. -/
private theorem scanWF (hpre : VerifyLayerPre a s c m0) {d : MachineData}
    (hb : Body m0 (wFront m0) 8 d) {i : Nat} (hi : i < 64) :
    (envB m0 d [(off (oldWeights m0) (24 * i), 24)] (fun _ ↦ 0) 0).WF := by
  have g := geo_of hpre
  let w := if reg m0 .rdx = 0 then 0 else 38400
  have hw : w = 0 ∨ w = 38400 := by dsimp [w]; split <;> simp
  have hbase : (off (oldWeights m0) (24 * i)).toNat = (sA m0).toNat + (w + 24 * i) := by
    change (off (off (sA m0) w) (24 * i)).toNat = _
    rw [NativeRustcVm.Transcript.off_off]
    exact g.sa (by omega)
  have hs := g.hs; have hss := g.hss; have hN := g.hN; have ht := g.top; have hfb := g.fbN
  have hok := areas_ok (pre_areas hpre) (r := ⟨sA m0, lit% scratchBytes⟩)
    (.inl (by simp [NativeRustcVm.KeccakGkr.scratchBytes]))
  refine wf1 (pre_stack hpre) hb (fun j hj ↦ ?_) (by
    change (off (oldWeights m0) (24 * i)).toNat + 24 ≤ 2 ^ 64
    rw [hbase]; omega) ?_
  · change j < 24 at hj
    change (d.dmem.get? (off (off (oldWeights m0) (24 * i)) j)).isSome = true
    rw [NativeRustcVm.Transcript.off_off]
    change (d.dmem.get? (off (off (sA m0) w) (24 * i + j))).isSome = true
    rw [NativeRustcVm.Transcript.off_off]
    exact hb.fr.kept _ (hok.1 _ (by change w + (24 * i + j) < lit% scratchBytes; omega))
  · change NativeRustcVm.Apart (stackBelow m0 frameBytes) 3928 (off (oldWeights m0) (24 * i)) 24
    unfold NativeRustcVm.Apart
    rw [hfb, hbase]
    omega

private theorem scanTerm (q : Bool) (hp : Placed code k) (hpre : VerifyLayerPre a s c m0)
    {d : MachineData} (hb : Body m0 (wFront m0) 8 d) {r i : Nat} (hr : r < 24) (hi : i < 64)
    (hR : reg d .rax = (rcW r).toBitVec) (hI : reg d .r8 = BitVec.ofNat 64 i)
    (hP : reg d .rdx = off (oldWeights m0) (16 + 24 * i)) {R : MachineState → Prop}
    (cont : ∀ d', Body m0 (wFront m0) 8 d' → d'.dmem = d.dmem →
      (∀ r ∈ maskRegs ++ [.rdx], reg d' r = reg d r) →
      ewArg (reg d' .r9) (reg d' .r10) (reg d' .r11) = bitSel c.weights (rcW r) i →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + addOff q)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + scanHead q)⟩ := by
  let E := envB m0 d [] (fun _ ↦ 0) 0
  let g := geo_of hpre
  have hwf : E.WF := wf0 (pre_stack hpre) hb
  have hm : Match E bodyS d := match_ofMachine ⟨rfl, trivial⟩ ⟨hb.rsp, trivial⟩ trivial trivial trivial
  have hk : (testB q).IsInfixAt Host.prog (k + scanHead q) := by
    cases q
    · exact blk hp b20_in_code (by decide)
    · exact blk hp b27_in_code (by decide)
  have he : exec (testB q) bodyS = some (outS (testB q) bodyS, .cond (.cmp .bit .W64 (.reg .rax) (.reg .r8)) (loadL q)) := by
    cases q <;> decide +kernel
  refine Body.blk (o' := 8) g hb hwf hk he (fun _ e ↦ nomatch e) hm
    (by cases q <;> decide +kernel) (hex0 (by cases q <;> decide +kernel)) ?_
  intro st hm' hpc hb' _
  have hmem := hm'.dmem_eq hwf (by cases q <;> rfl)
  have hkeep := keepR_regs hm' (rs := maskRegs ++ [.rdx]) (by cases q <;> decide +kernel) (fun _ ↦ rfl)
  change st.pc = (if CmpOp.apply .bit .W64 (reg d .rax) (reg d .r8)
    then Labels.label (loadL q) else Host.addrOf (k + scanHead q + (testB q).length)) at hpc
  rw [hR, hI, rcBit r hr i hi] at hpc
  cases hs : testBitW (rcW r) i with
  | false =>
    rw [hs] at hpc
    have e : st.pc = Host.addrOf (k + zeroOff q) := hpc.trans (by cases q <;> rw [Nat.add_assoc] <;> rfl)
    obtain ⟨d', pc⟩ := st
    dsimp only at e
    subst pc
    let E' := envB m0 d' [] (fun _ ↦ 0) 0
    have hwf' : E'.WF := wf0 (pre_stack hpre) hb'
    have hm₂ : Match E' bodyS d' := match_ofMachine ⟨rfl, trivial⟩ ⟨hb'.rsp, trivial⟩ trivial trivial trivial
    have hk' : (zeroB q).IsInfixAt Host.prog (k + zeroOff q) := by
      cases q
      · exact blk hp b21_in_code (by decide)
      · exact blk hp b28_in_code (by decide)
    have he' : exec (zeroB q) bodyS = some (outS (zeroB q) bodyS, .jump (addL q)) := by cases q <;> decide +kernel
    refine Body.blk (o' := 8) g hb' hwf' hk' he' (fun _ e ↦ nomatch e) hm₂
      (by cases q <;> decide +kernel) (hex0 (by cases q <;> decide +kernel)) ?_
    intro st hm₃ hpc₃ hb₃ _
    have e : st.pc = Host.addrOf (k + addOff q) := hpc₃.trans (by
      cases q
      · exact lbl hp b19_in_code rfl
      · exact lbl hp b26_in_code rfl)
    have hkeep' := keepR_regs hm₃ (rs := maskRegs ++ [.rdx]) (by cases q <;> decide +kernel) (fun _ ↦ rfl)
    have hz : ewArg (reg st.data .r9) (reg st.data .r10) (reg st.data .r11) = bitSel c.weights (rcW r) i := by
      rw [show reg st.data .r9 = 0#64 from hm₃.regs .r9 (.lit 0) (by cases q <;> rfl),
        show reg st.data .r10 = 0#64 from hm₃.regs .r10 (.lit 0) (by cases q <;> rfl),
        show reg st.data .r11 = 0#64 from hm₃.regs .r11 (.lit 0) (by cases q <;> rfl), bitSel, hs]
      rfl
    obtain ⟨d'', pc⟩ := st
    dsimp only at e
    subst pc
    exact cont d'' hb₃ ((hm₃.dmem_eq hwf' (by cases q <;> rfl)).trans hmem)
      (fun r hr ↦ (hkeep' r hr).trans (hkeep r hr)) hz
  | true =>
    rw [hs] at hpc
    have e : st.pc = Host.addrOf (k + loadOff q) := hpc.trans (by
      cases q
      · exact lbl hp b18_in_code rfl
      · exact lbl hp b25_in_code rfl)
    obtain ⟨d', pc⟩ := st
    dsimp only at e
    subst pc
    let b := off (oldWeights m0) (24 * i)
    let E' := envB m0 d' [(b, 24)] (fun _ ↦ 0) 0
    have hwf' : E'.WF := scanWF hpre hb' hi
    have hm₂ : Match E' (tripleS .rdx) d' :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb'.rsp, trivial⟩ trivial trivial
        ⟨by change reg d' .rdx = b + 16#64
            rw [hkeep .rdx (by simp), hP]; dsimp [b, off]; bv_omega, trivial⟩
    have hk' : (loadB q).IsInfixAt Host.prog (k + loadOff q) := by
      cases q
      · exact blk hp b18_in_code (by decide)
      · exact blk hp b25_in_code (by decide)
    have he' : exec (loadB q) (tripleS .rdx) = some (outS (loadB q) (tripleS .rdx), .fall) := by cases q <;> decide +kernel
    refine Body.blk (o' := 8) g hb' hwf' hk' he' (fun _ e ↦ nomatch e) hm₂
      (by cases q <;> decide +kernel) (hex0 (by cases q <;> decide +kernel)) ?_
    intro st hm₃ hpc₃ hb₃ _
    have e : st.pc = Host.addrOf (k + addOff q) := hpc₃.trans (by cases q <;> rw [Nat.add_assoc] <;> rfl)
    have hkeep' := keepR_regs hm₃ (rs := maskRegs ++ [.rdx]) (by cases q <;> decide +kernel) (fun _ ↦ rfl)
    have hw := hb'.oldWeights hpre
    have iw : i < c.weights.size := by rw [hw.1]; change i < 1600; omega
    have v := hw.2.getElem (i := i) (by simpa using iw)
    have hv : NativeRustcVm.EWAt d'.dmem b (c.weights.getD i 0) := by
      rw [Array.getElem_toList] at v
      simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem iw] using v
    rw [NativeRustcVm.ewAt_iff] at hv
    have h9 : reg st.data .r9 = (c.weights.getD i 0).c0.toBitVec :=
      (hm₃.regs .r9 (.load 1 0 8) (by cases q <;> rfl)).trans (load_of_wordAt (env := E') (r := 1) (o := 0)
        (by change NativeRustcVm.WordAt d'.dmem (b + 0#64) _; rw [BitVec.add_zero]; exact hv.1))
    have h10 : reg st.data .r10 = (c.weights.getD i 0).c1.toBitVec :=
      (hm₃.regs .r10 (.load 1 8 8) (by cases q <;> rfl)).trans (load_of_wordAt (env := E') hv.2.1)
    have h11 : reg st.data .r11 = (c.weights.getD i 0).c2.toBitVec :=
      (hm₃.regs .r11 (.load 1 16 8) (by cases q <;> rfl)).trans (load_of_wordAt (env := E') hv.2.2)
    have hv' : ewArg (reg st.data .r9) (reg st.data .r10) (reg st.data .r11) = bitSel c.weights (rcW r) i := by
      rw [h9, h10, h11, ewArg_ew, bitSel, hs, sel_true]
    obtain ⟨d'', pc⟩ := st
    dsimp only at e
    subst pc
    exact cont d'' hb₃ ((hm₃.dmem_eq hwf' (by cases q <;> rfl)).trans hmem)
      (fun r hr ↦ (hkeep' r hr).trans (hkeep r hr)) hv'

/-- Either scanner consumes precisely 64 bits and returns the model's selected-weight sum. -/
theorem iotaScan (q : Bool) (hp : Placed code k) (hpre : VerifyLayerPre a s c m0)
    {d : MachineData} (hb : Body m0 (wFront m0) 8 d) {r i : Nat} (hr : r < 24) (hi : i < 64)
    (hR : reg d .rax = (rcW r).toBitVec) (hI : reg d .r8 = BitVec.ofNat 64 i)
    (hP : reg d .rdx = off (oldWeights m0) (16 + 24 * i))
    (hA : ewArg (reg d .rcx) (reg d .rsi) (reg d .rdi) = xs (bitSel c.weights (rcW r)) i)
    {R : MachineState → Prop}
    (cont : ∀ d', Body m0 (wFront m0) 8 d' → d'.dmem = d.dmem →
      (∀ r ∈ outerRegs, reg d' r = reg d r) →
      ewArg (reg d' .rcx) (reg d' .rsi) (reg d' .rdi) = bitsOf c.weights (rcW r) →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + scanDone q)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + scanHead q)⟩ := by
  refine scanTerm q hp hpre hb hr hi hR hI hP fun d' hb' hm' hk ht ↦ ?_
  let E := envB m0 d' [] (fun _ ↦ 0) 0
  have hwf : E.WF := wf0 (pre_stack hpre) hb'
  have hm : Match E bodyS d' := match_ofMachine ⟨rfl, trivial⟩ ⟨hb'.rsp, trivial⟩ trivial trivial trivial
  have hk' : (addB q).IsInfixAt Host.prog (k + addOff q) := by
    cases q
    · exact blk hp b19_in_code (by decide)
    · exact blk hp b26_in_code (by decide)
  have he : exec (addB q) bodyS = some (outS (addB q) bodyS,
      .cond (.cmp .eq .W64 (.bin .add .W64 (.reg .r8) (.lit 1)) (.lit 64)) (doneL q)) := by cases q <;> decide +kernel
  refine Body.blk (o' := 8) (geo_of hpre) hb' hwf hk' he (fun _ e ↦ nomatch e) hm
    (by cases q <;> decide +kernel) (hex0 (by cases q <;> decide +kernel)) ?_
  intro st hm₂ hpc hb₂ _
  have hmem := (hm₂.dmem_eq hwf (by cases q <;> rfl)).trans hm'
  have hkeep := keepOuter hm₂ (by cases q <;> decide +kernel) (fun _ ↦ rfl)
    (fun r hr ↦ hk r (by exact List.mem_append_left _ (List.mem_append_left _ hr)))
  have h8 : reg d' .r8 = BitVec.ofNat 64 i := (hk .r8 (by simp [maskRegs])).trans hI
  have hdx : reg d' .rdx = off (oldWeights m0) (16 + 24 * i) := (hk .rdx (by simp)).trans hP
  have hidx : reg st.data .r8 = BitVec.ofNat 64 (i + 1) := by
    have e : reg st.data .r8 = reg d' .r8 + 1#64 := hm₂.regs .r8 (.bin .add .W64 (.reg .r8) (.lit 1)) (by cases q <;> rfl)
    rw [e, h8, BitVec.ofNat_add]
  have hA' : ewArg (reg st.data .rcx) (reg st.data .rsi) (reg st.data .rdi) = xs (bitSel c.weights (rcW r)) (i + 1) := by
    have h1 : reg st.data .rcx = reg d' .rcx ^^^ reg d' .r9 := hm₂.regs .rcx (.bin .xor .W64 (.reg .rcx) (.reg .r9)) (by cases q <;> rfl)
    have h2 : reg st.data .rsi = reg d' .rsi ^^^ reg d' .r10 := hm₂.regs .rsi (.bin .xor .W64 (.reg .rsi) (.reg .r10)) (by cases q <;> rfl)
    have h3 : reg st.data .rdi = reg d' .rdi ^^^ reg d' .r11 := hm₂.regs .rdi (.bin .xor .W64 (.reg .rdi) (.reg .r11)) (by cases q <;> rfl)
    rw [h1, h2, h3, ewArg_xor, ht, hk .rcx (by simp [maskRegs]), hk .rsi (by simp [maskRegs]),
      hk .rdi (by simp [maskRegs]), hA, xs_succ]
  change st.pc = (if CmpOp.apply .eq .W64 (reg d' .r8 + 1#64) 64#64
    then Labels.label (doneL q) else Host.addrOf (k + addOff q + (addB q).length)) at hpc
  rw [h8, ← BitVec.ofNat_add] at hpc
  by_cases hend : i + 1 = 64
  · rw [hend] at hpc
    have e : st.pc = Host.addrOf (k + scanDone q) := hpc.trans (by
      cases q
      · exact lbl hp b22_in_code rfl
      · exact lbl hp b29_in_code rfl)
    obtain ⟨d'', pc⟩ := st
    dsimp only at e
    subst pc
    exact cont d'' hb₂ hmem hkeep (hA'.trans (by rw [bits_eq, hend]))
  · have hc : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (i + 1)) 64#64 = false := by
      change (BitVec.ofNat 64 (i + 1) == 64#64) = false
      rw [Bool.eq_false_iff]
      change ¬ (BitVec.ofNat 64 (i + 1) == 64#64) = true
      rw [beq_iff_eq]
      intro eq; have hN := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat] at hN; omega
    rw [hc] at hpc
    have e : st.pc = Host.addrOf (k + scanHead q) := hpc.trans (by cases q <;> rw [Nat.add_assoc] <;> rfl)
    have hptr : reg st.data .rdx = off (oldWeights m0) (16 + 24 * (i + 1)) := by
      have e : reg st.data .rdx = 24#64 + reg d' .rdx := hm₂.regs .rdx (.bin .add .W64 (.lit 24) (.reg .rdx)) (by cases q <;> rfl)
      rw [e, hdx]
      unfold off
      bv_omega
    have hrc : reg st.data .rax = (rcW r).toBitVec :=
      (hm₂.regs .rax (.reg .rax) (by cases q <;> rfl)).trans ((hk .rax (by simp [maskRegs])).trans hR)
    obtain ⟨d'', pc⟩ := st
    dsimp only at e
    subst pc
    exact iotaScan q hp hpre hb₂ hr (by omega) hrc hidx hptr hA' fun d₃ hb₃ hm₃ hk₃ ha₃ ↦
      cont d₃ hb₃ (hm₃.trans hmem) (fun r hr ↦ (hk₃ r hr).trans (hkeep r hr)) ha₃
termination_by 64 - i
decreasing_by omega

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
