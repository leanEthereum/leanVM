module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.ProjInner

/-! The projection's mask loop sums all selected cubic instance weights. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (off)
open LeanVM.Protocol.Verifier

@[expose] public section

/-- The selected instance weights for one product bit, at `b6`. -/
structure Masked [Kraken.Labels] (m0 : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW)
    (p : Array EW) (s1 : TState) (j : Nat) (d : MachineData) : Prop where
  outer : PHead m0 a c p s1 j d
  sum : ewArg (reg d .rax) (reg d .rcx) (reg d .rsi) = maskedOf c.mu j

end

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}
  {k : Nat} {p : Array EW} {s1 : TState} {j i : Nat}

/-- One scan step adds the selected term and increments the mask and cubic-weight cursors. -/
theorem maskAdd (hp : Placed code k) (hpre : VerifyLayerPre a s c m0) {d : MachineData}
    (h : MaskTerm m0 a c p s1 j i d) {R : MachineState → Prop}
    (done : ∀ d', Masked m0 a c p s1 j d' →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b6Offset)⟩)
    (next : ∀ d', MaskHead m0 a c p s1 j (i + 1) d' →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b12Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b11Offset)⟩ := by
  let E := envB m0 d [] (fun _ ↦ 0) 0
  have hwf : E.WF := wf0 (pre_stack hpre) h.head.outer.core.body
  have hm : Match E bodyS d :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨h.head.outer.core.body.rsp, trivial⟩ trivial trivial trivial
  have hn : c.mu.size ≤ 16 := by simpa [NativeRustcVm.KeccakGkr.muCap] using (pre_claim hpre).2.1.1
  have hi := h.head.lt
  refine Body.blk (o' := 8) (geo_of hpre) h.head.outer.core.body hwf (blk hp b11_in_code (by decide)) e11
    (fun _ e ↦ nomatch e) hm (by decide +kernel) (hex0 (by decide +kernel)) ?_
  intro st hm' hpc hb _
  have ho := h.head.outer.keep hb (hm'.dmem_eq hwf rfl) (keepR_regs hm' (by decide +kernel) (fun _ ↦ rfl))
  have hidx : reg st.data .r8 = BitVec.ofNat 64 (8 * (i + 1)) := by
    have he : reg st.data .r8 = 8#64 + reg d .r8 := hm'.regs .r8 _ rfl
    rw [he, h.head.idx]
    bv_omega
  have hptr : reg st.data .rdi = off (cA m0) (48 + 24 * (i + 1)) := by
    have he : reg st.data .rdi = 24#64 + reg d .rdi := hm'.regs .rdi _ rfl
    rw [he, h.head.ptr]
    unfold off
    bv_omega
  have hs : ewArg (reg st.data .rax) (reg st.data .rcx) (reg st.data .rsi) = xs (muSel c.mu j) (i + 1) := by
    rw [show reg st.data .rax = reg d .rax ^^^ reg d .r9 from hm'.regs .rax _ rfl,
      show reg st.data .rcx = reg d .rcx ^^^ reg d .r10 from hm'.regs .rcx _ rfl,
      show reg st.data .rsi = reg d .rsi ^^^ reg d .r11 from hm'.regs .rsi _ rfl,
      ewArg_xor, h.head.sum, h.term, xs_succ]
  change st.pc = (if CmpOp.apply .eq .W64 (reg d .r13) (8#64 + reg d .r8)
    then Kraken.Labels.label! ".LVerifyLayer_3" else Host.addrOf (k + b11Offset + b11.length)) at hpc
  have hidx' : 8#64 + reg d .r8 = BitVec.ofNat 64 (8 * (i + 1)) := (hm'.regs .r8 _ rfl).symm.trans hidx
  rw [hidx', h.head.outer.lenMask] at hpc
  have hcmp : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (8 * c.mu.size)) (BitVec.ofNat 64 (8 * (i + 1))) =
      decide (c.mu.size = i + 1) := by
    change (BitVec.ofNat 64 (8 * c.mu.size) == BitVec.ofNat 64 (8 * (i + 1))) = _
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro he; have ht := congrArg BitVec.toNat he; simp only [BitVec.toNat_ofNat] at ht; omega
    · intro he; rw [he]
  rw [hcmp] at hpc
  by_cases hlast : c.mu.size = i + 1
  · have he : st.pc = Host.addrOf (k + b6Offset) := by
      simp only [hlast, decide_true, ↓reduceIte] at hpc
      exact hpc.trans (lbl hp b6_in_code rfl)
    obtain ⟨d', pc⟩ := st
    dsimp only at he
    subst pc
    exact done d' ⟨ho, hs.trans (by rw [masked_eq _ _ hn, hlast])⟩
  · have he : st.pc = Host.addrOf (k + b12Offset) := by
      simp only [hlast, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc] at hpc
      exact hpc
    obtain ⟨d', pc⟩ := st
    dsimp only at he
    subst pc
    exact next d' ⟨ho, hidx, hptr, (hm'.regs .rdx _ rfl).trans h.head.mask, hs, by omega⟩

/-- The scan terminates after precisely the instance-weight count. -/
theorem maskScan (hp : Placed code k) (hpre : VerifyLayerPre a s c m0) {i : Nat} {d : MachineData}
    (h : MaskHead m0 a c p s1 j i d) {R : MachineState → Prop}
    (done : ∀ d', Masked m0 a c p s1 j d' →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b6Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b12Offset)⟩ :=
  maskSelect hp hpre h fun _ ht ↦ maskAdd hp hpre ht done fun _ hn ↦ maskScan hp hpre hn done
termination_by c.mu.size - i
decreasing_by have := hn.lt; omega

/-- Select the empty sum or initialize and run the actual mask scan. -/
theorem masked (hp : Placed code k) (hpre : VerifyLayerPre a s c m0) {d : MachineData}
    (h : PHead m0 a c p s1 j d) {R : MachineState → Prop}
    (done : ∀ d', Masked m0 a c p s1 j d' →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b6Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b8Offset)⟩ := by
  let E := envB m0 d [] (fun _ ↦ 0) 0
  have hwf : E.WF := wf0 (pre_stack hpre) h.core.body
  have hm : Match E bodyS d := match_ofMachine ⟨rfl, trivial⟩ ⟨h.core.body.rsp, trivial⟩ trivial trivial trivial
  have hlen : c.mu.size ≤ 16 := by simpa [NativeRustcVm.KeccakGkr.muCap] using (pre_claim hpre).2.1.1
  have hl : E.load 0 56 8 = BitVec.ofNat 64 c.mu.size := fload8 h.core.nMu
  refine Body.blk (o' := 8) (geo_of hpre) h.core.body hwf (blk hp b8_in_code (by decide)) e8
    (fun _ e ↦ nomatch e) hm (by decide +kernel) (hex0 (by decide +kernel)) ?_
  intro st hm' hpc hb _
  have ho := h.keep hb (hm'.dmem_eq hwf rfl) (keepR_regs hm' (by decide +kernel) (fun _ ↦ rfl))
  change st.pc = (if CmpOp.apply .eq .W64 (E.load 0 56 8) 0#64
    then Kraken.Labels.label! ".LVerifyLayer_2" else Host.addrOf (k + b8Offset + b8.length)) at hpc
  rw [hl] at hpc
  by_cases hn : c.mu.size = 0
  · rw [hn] at hpc
    have he : st.pc = Host.addrOf (k + b5Offset) := hpc.trans (lbl hp b5_in_code rfl)
    obtain ⟨d', pc⟩ := st
    dsimp only at he
    subst pc
    let E' := envB m0 d' [] (fun _ ↦ 0) 0
    have hwf' : E'.WF := wf0 (pre_stack hpre) ho.core.body
    have hm₂ : Match E' bodyS d' := match_ofMachine ⟨rfl, trivial⟩ ⟨ho.core.body.rsp, trivial⟩ trivial trivial trivial
    refine Body.blk (o' := 8) (geo_of hpre) ho.core.body hwf' (blk hp b5_in_code (by decide)) e5
      (fun _ e ↦ nomatch e) hm₂ (by decide +kernel) (hex0 (by decide +kernel)) ?_
    intro st hm₃ hpc₃ hb₃ _
    have ho₃ := ho.keep hb₃ (hm₃.dmem_eq hwf' rfl) (keepR_regs hm₃ (by decide +kernel) (fun _ ↦ rfl))
    have he : st.pc = Host.addrOf (k + b6Offset) := hpc₃.trans (by rw [Nat.add_assoc]; rfl)
    have hz : ewArg (reg st.data .rax) (reg st.data .rcx) (reg st.data .rsi) = maskedOf c.mu j := by
      rw [show reg st.data .rax = 0#64 from hm₃.regs .rax _ rfl,
        show reg st.data .rcx = 0#64 from hm₃.regs .rcx _ rfl,
        show reg st.data .rsi = 0#64 from hm₃.regs .rsi _ rfl, masked_eq _ _ hlen, hn]
      rfl
    obtain ⟨d'', pc⟩ := st
    dsimp only at he
    subst pc
    exact done d'' ⟨ho₃, hz⟩
  · have hc : CmpOp.apply .eq .W64 (BitVec.ofNat 64 c.mu.size) 0#64 = false := by
      change (BitVec.ofNat 64 c.mu.size == 0#64) = false
      rw [Bool.eq_false_iff]
      change ¬ (BitVec.ofNat 64 c.mu.size == 0#64) = true
      rw [beq_iff_eq]
      intro e; have ht := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at ht
      omega
    rw [hc] at hpc
    have he : st.pc = Host.addrOf (k + b9Offset) := hpc.trans (by rw [Nat.add_assoc]; rfl)
    obtain ⟨d', pc⟩ := st
    dsimp only at he
    subst pc
    let E' := envB m0 d' [] (fun _ ↦ 0) 0
    have hwf' : E'.WF := wf0 (pre_stack hpre) ho.core.body
    have hm₂ : Match E' bodyS d' := match_ofMachine ⟨rfl, trivial⟩ ⟨ho.core.body.rsp, trivial⟩ trivial trivial trivial
    refine Body.blk (o' := 8) (geo_of hpre) ho.core.body hwf' (blk hp b9_in_code (by decide)) e9
      (fun _ e ↦ nomatch e) hm₂ (by decide +kernel) (hex0 (by decide +kernel)) ?_
    intro st hm₃ hpc₃ hb₃ _
    have ho₃ := ho.keep hb₃ (hm₃.dmem_eq hwf' rfl) (keepR_regs hm₃ (by decide +kernel) (fun _ ↦ rfl))
    have he : st.pc = Host.addrOf (k + b12Offset) := hpc₃.trans (lbl hp b12_in_code rfl)
    have hptr : reg st.data .rdi = off (cA m0) 48 :=
      (hm₃.regs .rdi _ rfl).trans (fload8 ho.core.muThird)
    have hmask : reg st.data .rdx = bitJ j := by
      have hr : reg st.data .rdx = BinOp.apply .shl .W64 1#64 (UnOp.apply .trunc .W32 (reg d' .r12)) :=
        hm₃.regs .rdx _ rfl
      rwa [ho.bit] at hr
    have hz : ewArg (reg st.data .rax) (reg st.data .rcx) (reg st.data .rsi) = xs (muSel c.mu j) 0 := by
      rw [show reg st.data .rax = 0#64 from hm₃.regs .rax _ rfl,
        show reg st.data .rcx = 0#64 from hm₃.regs .rcx _ rfl,
        show reg st.data .rsi = 0#64 from hm₃.regs .rsi _ rfl]
      rfl
    obtain ⟨d'', pc⟩ := st
    dsimp only at he
    subst pc
    exact maskScan hp hpre (i := 0) ⟨ho₃, hm₃.regs .r8 _ rfl, hptr, hmask, hz, by omega⟩ done

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
