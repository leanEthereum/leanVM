module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Proj

/-! The projection's inner loop visits one cubic weight per mask word. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVm.Transcript (off)
open LeanVM.Protocol.Verifier

@[expose] public section

/-- The mask scan's index and cubic prefix sum, after `i` weights. -/
structure MaskHead [Kraken.Labels] (m0 : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW)
    (p : Array EW) (s1 : TState) (j i : Nat) (d : MachineData) : Prop where
  outer : PHead m0 a c p s1 j d
  idx : reg d .r8 = BitVec.ofNat 64 (8 * i)
  ptr : reg d .rdi = off (cA m0) (48 + 24 * i)
  mask : reg d .rdx = bitJ j
  sum : ewArg (reg d .rax) (reg d .rcx) (reg d .rsi) = xs (muSel c.mu j) i
  lt : i < c.mu.size

/-- The term selected by the current mask, just before the inner loop XORs it in. -/
structure MaskTerm [Kraken.Labels] (m0 : MachineData) (a : NativeRustcVm.Region) (c : KeccakClaimW)
    (p : Array EW) (s1 : TState) (j i : Nat) (d : MachineData) : Prop where
  head : MaskHead m0 a c p s1 j i d
  term : ewArg (reg d .r9) (reg d .r10) (reg d .r11) = muSel c.mu j i

/-- Registers of the outer loop preserved by the mask scan. -/
def outerRegs : List Reg64 := [.r15, .r12, .r13, .rbx, .rbp, .r14]

/-- The inner loop's live registers, excluding the selected term. -/
def maskRegs : List Reg64 := outerRegs ++ [.r8, .rdi, .rdx, .rax, .rcx, .rsi]

/-- A symbolic block leaves each listed register unchanged. -/
def keepR (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

end

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}
  {k : Nat} {p : Array EW} {s1 : TState} {j i : Nat}

theorem keepR_regs {env : Env} {S : SState} {d d' : MachineData} (hm : Match env S d')
    {rs : List Reg64} (h : keepR S rs = true) (henv : ∀ r, env.regs r = reg d r) :
    ∀ r ∈ rs, reg d' r = reg d r := fun r hr ↦
  (hm.regs r (.reg r) (by simpa using List.all_eq_true.mp h r hr)).trans (henv r)

theorem PHead.keep {d d' : MachineData} (h : PHead m0 a c p s1 j d)
    (hb : Body m0 (wFront m0) 8 d') (hm : d'.dmem = d.dmem)
    (hr : ∀ r ∈ outerRegs, reg d' r = reg d r) : PHead m0 a c p s1 j d' := by
  obtain ⟨w, hw, hv⟩ := h.accHi
  refine ⟨⟨hb, hm ▸ h.core.ts, hm ▸ h.core.prod, hm ▸ h.core.step, hm ▸ h.core.pack,
    hm ▸ h.core.nMu, hm ▸ h.core.mu, hm ▸ h.core.muThird, hm ▸ h.core.tape, hm ▸ h.core.scratch,
    hm ▸ h.core.claim, hm ▸ h.core.muHdr, h.core.psize⟩, ?_, ?_, ?_, ?_, ⟨w, hm ▸ hw, ?_⟩, h.lt⟩
  · rw [hr .r15 (by simp [outerRegs])]; exact h.offProduct
  · rw [hr .r12 (by simp [outerRegs])]; exact h.bit
  · rw [hr .r13 (by simp [outerRegs])]; exact h.lenMask
  · rw [hr .rbx (by simp [outerRegs])]; exact h.table
  · rw [hr .rbp (by simp [outerRegs]), hr .r14 (by simp [outerRegs])]; exact hv

theorem MaskHead.keep {d d' : MachineData} (h : MaskHead m0 a c p s1 j i d)
    (hb : Body m0 (wFront m0) 8 d') (hm : d'.dmem = d.dmem)
    (hr : ∀ r ∈ maskRegs, reg d' r = reg d r) : MaskHead m0 a c p s1 j i d' := by
  refine ⟨h.outer.keep hb hm (fun r h ↦ hr r (List.mem_append_left _ h)), ?_, ?_, ?_, ?_, h.lt⟩
  · rw [hr .r8 (by simp [maskRegs])]; exact h.idx
  · rw [hr .rdi (by simp [maskRegs])]; exact h.ptr
  · rw [hr .rdx (by simp [maskRegs])]; exact h.mask
  · rw [hr .rax (by simp [maskRegs]), hr .rcx (by simp [maskRegs]), hr .rsi (by simp [maskRegs])]
    exact h.sum

/-- One selector iteration, leaving the term in R9–R11 at the XOR block. -/
theorem maskSelect (hp : Placed code k) (hpre : VerifyLayerPre a s c m0) {d : MachineData}
    (h : MaskHead m0 a c p s1 j i d) {R : MachineState → Prop}
    (cont : ∀ d', MaskTerm m0 a c p s1 j i d' →
      Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + b11Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + b12Offset)⟩ := by
  let E := envB m0 d [(projectAddr, 128)] (fun _ ↦ 0) 0
  have hlen : c.mu.size ≤ 16 := by
    simpa [NativeRustcVm.KeccakGkr.muCap] using (pre_claim hpre).2.1.1
  have hi := h.lt
  have hwf : E.WF := wfR hpre h.outer.core.body (r := projectRegion) (by simp [readRegions])
  have hm : Match E projS d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.outer.core.body.rsp, trivial⟩ trivial
      ⟨by change (reg d .r8).toNat < 121; rw [h.idx, BitVec.toNat_ofNat]; omega, trivial⟩
      ⟨by change reg d .rbx = projectAddr + 0#64; rw [BitVec.add_zero, h.outer.table], trivial⟩
  let masked := BinOp.apply .and .W64 (rmfeProjectW.getD i 0).toBitVec (bitJ j)
  have hval : BinOp.apply .and .W64 (E.load 1 (0 + (reg d .r8).toNat) 8) (reg d .rdx) = masked := by
    rw [h.idx, h.mask, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.zero_add]
    rw [projLoad hpre (wFront_outs (geo_of hpre)) h.outer.core.body (by omega)]
  have hbit : CmpOp.apply .eq .W64 masked 0#64 = !testBitW (rmfeProjectW.getD i 0) j :=
    projBit i (by omega) j h.outer.lt
  refine Body.blk (o' := 8) (geo_of hpre) h.outer.core.body hwf (blk hp b12_in_code (by decide)) e12
    (fun _ e ↦ nomatch e) hm (by decide +kernel) (hex0 (by decide +kernel)) ?_
  intro st hm' hpc hb _
  have hin := h.keep hb (hm'.dmem_eq hwf rfl) (keepR_regs hm' (by decide +kernel) (fun _ ↦ rfl))
  change st.pc = (if CmpOp.apply .eq .W64
    (BinOp.apply .and .W64 (E.load 1 (0 + (reg d .r8).toNat) 8) (reg d .rdx)) 0#64
    then Kraken.Labels.label! ".LVerifyLayer_6" else Host.addrOf (k + b12Offset + b12.length)) at hpc
  rw [hval, hbit] at hpc
  cases hsel : testBitW (rmfeProjectW.getD i 0) j with
  | false =>
    rw [hsel] at hpc
    have he : st.pc = Host.addrOf (k + b11Offset) := hpc.trans (lbl hp b11_in_code rfl)
    have hz : masked = 0#64 := eq0 (hbit.trans (by rw [hsel]; rfl))
    have h9 : reg st.data .r9 = masked := (hm'.regs .r9 _ rfl).trans hval
    have h10 : reg st.data .r10 = masked := (hm'.regs .r10 _ rfl).trans hval
    have h11 : reg st.data .r11 = masked := (hm'.regs .r11 _ rfl).trans hval
    have ht : ewArg (reg st.data .r9) (reg st.data .r10) (reg st.data .r11) = muSel c.mu j i := by
      rw [h9, h10, h11, hz, muSel, hsel]
      rfl
    obtain ⟨d', pc⟩ := st
    dsimp only at he
    subst pc
    exact cont d' ⟨hin, ht⟩
  | true =>
    rw [hsel] at hpc
    have he : st.pc = Host.addrOf (k + b13Offset) := hpc.trans (by rw [Nat.add_assoc]; rfl)
    obtain ⟨d', pc⟩ := st
    dsimp only at he
    subst pc
    let b := off (cA m0) (32 + 24 * i)
    let E' := envB m0 d' [(b, 24)] (fun _ ↦ 0) 0
    have hbN : b.toNat = (cA m0).toNat + (32 + 24 * i) := (geo_of hpre).ca (by omega)
    have hwf' : E'.WF := wfSub hpre hin.outer.core.body (by rw [hbN]; omega) (by rw [hbN]; omega)
    have hm₂ : Match E' (tripleS .rdi) d' :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hin.outer.core.body.rsp, trivial⟩ trivial trivial
        ⟨by change reg d' .rdi = b + 16#64
            rw [hin.ptr]; dsimp [b, off]; bv_omega, trivial⟩
    refine Body.blk (o' := 8) (geo_of hpre) hin.outer.core.body hwf' (blk hp b13_in_code (by decide)) e13
      (fun _ e ↦ nomatch e) hm₂ (by decide +kernel) (hex0 (by decide +kernel)) ?_
    intro st hm₃ hpc₃ hb₃ _
    have hi₃ := hin.keep hb₃ (hm₃.dmem_eq hwf' rfl) (keepR_regs hm₃ (by decide +kernel) (fun _ ↦ rfl))
    have he : st.pc = Host.addrOf (k + b11Offset) := hpc₃.trans (lbl hp b11_in_code rfl)
    have hu := (hin.outer.core.body.claim_first hpre).2.1.2.2.getElem (i := i) (by simpa using hi)
    have hx : NativeRustcVm.EWAt d'.dmem b (c.mu.getD i 0) := by
      have e : NativeRustcVm.KeccakGkr.off (cA m0) NativeRustcVm.KeccakGkr.muOff + 8#64 +
          BitVec.ofNat 64 (24 * i) = b := by
        dsimp [b, off, NativeRustcVm.KeccakGkr.off, NativeRustcVm.KeccakGkr.muOff]
        bv_omega
      rw [e, Array.getElem_toList] at hu
      simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi] using hu
    rw [NativeRustcVm.ewAt_iff] at hx
    have h9 : reg st.data .r9 = (c.mu.getD i 0).c0.toBitVec :=
      (hm₃.regs .r9 _ rfl).trans (load_of_wordAt (env := E') (r := 1) (o := 0)
        (by change NativeRustcVm.WordAt d'.dmem (b + 0#64) _; rw [BitVec.add_zero]; exact hx.1))
    have h10 : reg st.data .r10 = (c.mu.getD i 0).c1.toBitVec :=
      (hm₃.regs .r10 _ rfl).trans (load_of_wordAt (env := E') (r := 1) (o := 8) hx.2.1)
    have h11 : reg st.data .r11 = (c.mu.getD i 0).c2.toBitVec :=
      (hm₃.regs .r11 _ rfl).trans (load_of_wordAt (env := E') (r := 1) (o := 16) hx.2.2)
    have ht : ewArg (reg st.data .r9) (reg st.data .r10) (reg st.data .r11) = muSel c.mu j i := by
      rw [h9, h10, h11, ewArg_ew, muSel, hsel, sel_true]
    obtain ⟨d'', pc⟩ := st
    dsimp only at he
    subst pc
    exact cont d'' ⟨hi₃, ht⟩

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
