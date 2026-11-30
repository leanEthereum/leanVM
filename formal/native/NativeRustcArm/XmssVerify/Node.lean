module

public import NativeRustcArm.Code.Common.Finalize.Names
public import NativeRustcArm.Code.Common.Memcpy.Names
public import NativeRustcArm.Code.Common.Update.Names

public import NativeRustcArm.XmssVerify.Calls
meta import NativeRustcArm.Code.Xmss.XmssVerify
public meta import NativeRustcArm.XmssVerify.Parse

/-!
# `xmss_verify`: a Merkle node's hash

The calls of the inlined `node`/`th` of a path step, the same on both layers (blocks 6 to 10 on
the bottom layer, 16 to 20 on the top, `b17` to `b20` the same blocks as `b7` to `b10`): from a
new hasher at `2960` (the frame's offsets), `update` with the public parameter at `16`,
`update` with the address at `2944`, `memcpy` of the hasher to `2600`, `update` of the copy with
the children at `2568`, `finalize` of the copy to `2960` (`hashNode`). Blocks 6 and 16 set up the
first `update` (the public parameter's address from `x21`, the frame's base); `hashNode` takes
such a block as an argument.
-/

namespace NativeRustcArm.Xmss.XmssVerify

open NativeRustcArm.Sym NativeRustcArm LeanVM.Protocol.KeccakHash NativeRustc

set_option Elab.async false

@[expose] public section

sym_block b6_exec := exec b6 (stF0 [(.X21, .ptr 0 0)])

/-- The symbolic state after block 6. -/
def st6 : SState := ((exec b6 (stF0 [(.X21, .ptr 0 0)])).getD (stF0 [], .fall)).1

theorem b6_exec' : exec b6 (stF0 [(.X21, .ptr 0 0)]) = some (st6, .call NativeRustcArm.Common.Update.entryLabel) := by
  rw [b6_exec]
  rfl

theorem st6_facts : st6.mem = [] ∧ keeps (stF0 [(.X21, .ptr 0 0)]) st6 = true ∧ st6.reg .X0 = some (.ptr 0 2960) ∧
    st6.reg .X1 = some (.ptr 0 16) ∧ st6.reg .X2 = some (.lit 16) := by decide +kernel

sym_block b16_exec := exec b16 (stF0 [(.X21, .ptr 0 0)])

/-- The symbolic state after block 16. -/
def st16 : SState := ((exec b16 (stF0 [(.X21, .ptr 0 0)])).getD (stF0 [], .fall)).1

theorem b16_exec' : exec b16 (stF0 [(.X21, .ptr 0 0)]) = some (st16, .call NativeRustcArm.Common.Update.entryLabel) := by
  rw [b16_exec]
  rfl

theorem st16_facts : st16.mem = [] ∧ keeps (stF0 [(.X21, .ptr 0 0)]) st16 = true ∧
    st16.reg .X0 = some (.ptr 0 2960) ∧ st16.reg .X1 = some (.ptr 0 16) ∧
    st16.reg .X2 = some (.lit 16) := by decide +kernel

sym_block b7_exec := exec b7 (stF0 [])

/-- The symbolic state after block 7. -/
def st7 : SState := ((exec b7 (stF0 [])).getD (stF0 [], .fall)).1

theorem b7_exec' : exec b7 (stF0 []) = some (st7, .call NativeRustcArm.Common.Update.entryLabel) := by
  rw [b7_exec]
  rfl

theorem st7_facts : st7.mem = [] ∧ keeps (stF0 []) st7 = true ∧
    st7.reg .X0 = some (.ptr 0 2960) ∧ st7.reg .X1 = some (.ptr 0 2944) ∧
    st7.reg .X2 = some (.lit 16) := by decide +kernel

sym_block b8_exec := exec b8 (stF0 [])

/-- The symbolic state after block 8. -/
def st8 : SState := ((exec b8 (stF0 [])).getD (stF0 [], .fall)).1

theorem b8_exec' : exec b8 (stF0 []) = some (st8, .call NativeRustcArm.Common.Memcpy.entryLabel) := by
  rw [b8_exec]
  rfl

theorem st8_facts : st8.mem = [] ∧ keeps (stF0 []) st8 = true ∧
    st8.reg .X0 = some (.ptr 0 2600) ∧ st8.reg .X1 = some (.ptr 0 2960) ∧
    st8.reg .X2 = some (.lit 344) := by decide +kernel

sym_block b9_exec := exec b9 (stF0 [])

/-- The symbolic state after block 9. -/
def st9 : SState := ((exec b9 (stF0 [])).getD (stF0 [], .fall)).1

theorem b9_exec' : exec b9 (stF0 []) = some (st9, .call NativeRustcArm.Common.Update.entryLabel) := by
  rw [b9_exec]
  rfl

theorem st9_facts : st9.mem = [] ∧ keeps (stF0 []) st9 = true ∧
    st9.reg .X0 = some (.ptr 0 2600) ∧ st9.reg .X1 = some (.ptr 0 2568) ∧
    st9.reg .X2 = some (.lit 32) := by decide +kernel

sym_block b10_exec := exec b10 (stF0 [])

/-- The symbolic state after block 10. -/
def st10 : SState := ((exec b10 (stF0 [])).getD (stF0 [], .fall)).1

theorem b10_exec' : exec b10 (stF0 []) = some (st10, .call NativeRustcArm.Common.Finalize.entryLabel) := by
  rw [b10_exec]
  rfl

theorem st10_facts : st10.mem = [] ∧ keeps (stF0 []) st10 = true ∧
    st10.reg .X0 = some (.ptr 0 2960) ∧ st10.reg .X1 = some (.ptr 0 2600) := by decide +kernel

/-- Blocks 17 to 20 are blocks 7 to 10. -/
theorem b17_20 : b17 = b7 ∧ b18 = b8 ∧ b19 = b9 ∧ b20 = b10 := by decide +kernel

/-- Blocks 7 to 13 at `j` and after. -/
def HashPos [ElfHost] (sec j : Nat) : Prop :=
  b7.IsInfixAt (ElfHost.sectionProg sec) j ∧ b8.IsInfixAt (ElfHost.sectionProg sec) (j + (NativeRustcArm.Xmss.XmssVerify.b8Offset - NativeRustcArm.Xmss.XmssVerify.b7Offset)) ∧
    b9.IsInfixAt (ElfHost.sectionProg sec) (j + (NativeRustcArm.Xmss.XmssVerify.b9Offset - NativeRustcArm.Xmss.XmssVerify.b7Offset)) ∧ b10.IsInfixAt (ElfHost.sectionProg sec) (j + (NativeRustcArm.Xmss.XmssVerify.b10Offset - NativeRustcArm.Xmss.XmssVerify.b7Offset))

end

public section

variable [ElfHost] {w : XmssInput} {m₀ : MachineData}

theorem hashPos_bottom {sec k : Nat} (hp : PlacedIn code sec k) : HashPos sec (k + NativeRustcArm.Xmss.XmssVerify.b7Offset) :=
  ⟨b7_in_code.trans hp.1 (List.cons_ne_nil _ _), b8_in_code.trans hp.1 (List.cons_ne_nil _ _),
    b9_in_code.trans hp.1 (List.cons_ne_nil _ _), b10_in_code.trans hp.1 (List.cons_ne_nil _ _)⟩

theorem hashPos_top {sec k : Nat} (hp : PlacedIn code sec k) : HashPos sec (k + NativeRustcArm.Xmss.XmssVerify.b17Offset) := by
  obtain ⟨h20, h21, h22, h23⟩ := b17_20
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h20]; exact b17_in_code.trans hp.1 (List.cons_ne_nil _ _)
  · rw [← h21]; exact b18_in_code.trans hp.1 (List.cons_ne_nil _ _)
  · rw [← h22]; exact b19_in_code.trans hp.1 (List.cons_ne_nil _ _)
  · rw [← h23]; exact b20_in_code.trans hp.1 (List.cons_ne_nil _ _)

/-- A register a call block set to a frame pointer. -/
theorem regPtr {m m' : MachineData} {S : SState} {r : XReg} {o : Nat}
    (hr : ∀ r v, S.reg r = some v →
      (m'.regs.getXReg r).toBitVec = v.eval (Env.ofMachine m [(ad m₀ fb, 3424)]))
    (h : S.reg r = some (.ptr 0 o)) : (m'.regs.getXReg r).toBitVec = ad m₀ (fb + o) :=
  (hr _ _ h).trans (eval_ptr0 _)

/-- A register a call block set to a literal. -/
theorem regLit {m m' : MachineData} {S : SState} {r : XReg} {n : Nat}
    (hr : ∀ r v, S.reg r = some v →
      (m'.regs.getXReg r).toBitVec = v.eval (Env.ofMachine m [(ad m₀ fb, 3424)]))
    (h : S.reg r = some (.lit n)) (hn : n < 2 ^ 64) : (m'.regs.getXReg r).toNat = n := by
  have : (m'.regs.getXReg r).toBitVec = BitVec.ofNat 64 n := hr _ _ h
  rw [toNat_X, this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

omit [ElfHost] in
theorem length_new : Keccak.new.length = 344 := by
  unfold Keccak.new
  exact List.length_replicate

/-- **A Merkle node's hash**: from a block like block 6 at `j6` (`update` of the new hasher
at `2960` with the public parameter at `16`) and blocks 7 to 10 at `j`, the hash of the
public parameter `pp`, the address `A` at `2944` and the children `Ch` at `2568` at `2960`, the
frame's bytes below `2568` kept. -/
theorem hashNode {sec : Nat} (Cs : Callees) (P : Pre w m₀) {j6 j : Nat} {ds6 : List Directive}
    {known6 : List (XReg × Sym)} {S6 : SState} (hk6 : ds6.IsInfixAt (ElfHost.sectionProg sec) j6)
    (hj : j6 + ds6.length = j) (hx6 : exec ds6 (stF0 known6) = some (S6, .call NativeRustcArm.Common.Update.entryLabel))
    (hf6 : S6.mem = [] ∧ keeps (stF0 known6) S6 = true ∧ S6.reg .X0 = some (.ptr 0 2960) ∧
      S6.reg .X1 = some (.ptr 0 16) ∧ S6.reg .X2 = some (.lit 16))
    (hpos : HashPos sec j) {st : MachineState} (hpc : st.pc = ElfHost.addrOf sec j6)
    (C : Common m₀ st.data)
    (hknown : AllOf (fun p => (st.data.regs.getXReg p.1).toBitVec =
      p.2.eval (Env.ofMachine st.data [(ad m₀ fb, 3424)])) known6)
    {pp A Ch : List UInt8} (hlp : pp.length = 16) (hlA : A.length = 16) (hlC : Ch.length = 32)
    (hh : BytesAt st.data.dmem (ad m₀ (fb + 2960)) Keccak.new)
    (hpp : BytesAt st.data.dmem (ad m₀ (fb + 16)) pp)
    (hA : BytesAt st.data.dmem (ad m₀ (fb + 2944)) A)
    (hC : BytesAt st.data.dmem (ad m₀ (fb + 2568)) Ch) {R : MachineState → Prop}
    (cont : ∀ st' : MachineState, st'.pc = ElfHost.addrOf sec (j + (NativeRustcArm.Xmss.XmssVerify.b10End - NativeRustcArm.Xmss.XmssVerify.b7Offset)) → Common m₀ st'.data →
      Saved st.data st'.data →
      BytesAt st'.data.dmem (ad m₀ (fb + 2960)) (Keccak.hashBytes (pp ++ A ++ Ch)) →
      (∀ (o : Nat) (bs : List UInt8), o + bs.length ≤ 2568 →
        BytesAt st.data.dmem (ad m₀ (fb + o)) bs → BytesAt st'.data.dmem (ad m₀ (fb + o)) bs) →
      Eventually (elfStep1 ElfHost.exe) R st') :
    Eventually (elfStep1 ElfHost.exe) R st := by
  obtain ⟨p10, p11, p12, p13⟩ := hpos
  obtain ⟨m6, k6, x0, x1, x2⟩ := hf6
  -- Block 6 and `update` with the public parameter.
  refine callBlock P hk6 hx6 m6 k6 hpc C hknown fun s1 hpc1 hret1 C1 hs1 hd1 hr1 => ?_
  have hh1 : Keccak.HasherHolds (bytesOf s1.data.dmem (ad m₀ (fb + 2960)) 344) [] := by
    rw [hd1, bytesOf_of hh length_new]
    exact Keccak.holds_new
  refine updateCall Cs.update P hpc1 hret1 C1 (h := 2960) (d := 16) (regPtr hr1 x0)
    (regPtr hr1 x1)
    (by rw [hlp]; exact regLit hr1 x2 (by decide)) hh1 (hd1 ▸ hpp) (by decide) (by omega)
    (by omega) (by omega) fun s2 hpc2 C2 hs2 hh2 hsm2 => ?_
  -- Block 7 and `update` with the address.
  obtain ⟨m10, k10, y0, y1, y2⟩ := st7_facts
  refine callBlock P p10 b7_exec' m10 k10 (hpc2.trans (by rw [hj])) C2 trivial
    fun s3 hpc3 hret3 C3 hs3 hd3 hr3 => ?_
  have hA3 : BytesAt s3.data.dmem (ad m₀ (fb + 2944)) A := by
    rw [hd3]
    exact keep_callR P C1 (by decide) (by decide) hsm2 (hd1 ▸ hA) (by omega) (by omega)
  refine updateCall Cs.update P hpc3 hret3 C3 (h := 2960) (d := 2944) (regPtr hr3 y0)
    (regPtr hr3 y1)
    (by rw [hlA]; exact regLit hr3 y2 (by decide)) (hd3 ▸ hh2) hA3 (by decide) (by omega)
    (by omega) (by omega) fun s4 hpc4 C4 hs4 hh4 hsm4 => ?_
  -- Block 8 and `memcpy` of the hasher.
  obtain ⟨m11, k11, z0, z1, z2⟩ := st8_facts
  refine callBlock P p11 b8_exec' m11 k11 hpc4 C4 trivial fun s5 hpc5 hret5 C5 hs5 hd5 hr5 => ?_
  refine memcpyCall Cs.memcpy P hpc5 hret5 C5 (dst := 2600) (src := 2960) (regPtr hr5 z0)
    (regPtr hr5 z1) (regLit hr5 z2 (by decide)) (by omega) (by omega) (by omega) (by omega)
    fun s6 hpc6 C6 hs6 hb6 hsm6 => ?_
  have hh6 : Keccak.HasherHolds (bytesOf s6.data.dmem (ad m₀ (fb + 2600)) 344) (pp ++ A) := by
    rw [bytesOf_of hb6 (length_bytesOf _ _ _), hd5]
    exact hh4
  -- Block 9 and `update` of the copy with the children.
  have hC6 : BytesAt s6.data.dmem (ad m₀ (fb + 2568)) Ch := by
    have h1 := keep_callR P C1 (by decide) (by decide) hsm2 (hd1 ▸ hC) (by omega) (by omega)
    have h3 := keep_callR P C3 (by decide) (by decide) hsm4 (hd3 ▸ h1) (by omega) (by omega)
    exact keep_callR P C5 (Nat.zero_le _) (by decide) hsm6 (hd5 ▸ h3) (by omega) (by omega)
  obtain ⟨m12, k12, u0, u1, u2⟩ := st9_facts
  refine callBlock P p12 b9_exec' m12 k12 hpc6 C6 trivial fun s7 hpc7 hret7 C7 hs7 hd7 hr7 => ?_
  refine updateCall Cs.update P hpc7 hret7 C7 (h := 2600) (d := 2568) (regPtr hr7 u0)
    (regPtr hr7 u1)
    (by rw [hlC]; exact regLit hr7 u2 (by decide)) (hd7 ▸ hh6) (hd7 ▸ hC6) (by decide)
    (by omega) (by omega) (by omega) fun s8 hpc8 C8 hs8 hh8 hsm8 => ?_
  -- Block 10 and `finalize` of the copy.
  obtain ⟨m13, k13, v0, v1⟩ := st10_facts
  refine callBlock P p13 b10_exec' m13 k13 hpc8 C8 trivial fun s9 hpc9 hret9 C9 hs9 hd9 hr9 => ?_
  refine finalizeCall Cs.finalize P hpc9 hret9 C9 (o := 2960) (h := 2600) (regPtr hr9 v0)
    (regPtr hr9 v1) (hd9 ▸ hh8)
    (by omega) (by omega) (by omega) fun s10 hpc10 C10 hs10 hb10 hsm10 => ?_
  refine cont s10 hpc10 C10 ?_ ?_ fun o bs ho hb => ?_
  · exact hs1.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans (hs6.trans (hs7.trans
      (hs8.trans (hs9.trans hs10))))))))
  · simpa only [List.append_assoc] using hb10
  · have h1 := keep_callR P C1 (by decide) (by decide) hsm2 (hd1 ▸ hb) (by omega) (by omega)
    have h3 := keep_callR P C3 (by decide) (by decide) hsm4 (hd3 ▸ h1) (by omega) (by omega)
    have h5 := keep_callR P C5 (Nat.zero_le _) (by decide) hsm6 (hd5 ▸ h3) (by omega) (by omega)
    have h7 := keep_callR P C7 (by decide) (by decide) hsm8 (hd7 ▸ h5) (by omega) (by omega)
    exact keep_callR P C9 (by decide) (by decide) hsm10 (hd9 ▸ h7) (by omega) (by omega)

end

end NativeRustcArm.Xmss.XmssVerify
