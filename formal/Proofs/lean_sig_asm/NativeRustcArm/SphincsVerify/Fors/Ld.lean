module

public import NativeRustcArm.SphincsVerify.Fors.Inv

/-!
# Loads through a selected address

A level's head loads its two children through addresses the branch on the leaf index selects:
the loads run in an environment whose one region is the 20 bytes the address points to (`ldE`).
`Run.ld_wf` and `Run.ld_match` give that environment's well-formedness and the symbolic state's
description of a frame state; `ld_load` reads the loaded bytes. `isInfixAt_sub` places a part of
a block.
-/

namespace NativeRustcArm.SphincsVerifyProof.Fors

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs NativeRustcArm.Sym NativeRustcArm
  LeanVM.Protocol.KeccakHash Native.Keccak
open NativeRustcArm.Sphincs.SphincsVerify

public section

theorem isInfixAt_sub {ds P : List Directive} {k : Nat} (h : ds.IsInfixAt P k) (a b : Nat)
    (hab : a + b ≤ ds.length) : ((ds.drop a).take b).IsInfixAt P (k + a) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨(ds.drop a).drop b ++ t, ?_⟩
  rw [← List.append_assoc, List.take_append_drop, ← List.drop_append_of_le_length (by omega), ht,
    List.drop_drop]

theorem b39a_in_code : b39a.IsInfixAt code b39Offset := by
  have := isInfixAt_sub b39_in_code 0 21 (by native_decide)
  simpa [b39a] using this

theorem b39b_in_code : b39b.IsInfixAt code (b39Offset + 21) := by
  have := isInfixAt_sub b39_in_code 21 2 (by native_decide)
  simpa [b39b] using this

theorem b39c_in_code : b39c.IsInfixAt code (b39Offset + 23) := by
  have := isInfixAt_sub b39_in_code 23 3 (by native_decide)
  simpa [b39c] using this

theorem b39d_in_code : b39d.IsInfixAt code (b39Offset + 26) := by
  have := isInfixAt_sub b39_in_code 26 1 (by native_decide)
  simpa [b39d] using this

theorem b39e_in_code : b39e.IsInfixAt code (b39Offset + 27) := by
  have := isInfixAt_sub b39_in_code 27 1 (by native_decide)
  simpa [b39e] using this

theorem b39f_in_code : b39f.IsInfixAt code (b39Offset + 28) := by
  have := isInfixAt_sub b39_in_code 28 1 (by native_decide)
  simpa [b39f] using this

theorem b39g_in_code : b39g.IsInfixAt code (b39Offset + 29) := by
  have := isInfixAt_sub b39_in_code 29 25 (by native_decide)
  rw [List.take_of_length_le (by native_decide)] at this
  simpa [b39g] using this

end

public section
variable {r : Run} [Labels]

/-- The ld environment is well formed. -/
theorem Run.ld_wf (r : Run) (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {a : Nat}
    (ha : a + 20 ≤ 16960) : (Env.ofMachine m [(r.off a, 20)]).WF :=
  Env.wf_of ⟨r.frame_mapped hpre hF ha, trivial⟩ (List.pairwise_singleton _ _)

/-- `ldE x` describes a frame state whose `x` points to the frame's byte `a`. -/
theorem Run.ld_match (r : Run) {m : MachineData} {x : XReg} {a : Nat}
    (hx : Run.RegIs m x (r.off a)) : Match (Env.ofMachine m [(r.off a, 20)]) (ldE x) m :=
  match_ofMachine ⟨rfl, fun h ↦ absurd h (by native_decide), trivial⟩ rfl
    ⟨by
      show _ = r.off a + BitVec.ofInt 64 0
      rw [hx]
      simp, trivial⟩ trivial trivial trivial

omit [Labels] in
/-- **A load in the ld environment**: the bytes the frame holds. -/
theorem ld_load {m : MachineData} {a o n : Nat} {bs : List UInt8}
    (h : BytesAt m.dmem (r.off (a + o)) bs) (hl : bs.length = n) (hn : n ≤ 8) :
    (List.range n).map (byteOf ((Env.ofMachine m [(r.off a, 20)] fun _ ↦ 0).load 0 o n)) = bs := by
  subst hl
  apply List.ext_getElem (by simp)
  intro t h1 h2
  rw [List.getElem_map, List.getElem_range, byteOf_load h2 hn]
  show (m.dmem.get? (r.off a + BitVec.ofNat 64 (o + t))).getD 0 = _
  rw [Run.off_add, show a + (o + t) = a + o + t by omega, ← Run.off_add, h t h2]
  rfl

/-- A register a block leaves as its atom keeps its value. -/
theorem reg_of {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {S : SState} (hm : Match (Env.ofMachine m rs vars) S m') {x : XReg}
    (h : S.reg x = some (.reg x)) : m'.regs.getXReg x = m.regs.getXReg x :=
  UInt64.toBitVec_inj.mp (hm.regs x _ h)

/-- SP a block leaves as its atom keeps its value. -/
theorem sp_of {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {S : SState} (hm : Match (Env.ofMachine m rs vars) S m') (h : S.sp = .sp) :
    m'.regs.SP = m.regs.SP := by
  have := hm.sp
  rw [h] at this
  exact UInt64.toBitVec_inj.mp this


/-- **A block without writes** leaves the data memory as it was. -/
theorem dmem_eq_of_match {env : Env} {S : SState} {m m' : MachineData} (hm : Match env S m')
    (hS : S.mem = []) (he : env.mem0 = m.dmem) : m'.dmem = m.dmem := by
  apply Std.ExtHashMap.ext_getElem?
  intro a
  by_cases h : ∃ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) ∧
      b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n
  · obtain ⟨r, b, n, hr, h1, h2⟩ := h
    have := hm.mem r b n hr (a.toNat - b.toNat) (by omega)
    have hab : b + BitVec.ofNat 64 (a.toNat - b.toNat) = a := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := a.isLt
      omega
    rw [hS] at this
    simp only [memByte, findWrite] at this
    rw [he, hab] at this
    exact this
  · have := hm.outside a (fun r b n hr hin ↦ h ⟨r, b, n, hr, hin⟩)
    rw [he] at this
    exact this

omit [Labels] in
/-- **The frame's invariants survive a change of registers only**: the memory, SP and X29 as
they were. -/
theorem Keep.of_dmem {m m' : MachineData} (hK : Keep r m) (hd : m'.dmem = m.dmem)
    (hsp : m'.regs.SP = m.regs.SP) (hx : m'.regs.getXReg .X29 = m.regs.getXReg .X29) :
    Keep r m' := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hI, hW⟩ := hK
  refine ⟨⟨by rw [hsp]; exact h1, by rw [hx]; exact h2, by rw [hd]; exact h3, by rw [hd]; exact h4,
    by rw [hd]; exact h5⟩, ?_, ?_⟩
  · unfold Run.Inputs at hI ⊢
    rwa [hd]
  · unfold Run.IdxWords Run.WordAt at hW ⊢
    rwa [hd]

end

end NativeRustcArm.SphincsVerifyProof.Fors
