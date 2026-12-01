module

public import X86.Pilot.LayoutOfTurnGrow2

/-!
# `cpu::layout::layout_of`: a flush's two stores, the cuts

Back from the push side's `grow_one` (`G1`, 145), at the push side's store (`ST`, 146): `R1`'s state with room for one
more push. Back from the pulled side's `from_iter` (`R2`, 169): one more push, the pulled side's `Vec<Coord>` at frame
80. At the pulled side's store (`G2`, 174, also back from its `grow_one`): room for one more pulled.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

/-- A walk writing nothing leaves the memory as it was. -/
theorem mem_nil {d d' : DataMem} {b : BitVec 64}
    (hf : SameOutside d d' fun q => ∃ p ∈ ([] : List (Nat × Nat × Nat)), b.toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < b.toNat + p.2.2) : d' = d :=
  Std.ExtHashMap.ext_getElem?_iff.mpr fun a => hf a fun ⟨_, hp, _⟩ => absurd hp List.not_mem_nil

theorem nFl_le {t : Nat} (ht : t < 6) : nFl t ≤ 28 := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

section
variable [AllocModel] [XHostV]

/-- **Back from the push side's `grow_one`** (145) at flush `i`: room for one more push. -/
structure G1 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 145)
  ilt : i < nFl t
  fs : FS m t d0 i i st
  rbp : reg st.data .rbp = BitVec.ofNat 64 i
  r12 : reg st.data .r12 = flA t i
  r14 : reg st.data .r14 = flA t (i + 1)
  r15 : reg st.data .r15 = flA t (nFl t)
  room : i < capAt st.data.dmem (F m + 104#64)
  el : VCAt m d0 st.data.dmem (hs0 m) (F m + 80#64) (pushC m t i)
  sl : ∀ s < 16, ∀ b < 24, st.data.dmem.get? (F m + BitVec.ofNat 64 (504 + 24 * s + b)) =
    m.dmem.get? (srcP m t i 2 s + BitVec.ofNat 64 b)

/-- **At the push side's store** (146, `.L50`) at flush `i`: RBX the push side's buffer. -/
structure ST (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 146)
  ilt : i < nFl t
  fs : FS m t d0 i i st
  rbp : reg st.data .rbp = BitVec.ofNat 64 i
  rbx : reg st.data .rbx = ptrAt st.data.dmem (F m + 104#64)
  r12 : reg st.data .r12 = flA t i
  r14 : reg st.data .r14 = flA t (i + 1)
  r15 : reg st.data .r15 = flA t (nFl t)
  room : i < capAt st.data.dmem (F m + 104#64)
  el : VCAt m d0 st.data.dmem (hs0 m) (F m + 80#64) (pushC m t i)
  sl : ∀ s < 16, ∀ b < 24, st.data.dmem.get? (F m + BitVec.ofNat 64 (504 + 24 * s + b)) =
    m.dmem.get? (srcP m t i 2 s + BitVec.ofNat 64 b)

/-- **Back from the pulled side's `from_iter`** (169) at flush `i`: one more push, the pulled side's `Vec<Coord>` at
frame 80. -/
structure R2 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 169)
  ilt : i < nFl t
  fs : FS m t d0 (i + 1) i st
  rbp : reg st.data .rbp = BitVec.ofNat 64 (i + 1)
  rbx : reg st.data .rbx = ptrAt st.data.dmem (F m + 104#64)
  r14 : reg st.data .r14 = flA t (i + 1)
  r15 : reg st.data .r15 = flA t (nFl t)
  el : VCAt m d0 st.data.dmem (hs0 m) (F m + 80#64) (pullC m t i)

/-- **At the pulled side's store** (174, `.L53`) at flush `i`: R12 `i`, room for one more pulled. -/
structure G2 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 174)
  ilt : i < nFl t
  fs : FS m t d0 (i + 1) i st
  rbp : reg st.data .rbp = BitVec.ofNat 64 (i + 1)
  rbx : reg st.data .rbx = ptrAt st.data.dmem (F m + 104#64)
  r12 : reg st.data .r12 = BitVec.ofNat 64 i
  r14 : reg st.data .r14 = flA t (i + 1)
  r15 : reg st.data .r15 = flA t (nFl t)
  room : i < capAt st.data.dmem (F m + 32#64)
  el : VCAt m d0 st.data.dmem (hs0 m) (F m + 80#64) (pullC m t i)

end

end

end X86.Pilot.LayoutOf
