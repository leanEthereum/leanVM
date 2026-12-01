module

public import X86.Pilot.TWPFree
public meta import X86.Code.F.Table_write_pairs_5f5a922d
public meta import X86.Sym

/-!
# `write_pairs`: a turn of the XOR loop

`w78` from the head at slot `j` (region 0 the slot, region 1 the stack): the slot's eight words XORed into the
accumulators' registers, back to the head at `j + 1`, or after the last slot the accumulators stored at 40 and
`free(slots)` (`turn`).
-/

namespace X86.Pilot.TWP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TWPWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)
open X86.Code.F.Table_write_pairs_5f5a922d
open X86.Pilot.DispatchKit (apart_of_notIn)

@[expose] public section

theorem nxt64 (q : BitVec 64) (j : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 64) (q + BitVec.ofNat 64 (64 * j)) = q + BitVec.ofNat 64 (64 * (j + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 64 * j + 64 = 64 * (j + 1) by omega]

theorem ne_of_lt' {p : BitVec 64} {a b : Nat} (h : a < b) (h0 : 0 < a) (hp : p.toNat + b ≤ 2 ^ 64) :
    p + BitVec.ofNat 64 a ≠ p + BitVec.ofNat 64 b := fun he => by
  have e := congrArg BitVec.toNat he
  rw [toNat_add_ofNat _ _ (by omega), BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)] at e
  by_cases hb : p.toNat + b < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hb] at e
    omega
  · rw [show p.toNat + b = 2 ^ 64 by omega, Nat.mod_self] at e
    omega

theorem accR_lt {p : Reg64 × Nat} (hp : p ∈ accR) : p.2 < 8 := by
  simp only [accR, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem accR_ex {w : Nat} (hw : w < 8) : ∃ r, (r, w) ∈ accR := by
  rcases (show w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.rax, by simp [accR]⟩
  · exact ⟨.rcx, by simp [accR]⟩
  · exact ⟨.r10, by simp [accR]⟩
  · exact ⟨.rdi, by simp [accR]⟩
  · exact ⟨.r9, by simp [accR]⟩
  · exact ⟨.rsi, by simp [accR]⟩
  · exact ⟨.r8, by simp [accR]⟩
  · exact ⟨.rdx, by simp [accR]⟩

section
variable [AllocModel] [XHostV]

/-- The environment of `w78`. -/
abbrev E78 (m : MachineData) (q : BitVec 64) (j : Nat) (st : MachineState) (k : Nat) : Env :=
  Env.ofMachine st.data [(q + BitVec.ofNat 64 (64 * j), 64), (B0 m, 352)] (fun _ => 0) (Host.addrOf (k + 104)).toBitVec

end

end

end X86.Pilot.TWP
