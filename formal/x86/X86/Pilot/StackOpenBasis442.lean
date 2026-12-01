module

public import X86.Pilot.StackOpenBasisKitW
public import X86.Pilot.StackOpenBasis353C
public import X86.Pilot.StackOpenWalksL
public import X86.Pilot.FromElemRgProgram
public import X86.Pilot.NewCall0XChKit
public import X86.Pilot.StackOpenBasis283
public import X86.Pilot.AllocZeroed

/-!
# `stack_open::open`'s basis: the patterns' loop's exit (`h442a`, cut 442 to 353 or 460)

Walk `StackOpenWalksL.w442`: RBX `c + 1`; with a next claim (RBP not frame 8) cut 353, else `A`'s
`from_elem(&frame 560, n_terms << (log_n - lane_vars))` (frame 80 `n_terms`), its contract `FeRg`: `A` owned, all
zeros, of length `64 n_terms` (`aOf .. 0 0`). Cut 460 (`At460`) is the call's return.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksL X86.Pilot.StackOpenWalksK X86.Code.F.Stack_open_open_f2283302
  X86.Pilot.StackOpenHead X86.Pilot.StackOpenBasis309

@[expose] public section

/-- The frame words the basis keeps but 64 miss frame 80, 128 and 560 to 584 and the rows' loop's words. -/
theorem keepB_ex {o : Nat} (h : KeepB o) (h64 : o ≠ 64) :
    88 ≤ o ∧ (o + 8 ≤ 128 ∨ 136 ≤ o) ∧ (o + 8 ≤ 560 ∨ 584 ≤ o) := by
  rcases h with h | h
  · simp only [kbO, fwO, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · omega

/-- `log_n - lane_vars` in 32 bits. -/
theorem sub32 : ∀ L < 31, 16 ≤ L →
    BinOp.apply .sub .W32 (BitVec.ofNat 64 L) (BitVec.ofNat 64 (L - 6)) = BitVec.ofNat 64 6 := by decide

section
variable [XHostV] [AllocModel]

/-- **Cut 460**, back from `from_elem`: the terms with every claim's pattern, `A` zero (`TabB .. 0 0`), R12 `n + 1`,
RBX `128 p`, frame 96 `n`; the base (the last claim's cut-442 state). -/
structure At460 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 460)
  fx : FixB C K m lam phi st
  tb : TabB m lam phi 0 0 st.data.dmem
  r12 : reg st.data .r12 = BitVec.ofNat 64 (clN m + 1)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (nPts m * 2 ^ 7)
  w96 : word st.data.dmem (at' (B m) 96) = BitVec.ofNat 64 (clN m)
  base : ∃ sb, BaseA C K m lam phi sb st

omit [AllocModel] in
/-- `A` all zero is `aOf .. 0 0`. -/
theorem aOf_zero {m : MachineData} (hpre6 : 6 ≤ logN m) {lam : V} {phi : List V} {d : DataMem} {p : BitVec 64}
    (hz : ∀ t < ntOf m * 2 ^ 6, word d (p + BitVec.ofNat 64 (16 * t)) = 0 ∧
      word d (p + BitVec.ofNat 64 (16 * t + 8)) = 0) :
    esAt d p (ntOf m * 2 ^ 6) = aOf m lam phi 0 0 := by
  have e6 : logN m - lvOf m = 6 := by unfold lvOf; omega
  unfold aOf aAt esAt
  rw [claimsOf_len, ringOf_len, e6]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  obtain ⟨h1, h2⟩ := hz j (by unfold ntOf at hj ⊢; exact hj)
  unfold eAt
  rw [h1, h2]
  simp only [Nat.not_lt_zero, ite_false, ite_self]
  rfl

end

end

end X86.Pilot.StackOpenBasis
