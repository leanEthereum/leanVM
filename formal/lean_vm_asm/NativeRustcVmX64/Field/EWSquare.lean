module

public import NativeRustcVmX64.Field.EWSquare.Exec
public import NativeRustcVmX64.Field.Call
public import NativeRustcVmX64.Field.LinSound
public import NativeRustcVm.Field.Square
public import NativeRustcVmX64.Spec.Field
public import NativeRustcVmX64.Code.Vm.EWSquare.Names
public import NativeRustcVmX64.Code.Vm.FieldKsquare.Names

/-!
# `EW::square` on x86-64

`ewSquare_spec`: rustc's `EW::square(x)`, placed anywhere in the program, given `ksquare`'s
contract, returns the model's `EW.square x` in RAX, RDX. It pushes R14, RBX and a pad, squares limb
`0` (kept in R14) then limb `1` (kept in RBX across the first call), and returns their `xor` and
limb `1`'s square times `x` (`times_x`: a doubling and the modulus's low terms where `x^63` spills,
`timesX_apply`).
-/

namespace NativeRustcVmX64.Field.EWSquare

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Field NativeRustcVmX64.Vm.EWSquare
open NativeVm.Model (ksquare)

@[expose] public section

/-- The pushed registers' slots. -/
def slots : List (Reg64 × Nat) := [(.r14, 24), (.rbx, 16)]

/-- The callee-saved registers it uses. -/
def used : List Reg64 := [.r14, .rbx]

end

public section

/-- `a >> 63`: the sign bit. -/
theorem shr63 (a : BitVec 64) : a >>> 63 = if a.msb then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide,
    show 64 - 1 = 63 from rfl]
  have := a.isLt
  by_cases h : 2 ^ 63 ≤ a.toNat
  · rw [decide_eq_true h]
    show a.toNat / 2 ^ 63 = 1
    omega
  · rw [decide_eq_false h]
    show a.toNat / 2 ^ 63 = 0
    omega

/-- An arithmetic shift right by `63`: the sign bit everywhere. -/
theorem sar63_apply (a : BitVec 64) :
    BinOp.apply .sar .W64 a (BitVec.ofNat 64 63) = if a.msb then BitVec.allOnes 64 else 0 := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 63) = 63 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hc]
  by_cases h : a.msb
  · rw [BitVec.sshiftRight_eq_of_msb_true h, h, shr63, BitVec.msb_not, h]
    rfl
  · rw [Bool.not_eq_true] at h
    rw [BitVec.sshiftRight_eq_of_msb_false h, h, shr63, h]
    rfl

/-- **`times_x` as rustc computes it**: `a + a`, then `xor` the sign's mask of `0x1B`. -/
theorem timesX_apply (a : BitVec 64) :
    BinOp.apply .xor .W64 (BinOp.apply .add .W64 a a)
      (BinOp.apply .and .W32 (BinOp.apply .sar .W64 a (BitVec.ofNat 64 63)) (BitVec.ofNat 64 27)) =
      NativeRustcVm.Field.timesX a := by
  rw [Lin.xor_apply, Lin.add_apply, Lin.add_self, sar63_apply, NativeRustcVm.Field.timesX, shr63]
  cases a.msb <;> rfl

variable [Host] {k : Nat}

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.EWSquare.b0Offset) :=
  b0_in_code.trans hp.1 (by rw [b0]; exact List.cons_ne_nil _ _)
theorem hb1 (hp : Placed code k) : b1.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.EWSquare.b1Offset) :=
  b1_in_code.trans hp.1 (by rw [b1]; exact List.cons_ne_nil _ _)
theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.EWSquare.b2Offset) :=
  b2_in_code.trans hp.1 (by rw [b2]; exact List.cons_ne_nil _ _)

/-- **`EW::square` returns the model's square.** -/
theorem ewSquare_spec (hp : Placed code k)
    (hksq : Spec (Labels.label NativeRustcVmX64.Vm.FieldKsquare.entryLabel) KsquarePre KsquarePost) :
    Spec (Labels.label NativeRustcVmX64.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost := by
  intro m0 hpre
  have g : Geo m0 32 ewSquareStack := ⟨hpre, by decide, by decide⟩
  rw [show Labels.label NativeRustcVmX64.Vm.EWSquare.entryLabel =
    Host.addrOf (k + NativeRustcVmX64.Vm.EWSquare.b0Offset) from
    hp.label NativeRustcVmX64.Vm.EWSquare.entry_at]
  refine prologue (used := used) (slots := slots) (vars := fun _ ↦ 0) g (hb0 hp) run_b0 (o := 0)
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) fun st1 hm1 hpc1 hF1 hsl ↦ ?_
  have h1di : reg st1.data .rdi = reg m0 .rdi := hm1.regs .rdi _ rfl
  have h1bx : reg st1.data .rbx = reg m0 .rsi := hm1.regs .rbx _ rfl
  refine call g hF1 hpc1 (S := ksquareStack) (by decide) hksq id (fun _ _ h ↦ h.2)
    fun st2 hpc2 hq2 hF2 ↦ ?_
  have h2ax : reg st2.data .rax = (ksquare (.ofBitVec (reg m0 .rdi))).toBitVec := by
    rw [hq2.1, h1di]
  have h2bx : reg st2.data .rbx = reg m0 .rsi := (hq2.2.2.1 .rbx rfl).trans h1bx
  obtain ⟨d2, pc2⟩ := st2
  simp only [show k + NativeRustcVmX64.Vm.EWSquare.b0Offset + b0.length =
    k + NativeRustcVmX64.Vm.EWSquare.b1Offset from by
      rw [Nat.add_assoc, NativeRustcVmX64.Vm.EWSquare.b0_next]] at hpc2
  subst hpc2
  simp only at hF2 h2ax h2bx
  refine block g hF2 (vars := fun _ ↦ 0) (hb1 hp) run_b1 (o := 0) rfl (by decide)
    (by decide +kernel) fun st3 hm3 hpc3 hF3 ↦ ?_
  have h3di : reg st3.data .rdi = reg m0 .rsi := (hm3.regs .rdi _ rfl).trans h2bx
  have h314 : reg st3.data .r14 = reg d2 .rax := hm3.regs .r14 _ rfl
  refine call g hF3 hpc3 (S := ksquareStack) (by decide) hksq id (fun _ _ h ↦ h.2)
    fun st4 hpc4 hq4 hF4 ↦ ?_
  have h4ax : reg st4.data .rax = (ksquare (.ofBitVec (reg m0 .rsi))).toBitVec := by
    rw [hq4.1, h3di]
  have h414 : reg st4.data .r14 = (ksquare (.ofBitVec (reg m0 .rdi))).toBitVec :=
    (hq4.2.2.1 .r14 rfl).trans (h314.trans h2ax)
  obtain ⟨d4, pc4⟩ := st4
  simp only [show k + NativeRustcVmX64.Vm.EWSquare.b1Offset + b1.length =
    k + NativeRustcVmX64.Vm.EWSquare.b2Offset from by
      rw [Nat.add_assoc, NativeRustcVmX64.Vm.EWSquare.b1_next]] at hpc4
  subst hpc4
  simp only at hF4 h4ax h414
  refine Eventually.mono (epilogue_ret g hF4 hsl (vars := fun _ ↦ 0) (hb2 hp) run_b2
    (by decide +kernel) rfl rfl) fun st ⟨hm, hret, hrsp, hso, hsv⟩ ↦
      ⟨hret, hrsp, ?_, ?_, hso, hsv⟩
  · show st.data.regs.get64 .rax = _
    rw [hm.regs .rax _ rfl]
    show BinOp.apply .xor .W64 (reg d4 .r14) (reg d4 .rax) = _
    rw [Lin.xor_apply, h414, h4ax]
    rfl
  · show st.data.regs.get64 .rdx = _
    rw [hm.regs .rdx _ rfl]
    show BinOp.apply .xor .W64 (BinOp.apply .add .W64 (reg d4 .rax) (reg d4 .rax))
      (BinOp.apply .and .W32 (BinOp.apply .sar .W64 (reg d4 .rax) (BitVec.ofNat 64 63))
        (BitVec.ofNat 64 27)) = _
    rw [timesX_apply, h4ax, NativeRustcVm.Field.timesX_eq, UInt64.ofBitVec_toBitVec]
    rfl

end

end NativeRustcVmX64.Field.EWSquare
