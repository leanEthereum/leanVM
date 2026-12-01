module

public import X86.Pilot.WitPH265Kit

/-!
# `Witness::prove`'s head: the chunks' count (walks `w265c` and `w280`, cut 265 to 280 to 281)

Walk `w265c` computes `2 ^ n_log` (RCX), the committed length rounded down to it (R15) and the chunks' count (R12,
`2 ^ slot_log`: the trap past `2 ^ 59 - 1` refuted), and stores the word weights' capacity at 416; walk `w280`
stores `2 ^ n_log` at 120.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove_a5ef7a26
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept run_ok)

@[expose] public section

/-- `1 << n`, the committed length rounded down to it, the chunks' count. -/
theorem cnk : ∀ s < 11, ∀ n < 64, n + s < 64 →
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (2 ^ n) ∧
    BinOp.apply .and .W64 (UnOp.apply .neg .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 n)))
      (BitVec.ofNat 64 (2 ^ (n + s))) = BitVec.ofNat 64 (2 ^ n * 2 ^ s) ∧
    BinOp.apply .shr .W64 (BinOp.apply .and .W64 (UnOp.apply .neg .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1)
      (BitVec.ofNat 64 n))) (BitVec.ofNat 64 (2 ^ (n + s)))) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (2 ^ s) := by
  decide +kernel

section
variable [XHostV] [AllocModel]

/-- **The shape's words**: `instance.len()` is `n_log`, the committed length `2 ^ stack_log`. -/
theorem shWords {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) :
    ilen m = BitVec.ofNat 64 (shapeOf m).nLog ∧ reg m .r8 = BitVec.ofNat 64 (2 ^ ((shapeOf m).nLog +
      (shapeOf m).slotLog)) ∧ (shapeOf m).nLog + (shapeOf m).slotLog < 64 ∧ (shapeOf m).slotLog ≤ 10 := by
  have hok := run_ok hpre
  have hst := hpre.sh.stack
  unfold Shape.stackLog at hst hok
  have hsl := (cn_le hpre).1
  refine ⟨?_, ?_, hst, hsl⟩
  · unfold ilen
    rw [← hok.1]
    unfold instN
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hst)]
    exact hok.2

/-- **`SB` at cut 265.** -/
theorem sb265 {C : Callees} {R : Rep C} {K k : Nat} {m : MachineData} (hpre : Pre C R K m) {seg rl : List V}
    {st : MachineState} (a : H265 C R K k m seg rl st) : SB C R K m seg rl [] st := by
  have ob := a.ob
  rw [ecnt (cn_le hpre).2] at ob
  exact ⟨a.hk, a.tr, a.kp, a.wws, ob⟩

end

end

end X86.Pilot.WitPHead
