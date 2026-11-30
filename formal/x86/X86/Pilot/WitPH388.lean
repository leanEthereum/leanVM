module

public import X86.Pilot.WitPH384

/-!
# `Witness::prove`'s head: a table's header (walks `w388a`, `w388b`, cut 388 to 357 or 400)

The header (length, block, length) stored at frame `8224 + 24 i` (`ownZ`: the table, zeros, owned). Turn 0 loops
back to 357 at turn 1 (R12's low bit set), turn 1 leaves the loop (cleared).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept seg8)

@[expose] public section

/-- The loop's branch on R12's low bit. -/
theorem cond393 [Labels] (E : Env) {b : Bool} (h : (E.regs .r12).setWidth 8 = if b then 1#8 else 0#8) :
    SBool.eval E (.not (.cmp .eq .W8 (.bin .and .W8 (.reg .r12) (.lit 1)) (.lit 0))) = b := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rw [h]
  cases b <;> decide +kernel

section
variable [XHost] [AllocModel]

/-- **A zeroed table owned** from its header's words. -/
theorem ownZ {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {d : DataMem} {o t : Nat} {p : BitVec 64} (ho : 32 + o + 24 ≤ 87936) (h0 : fw m d o = BitVec.ofNat 64 t)
    (h8 : fw m d (o + 8) = p) (h16 : fw m d (o + 16) = BitVec.ofNat 64 t) (ht : 16 * t < 2 ^ 63) (ht0 : 0 < t)
    (nb : NB m d p (16 * t)) (zs : ∀ j < t, eAt d p j = 0) : OwnV m d (ab m o) (List.replicate t 0) := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have hh0 := gm.h0
  have hh8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have e : ab m o = G m + BitVec.ofNat 64 (32 + o) := by unfold ab; rw [aG]
  have eo : (G m + BitVec.ofNat 64 (32 + o)).toNat = (G m).toNat + (32 + o) := toNat_add_ofNat _ _ (by omega)
  rw [Nat.mul_comm] at nb
  refine ownOf (p := p) (n := t) h0 (by rw [at_8]; exact h8) ?_ (by omega) nb.ne nb.lv nb.map nb.nw nb.g ?_ nb.fr ?_
  · unfold ab at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h16
  · refine DispatchKit.apart_of_notIn (by omega) (by decide) fun q hq hv => ?_
    obtain ⟨j, hj, rfl⟩ := PushSiteKit.of_inRange hq
    refine fresh_stk hK hpre (nb.fr j hj) ?_
    rw [e] at hv
    exact stack_in hpre (by omega) (by rw [eo]; omega) (by rw [eo]; omega) hv
  · unfold esAt
    rw [List.map_congr_left (fun j hj => zs j (List.mem_range.mp hj)), List.map_const', List.length_range]

end

end

end X86.Pilot.WitPHead
