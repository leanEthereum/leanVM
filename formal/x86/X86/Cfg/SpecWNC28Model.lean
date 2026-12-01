module

public import X86.Pilot.NC28Kit
public import X86.Cfg.SpecWKit

/-!
# `Dense::table`'s pool task (`New_call_28`), every step's writes confined: the window and the walks' writes

`Wt m`, what `Post` frames: the range's slots and the stack below the return address (`Wr m (eOf m)`). The prologue
writes the saves' area (`covSA`), every other walk the frame (`covG`), the block's output also its slot (`covFS`); a
callee's window is a part of the frame (`limW`).
-/

namespace X86.Pilot.NC28Walks

open X86.Sym X86.Code.F.New_call_256db43a

@[expose] public section

theorem wE_w : allWithin (run code jumps [10] 0 SE) [(0, 0, 48)] = true := by decide +kernel
theorem wP_w : allWithin (run code jumps [22] 10 SP) [(0, 0, 3712)] = true := by decide +kernel
theorem wO_w : allWithin (run code jumps [22, 43, 370] 22 SO) [(0, 0, 3712)] = true := by decide +kernel
theorem wB_w : allWithin (run code jumps [22, 43, 370] 34 SB) [(0, 0, 3712)] = true := by decide +kernel
theorem wI_w : allWithin (run code jumps [51] 43 SI) [(0, 0, 3712)] = true := by decide +kernel
theorem wD_w : allWithin (run code jumps [] 52 SD) [(0, 0, 3712)] = true := by decide +kernel
theorem wR1_w : allWithin (run code jumps [] 66 SR1) [(0, 0, 3712)] = true := by decide +kernel
theorem wR2_w : allWithin wR2 [(0, 0, 3712)] = true := by decide +kernel
theorem wM_w : allWithin (run code jumps [119, 279] 99 SM) [(0, 0, 3712)] = true := by decide +kernel
theorem wC_w : allWithin wC [(0, 0, 3712)] = true := by decide +kernel
theorem wX_w : ∀ j < 7, allWithin (wX j) [(0, 0, 3712)] = true := by decide +kernel
theorem wX7_w : allWithin (run code jumps [119, 279] 194 (SX 7)) [(0, 0, 3712)] = true := by decide +kernel
theorem wU_w : ∀ j < 3, allWithin (wU j) [(0, 0, 3712)] = true := by decide +kernel
theorem wU3_w : allWithin (run code jumps [119, 279] 247 (SU 3)) [(0, 0, 3712)] = true := by decide +kernel
theorem wF_w : allWithin (run code jumps [43, 370] 279 SF) [(0, 0, 3712)] = true := by decide +kernel
theorem wG_w : allWithin (run code jumps [43, 370] 288 SG) [(0, 0, 3712)] = true := by decide +kernel
theorem wS_w : allWithin (run code jumps [22] 370 SS) [(0, 0, 3712), (2, 0, 64)] = true := by decide +kernel

/-- The division's state writes what the walk's leaf wrote. -/
theorem wI_ww {S' : SState} (h : divState .W64 .rcx wI.S1 = some S') : writesWithin wI.S1 [(0, 232, 240)] = true := by
  have hd := wI_d
  rw [h] at hd
  simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true] at hd
  have hw := hd.1.2
  unfold writesWithin at hw ⊢
  rwa [divState_mem h] at hw

end

end X86.Pilot.NC28Walks

namespace X86.Pilot.NC28Model

open X86.Sym X86.Pilot.NC28Kit

@[expose] public section

section
variable [XHostV]

/-- What every step may write: the range's slots, the stack below the return address. -/
abbrev Wt (m : MachineData) : BitVec 64 → Prop :=
  fun p => InRange (outS m) (64 * (eOf m - sOf m)) p ∨ InRange (T0 m) 3792 p

theorem covG {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (G m).toNat + 0 ≤ q.toNat → q.toNat < (G m).toNat + 3712 → Wt m q :=
  fun q h1 h2 => .inr (f_stack hpre ⟨by omega, h2⟩)

theorem covSA {m : MachineData} (hpre : Pre m) :
    ∀ q : BitVec 64, (SA m).toNat + 0 ≤ q.toNat → q.toNat < (SA m).toNat + 48 → Wt m q := by
  obtain ⟨-, g1, g2, g3, g4, g5⟩ := gp hpre
  exact fun q h1 h2 => .inr (inRange_of_nat (by omega) (by omega) (by omega))

/-- A callee's window in frame ranges. -/
theorem limW {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => decide (q.2.2 ≤ 3712)) = true) {p : BitVec 64} (h : limF m lim p) : Wt m p := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := List.all_eq_true.mp hl q hq
  simp only [decide_eq_true_eq] at this
  exact .inr (f_stack hpre ⟨by omega, by omega⟩)

/-- The block's output: the frame (region 0) and its slot (region 2). -/
theorem covFS {m : MachineData} (hpre : Pre m) {b : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) {env : Env}
    (h0 : env.regions[0]? = some (G m, 3712)) (hr : env.regions[2]? = some (slotA m b, 64)) :
    ∀ p ∈ [((0 : Nat), (0 : Nat), (3712 : Nat)), (2, 0, 64)], ∀ bb sz, env.regions[p.1]? = some (bb, sz) →
      ∀ a : BitVec 64, bb.toNat + p.2.1 ≤ a.toNat → a.toNat < bb.toNat + p.2.2 → Wt m a := by
  intro p hp bb sz hb a ha1 ha2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact covG hpre a ha1 ha2
  · rw [hr, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hs := slot_nat hpre (o := 0) h1 h2 (by decide)
    rw [BitVec.add_zero] at hs
    have o0 := hpre.oNw
    unfold NoWrap oN at o0
    have hsb : 64 * (b - sOf m) + 64 ≤ 64 * (eOf m - sOf m) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    simp only at ha1 ha2
    exact .inl (inRange_of_nat o0 (by omega) (by omega))

end

end

end X86.Pilot.NC28Model
