module

public import X86.Pilot.LeafBalanceRootKit2

/-!
# `prove_balance`: pieces for writes into owned blocks

`Body.ownedKeep`: `Body` through writes to the stack and the owned blocks, data memory kept. `Own.keepK`: `Own` through
a change keeping the registry and data memory. `muByte`: the walks' test of `mu`'s low bit.
-/

namespace X86.Pilot.LeafBalanceRoot

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes PSOk esAt vecE)

@[expose] public section

/-- The walks' test of `mu`'s low bit (byte 0 of frame 80). -/
theorem muByte [Labels] (E : Env) {mu : Nat} (hmu : E.load 0 112 1 = BitVec.ofNat 64 (mu % 256)) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 112 1) (.lit 1)) (.lit 0)).eval E = decide (mu % 2 = 0) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hmu]
  simp only [low, ext, Width.bits]
  have : ((BitVec.ofNat 64 (mu % 256)).setWidth 8 &&& (BitVec.ofNat 64 1).setWidth 8).toNat = mu % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.and_one_is_mod]
    omega
  generalize (BitVec.setWidth 8 (BitVec.ofNat 64 (mu % 256)) &&& BitVec.setWidth 8 1#64) = X at this ⊢
  have e : BitVec.setWidth 8 (BitVec.setWidth 64 X) = X := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have := X.isLt
    omega
  rw [e, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    rw [h] at this
    simp at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [this, h]
    rfl

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

omit [XHostV] in
/-- **`Own` through a change** keeping the registry, data memory, the prover state's bytes and its vectors' blocks. -/
theorem Own.keepK {d d' : DataMem} {rs : List (BitVec 64 × Nat)} (h : Own K m d rs) (hl : ∀ q, live d' q = live d q)
    (hk : Kept d d') (hps : ∀ q, PsBytes d' (psR m) q → PsBytes d (psR m) q)
    (hpc : ∀ q, PsCap d' (psR m) q → PsCap d (psR m) q) : Own K m d' rs :=
  ⟨fun r hr h0 => by
    obtain ⟨o1, o2, o3⟩ := h.live r hr h0
    exact ⟨by rw [hl]; exact o1, o2.of_kept hk, o3⟩, h.new, h.sep, fun r hr i hi hp => h.ps r hr i hi (hps _ hp),
    fun r hr i hi hp => h.pc r hr i hi (hpc _ hp)⟩

omit [XHostV] in
/-- **A vector of levels one longer**: its header's capacity and pointer kept, its length one more, its first levels
and their blocks kept, the new top in place. -/
theorem levelsPush {d d' : DataMem} {v : BitVec 64} {ls : List (List V × Ones)} {lv : List V × Ones}
    (h : LevelsAt d v ls) (hcap : ls.length < capAt d v)
    (h0 : word d' v = word d v) (h8 : ptrAt d' v = ptrAt d v) (h16 : lenAt d' v = ls.length + 1)
    (hlv : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v))
    (hm : Mapped d' (ptrAt d v) (capAt d v * 48))
    (hel : ∀ i < ls.length, Ag d d' (at' (ptrAt d v) (48 * i)) 48)
    (he : ∀ i < ls.length, ∀ r ∈ lvBlks d (at' (ptrAt d v) (48 * i)), Ag d d' r.1 r.2)
    (hle : ∀ i < ls.length, ∀ r ∈ lvBlks d (at' (ptrAt d v) (48 * i)), r.2 ≠ 0 → live d' r.1 = live d r.1)
    (htop : LvAt d' (at' (ptrAt d v) (48 * ls.length)) lv) :
    LevelsAt d' v (ls ++ [lv]) ∧
      levBlks d' v = levBlks d v ++ lvBlks d' (at' (ptrAt d v) (48 * ls.length)) := by
  obtain ⟨hv, hlen, hels⟩ := h
  have hc : capAt d' v = capAt d v := by unfold capAt; rw [h0]
  have hE : ∀ i (hi : i < ls.length), LvAt d' (at' (ptrAt d v) (48 * i)) ls[i] ∧
      lvBlks d' (at' (ptrAt d v) (48 * i)) = lvBlks d (at' (ptrAt d v) (48 * i)) := fun i hi =>
    LvAt.congr (hels i hi) (hel i hi) (he i hi) (hle i hi)
  refine ⟨⟨⟨by rw [h16, hc]; omega, by rw [hc]; exact hv.capOk, fun hc0 => ?_⟩, by
    rw [h16, List.length_append]; rfl, fun i hi => ?_⟩, ?_⟩
  · rw [hc] at hc0 ⊢
    rw [h8]
    obtain ⟨o1, o2, -, o4, o5, o6⟩ := hv.own hc0
    exact ⟨o1, by rw [hlv hc0]; exact o2, hm, o4, o5, o6⟩
  · rw [h8]
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < ls.length
    · rw [List.getElem_append_left hlt]; exact (hE i hlt).1
    · obtain rfl : i = ls.length := by omega
      rw [List.getElem_append_right (Nat.le_refl _)]
      simpa using htop
  · unfold levBlks
    rw [h16, List.range_succ, List.flatMap_append, h8, hlen]
    have hb : blkR d' v 48 = blkR d v 48 := by simp only [blkR, blkAt, capAt, h0, h8]; rfl
    rw [hb, flatMap_congr' fun i hi => (hE i (List.mem_range.mp hi)).2]
    simp

omit [XHostV] in
/-- **The top pushed back alone**: its values' header rewritten as it was, its runs empty. -/
theorem lvTop {d d' : DataMem} {a : BitVec 64} {vs : List V} (hv : VecAt d a 16) (he : vecE d a = vs)
    (w0 : word d' a = word d a) (w8 : ptrAt d' a = ptrAt d a) (w16 : lenAt d' a = lenAt d a)
    (hb : Ag d d' (ptrAt d a) (capAt d a * 16))
    (hl : capAt d a ≠ 0 → live d' (ptrAt d a) = live d (ptrAt d a))
    (r0 : word d' (at' a 24) = 0#64) (r16 : word d' (at' a 40) = 0#64) :
    LvAt d' a (vs, []) ∧ lvBlks d' a = [blkR d a 16, (ptrAt d' (at' a 24), 0)] := by
  have hc : capAt d' (at' a 24) = 0 := by unfold capAt; rw [r0]; rfl
  have hl0 : lenAt d' (at' a 24) = 0 := by
    unfold lenAt; rw [show at' a 24 + BitVec.ofNat 64 16 = at' a 40 from at_at _ _ _, r16]; rfl
  refine ⟨⟨vecAt_move hv (by decide) w0 w8 (Nat.le_of_eq w16) hl hb fun hc => (hv.own hc).2.2.2.2.2,
    by rw [vecE_move hv w8 w16 (by rw [Nat.mul_comm]; exact hb)]; exact he,
    ⟨⟨by rw [hl0, hc]; exact Nat.le_refl _, by rw [hc]; decide, fun h => absurd hc h⟩, by rw [hl0]; rfl⟩⟩, ?_⟩
  have hbv : blkR d' a 16 = blkR d a 16 := by simp only [blkR, blkAt, capAt, w0, w8]; rfl
  unfold lvBlks
  rw [hbv]
  simp only [blkR, blkAt, hc, ite_true]

end

end

end X86.Pilot.LeafBalanceRoot
