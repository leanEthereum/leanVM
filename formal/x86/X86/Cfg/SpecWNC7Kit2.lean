module

public import X86.Cfg.SpecWNC7Kit
public import X86.Cfg.SpecWLibc
public import X86.Cfg.SpecWMemcpy
public import X86.Cfg.SpecWMemset
public import X86.Cfg.SpecWTranspose64
public import X86.Pilot.NC7Steps3

/-!
# The Keccak permutation's pool task, every step's writes confined: callee windows

The allocator's stack window below the frame (`winWt7`), `free`'s window on a block allocated since the entry
(`freeWin7`), `transpose64`'s (`trWin7`), and `memset`'s or `memcpy`'s on a frame range or a range in the window
(`frWin7`, `mcWin7`).
-/

@[expose] public section

namespace X86.Pilot.NC7Inv1

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC7Steps3

variable [XHostV] [AllocModel]

/-- The bytes `[G - c, G)` below the frame, `c ≤ WIN`. -/
theorem belowWt7 {m : MachineData} (hpre : Pre m) {c : Nat} (hc : c ≤ WIN) :
    ∀ q, InRange (G m - BitVec.ofNat 64 c) c q → Wt m q := by
  intro q h
  obtain ⟨e, hG, h3⟩ := nums hpre
  have ht : (G m - BitVec.ofNat 64 c).toNat = (G m).toNat - c := toNat_below (by omega)
  rw [inRange_iff (by omega), ht] at h
  exact covWB hpre (by omega) (by omega)

/-- An allocator call's stack window, RSP at the frame's base. -/
theorem winWt7 {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = G m) : ∀ q, Alloc.Win d q → Wt m q := by
  intro q h
  have hW : WIN = stack + 96 := rfl
  unfold Alloc.Win Alloc.win at h
  rw [hsp] at h
  exact belowWt7 hpre (by omega) q h

/-- `free`'s window: its stack and a block allocated since the entry. -/
theorem freeWin7 {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = G m) {n : Nat}
    (hb : Blk m d.dmem (reg d .rdi) n) : ∀ q, Alloc.OldWin d q → Wt m q := by
  rintro q (h | h)
  · exact winWt7 hpre hsp q h
  · unfold Alloc.oldOf at h
    rw [hb.lv, Option.getD_some] at h
    have hn := hb.nw
    unfold NoWrap at hn
    rw [inRange_iff hn] at h
    exact covBlk7 (lo := 0) (hi := n) hb (Nat.le_refl _) q (by omega) h.2

/-- A frame range `[o, o + n)` and the red zone below the frame. -/
theorem frWin7 {m : MachineData} (hpre : Pre m) {o n : Nat} (hon : o + n ≤ 41712) :
    ∀ q, InRange (G m + BitVec.ofNat 64 o) n q ∨ InRange (G m - BitVec.ofNat 64 40) 40 q → Wt m q := by
  obtain ⟨e, hG, h3⟩ := nums hpre
  have hW : WIN = stack + 96 := rfl
  rintro q (h | h)
  · have eo : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by omega), eo] at h
    exact covGo7 hpre (o := o) (n := n) hon q (by omega) (by omega)
  · exact belowWt7 hpre (by omega) q h

/-- `memcpy`'s window: a destination in the window and the red zone below the frame. -/
theorem mcWin7 {m : MachineData} (hpre : Pre m) {dst : BitVec 64} {n : Nat} (hd : ∀ q, InRange dst n q → Wt m q) :
    ∀ q, InRange dst n q ∨ InRange (G m - BitVec.ofNat 64 40) 40 q → Wt m q := by
  have hW : WIN = stack + 96 := rfl
  rintro q (h | h)
  · exact hd q h
  · exact belowWt7 hpre (by omega) q h

/-- `transpose64`'s window: its block at frame 184 and the 96 bytes below the frame. -/
theorem trWin7 {m d : MachineData} (hpre : Pre m) (hdi : reg d .rdi = G m + BitVec.ofNat 64 184)
    (hsp : rspOf d = G m) : ∀ q, Transpose64.Wt d q → Wt m q := by
  have hW : WIN = stack + 96 := rfl
  rintro q (h | h)
  · exact frWin7 hpre (o := 184) (n := 512) (by decide) q (.inl (by rw [← hdi]; exact h))
  · unfold Transpose64.B at h
    rw [hsp] at h
    exact belowWt7 hpre (by omega) q h

end X86.Pilot.NC7Inv1
