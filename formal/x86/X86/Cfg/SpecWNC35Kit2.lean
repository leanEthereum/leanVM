module

public import X86.Cfg.SpecWNC35Kit
public import X86.Cfg.SpecWMemcpy
public import X86.Cfg.SpecWMemset
public import X86.Pilot.NC35FinRingKit
public import X86.Cfg.SpecWLibc

/-!
# `Terms::project`'s pool task, every step's writes confined: callee windows

A callee's window inside the task's: a stack byte, a registry byte or a byte not data memory at the call
(`wtSBN`), the first or the last (`wtSN`).
-/

@[expose] public section

namespace X86.Pilot.NC35Model

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC35FinKit2

variable [AllocModel]

/-- A stack byte, a registry byte or a byte not data memory at a later point. -/
theorem wtSBN {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {lim : List (Nat × Nat)}
    {q : BitVec 64} (h : StkW m lim q ∨ InRange base size q ∨ d.get? q = none) : Wt m q :=
  h.elim (wtStk hpre) fun h => h.elim wtBase (wtNone hk)

/-- A stack byte or a byte not data memory at a later point. -/
theorem wtSN {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {lim : List (Nat × Nat)}
    {q : BitVec 64} (h : StkW m lim q ∨ d.get? q = none) : Wt m q :=
  h.elim (wtStk hpre) (wtNone hk)

/-- Bytes `[o, o + n)` of the frame from `G m`. -/
theorem covGo {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n ≤ 5888) (a : BitVec 64)
    (h1 : (G m + BitVec.ofNat 64 o).toNat + 0 ≤ a.toNat) (h2 : a.toNat < (G m + BitVec.ofNat 64 o).toNat + n) :
    Wt m a := by
  have e := X86.Pilot.NC35Steps1.g_add hpre (o := o) (by omega_only [h])
  exact covG hpre a (by omega_only [h1, e]) (by omega_only [h2, e, h])

/-- A stack byte below the frame. -/
theorem wtZG {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : (Z m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat) :
    Wt m q := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := X86.Pilot.NC35Steps1.geo hpre
  have hs := hpre.sp
  exact covZ hpre h.1 (by omega_only [h.2, g0, g1, g4, hs])

/-- A stack byte below the pushes. -/
theorem wtZSA {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : (Z m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) :
    Wt m q := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := X86.Pilot.NC35Steps1.geo hpre
  have hs := hpre.sp
  exact covZ hpre h.1 (by omega_only [h.2, g0, g1, hs])

end X86.Pilot.NC35Model

namespace X86.Pilot.NC35Model

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC35FinRingKit

variable [AllocModel]

/-- `memcpy`'s window: a destination in the frame, its red zone below the call's RSP. -/
theorem mcWin {m : MachineData} (hpre : Pre m) {st : MachineData} {o n : Nat} (hon : o + n ≤ 5888)
    (hsp : (rspOf st).toNat + 8 = (G m).toNat) (hdst : Memcpy.dst st = G m + BitVec.ofNat 64 o)
    (hlen : Memcpy.len st = n) : ∀ q, Memcpy.Wt st q → Wt m q := fun q h =>
  wtZSA hpre (win_stk hpre (call_win hpre hon hsp q (by rw [← hdst, ← hlen]; exact h)))

/-- `memset`'s window: a destination in the frame, its red zone below the call's RSP. -/
theorem msWin {m : MachineData} (hpre : Pre m) {st : MachineData} {o n : Nat} (hon : o + n ≤ 5888)
    (hsp : (rspOf st).toNat + 8 = (G m).toNat) (hdst : Memset.dst st = G m + BitVec.ofNat 64 o)
    (hlen : Memset.len st = n) : ∀ q, Memset.Wt st q → Wt m q := fun q h =>
  wtZSA hpre (win_stk hpre (call_win hpre hon hsp q (by rw [← hdst, ← hlen]; exact h)))

end X86.Pilot.NC35Model

namespace X86.Pilot.NC35Model

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC35Steps1

variable [AllocModel]

/-- An allocator call's stack window, below an RSP inside the stack. -/
theorem winWt {m : MachineData} (hpre : Pre m) {d : MachineData} (h1 : (Z m).toNat + stack ≤ (rspOf d).toNat)
    (h2 : (rspOf d).toNat ≤ (SA m).toNat) : ∀ q, InRange (Alloc.win d) stack q → Wt m q := by
  intro q h
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hs := hpre.sp
  have hr := (rspOf d).isLt
  have hst : stack < 2 ^ 64 := by omega_only [h1, hr]
  have e : (Alloc.win d).toNat = (rspOf d).toNat - stack := by
    unfold Alloc.win
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hst]
    omega_only [h1, hr, hst]
  rw [inRange_iff (by omega_only [e, h1, hr]), e] at h
  exact covZ hpre (by omega_only [h, h1]) (by omega_only [h, h2, g0, g1, hs])

/-- `free`'s window: its stack and a block not data memory at the task's head. -/
theorem freeWinN {m d : MachineData} {d0 : DataMem} (hk : Kept m.dmem d0) {p : BitVec 64} {n : Nat}
    (hlv : live d.dmem (reg d .rdi) = some n) (hrdi : reg d .rdi = p)
    (pnone : ∀ i < n, d0.get? (p + BitVec.ofNat 64 i) = none)
    (hwin : ∀ q, InRange (Alloc.win d) stack q → Wt m q) : ∀ q, Alloc.OldWin d q → Wt m q := by
  rintro q (h | h)
  · exact hwin q h
  · unfold Alloc.oldOf at h
    rw [hlv, Option.getD_some, hrdi] at h
    rw [← off_eq p q]
    exact wtNone hk (pnone _ h)

end X86.Pilot.NC35Model
