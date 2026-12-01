module

public import X86.Cfg.SpecWKit
public import X86.Cfg.SpecWXTac
public import X86.Cfg.SpecWXTac2
public import X86.Cfg.SpecWLibc
public import X86.Pilot.NC35FinKit2
public import X86.Pilot.NC35BodyTask
public import X86.Pilot.NC35TurnDefs

/-!
# `Terms::project`'s pool task, every step's writes confined: the window, the covers, the steps' statements

`Wt m`: the post's `XT` (the range's outputs, the registry, the stack, the bytes not data memory at the entry).
Covers: the frame from `F m`, `G m` or `SA m` (`covF`, `covG`, `covSA`), a block fresh at the task's head (`covNB`),
an output slot (`covOut`), what the prelude may write (`wtW0`), a stack byte (`wtStk`). The pilot's interfaces
(`TaskOk`, `PreludeOk`, `HTurnOk`, `FinishOk`, the turn's and `finish`'s steps) over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC35Model

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyKit

section
variable [AllocModel]

/-- What every step may write: the range's outputs, the registry, the stack and the callees' window below the return
address, the bytes not data memory at the entry (the post's `XT`). -/
def Wt (m : MachineData) (q : BitVec 64) : Prop := XT m (eOf m) q

/-- A byte of the stack. -/
theorem covZ {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h1 : (Z m).toNat ≤ q.toNat)
    (h2 : q.toNat < (Z m).toNat + (stack + 8200)) : Wt m q := by
  have hn := hpre.kNw
  unfold NoWrap at hn
  exact .inr (.inr (.inl (inRange_of_nat hn h1 h2)))

/-- The frame from `F m`. -/
theorem covF {m : MachineData} (hpre : Pre m) (a : BitVec 64) (h1 : (F m).toNat + 0 ≤ a.toNat)
    (h2 : a.toNat < (F m).toNat + 5920) : Wt m a := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := geoF hpre
  have hs := hpre.sp
  exact covZ hpre (by omega_only [h1, f1]) (by omega_only [h2, f2, g0, g1, hs])

/-- The frame from `G m`. -/
theorem covG {m : MachineData} (hpre : Pre m) (a : BitVec 64) (h1 : (G m).toNat + 0 ≤ a.toNat)
    (h2 : a.toNat < (G m).toNat + 5888) : Wt m a := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hs := hpre.sp
  exact covZ hpre (by omega_only [h1, g3]) (by omega_only [h2, g4, g0, g1, hs])

/-- The pushes and the return address, from `SA m`. -/
theorem covSA {m : MachineData} (hpre : Pre m) (a : BitVec 64) (h1 : (SA m).toNat + 0 ≤ a.toNat)
    (h2 : a.toNat < (SA m).toNat + 56) : Wt m a := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hs := hpre.sp
  exact covZ hpre (by omega_only [h1, g0, g1, g3, g4]) (by omega_only [h2, g0, g1, hs])

omit [AllocModel] in
/-- A byte not data memory at a later point was not at the entry. -/
theorem none_back' {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  cases hd : d.get? q with
  | none => rfl
  | some v => have := hk q (by rw [hd]; rfl); rw [h] at this; exact absurd this (by decide)

/-- A byte not data memory at a later point. -/
theorem wtNone {m : MachineData} {d : DataMem} (hk : Kept m.dmem d) {q : BitVec 64} (h : d.get? q = none) :
    Wt m q :=
  .inr (.inr (.inr (none_back' hk h)))

/-- The registry. -/
theorem wtBase {m : MachineData} {q : BitVec 64} (h : InRange base size q) : Wt m q := .inr (.inl h)

/-- What the prelude may write (`W0`). -/
theorem wtW0 {m : MachineData} {d0 : DataMem} (hk : Kept m.dmem d0) {q : BitVec 64}
    (h : W0 m d0 q) : Wt m q := by
  rcases h with h | h | h
  · exact .inr (.inr (.inl h))
  · exact wtBase h
  · exact wtNone hk h

/-- Bytes `[lo, hi)` of a block fresh at `d0`. -/
theorem covBlk {m : MachineData} {d0 : DataMem} (hk : Kept m.dmem d0) {p : BitVec 64} {n lo hi : Nat}
    (hfr : ∀ i < n, d0.get? (p + BitVec.ofNat 64 i) = none) (hhi : hi ≤ n) (a : BitVec 64)
    (h1 : p.toNat + lo ≤ a.toNat) (h2 : a.toNat < p.toNat + hi) : Wt m a := by
  have hle : p ≤ a := BitVec.le_def.mpr (by omega)
  have h := hfr (a - p).toNat (by rw [BitVec.toNat_sub_of_le hle]; omega)
  rw [show p + BitVec.ofNat 64 (a - p).toNat = a by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at h
  exact wtNone hk h

/-- Bytes `[lo, hi)` of a block allocated by the task (`NB`). -/
theorem covNB {m : MachineData} {d0 d : DataMem} (hk : Kept m.dmem d0) {p : BitVec 64} {n lo hi : Nat}
    (h : NB d0 d p n) (hhi : hi ≤ n) : ∀ a : BitVec 64, p.toNat + lo ≤ a.toNat → a.toNat < p.toNat + hi → Wt m a :=
  covBlk hk h.fresh hhi

/-- Output slot `b` of the range. -/
theorem covOut {m : MachineData} (hpre : Pre m) {b : Nat} (h1 : sOf m ≤ b) (h2 : b < eOf m) (a : BitVec 64)
    (ha1 : (outE m b).toNat + 0 ≤ a.toNat) (ha2 : a.toNat < (outE m b).toNat + 24) : Wt m a := by
  obtain ⟨o0, -⟩ := nums hpre
  have e := out_nat hpre h1 h2
  exact .inl (slot_in hpre h1 h2 (inRange_of_nat (by omega_only [o0, e, h1, h2]) (by omega_only [ha1])
    (by omega_only [ha2])))

end

end X86.Pilot.NC35Model

namespace X86.Pilot.NC35Model

open X86.Sym

/-- Two ranges' writes, each region's cover. -/
theorem cov2 {env : Env} {o : Option (List Leaf)} {lv : List Leaf} (hw : o = some lv) {r lo hi lo' hi' : Nat}
    (h : allWithin o [(0, lo, hi), (r, lo', hi')] = true) {b0 b1 : BitVec 64} {sz0 sz1 : Nat}
    (hb0 : env.regions[0]? = some (b0, sz0)) (hb1 : env.regions[r]? = some (b1, sz1)) {W : BitVec 64 → Prop}
    (hW0 : ∀ a : BitVec 64, b0.toNat + lo ≤ a.toNat → a.toNat < b0.toNat + hi → W a)
    (hW1 : ∀ a : BitVec 64, b1.toNat + lo' ≤ a.toNat → a.toNat < b1.toNat + hi' → W a) :
    AllOf (fun lf => ∀ a, Written env lf.S a → W a) lv :=
  allWithin_cov hw h fun p hp b sz hb a h1 h2 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [hb0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact hW0 a h1 h2
    · rw [hb1] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact hW1 a h1 h2

/-- Two ranges' writes, the second in a region the environment lacks. -/
theorem cov2N {env : Env} {o : Option (List Leaf)} {lv : List Leaf} (hw : o = some lv) {r lo hi lo' hi' : Nat}
    (h : allWithin o [(0, lo, hi), (r, lo', hi')] = true) {b0 : BitVec 64} {sz0 : Nat}
    (hb0 : env.regions[0]? = some (b0, sz0)) (hb1 : env.regions[r]? = none) {W : BitVec 64 → Prop}
    (hW0 : ∀ a : BitVec 64, b0.toNat + lo ≤ a.toNat → a.toNat < b0.toNat + hi → W a) :
    AllOf (fun lf => ∀ a, Written env lf.S a → W a) lv :=
  allWithin_cov hw h fun p hp b sz hb a h1 h2 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [hb0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact hW0 a h1 h2
    · rw [hb1] at hb
      exact absurd hb (by simp)

end X86.Pilot.NC35Model

namespace X86.Pilot.NC35Model

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC35Steps1 X86.Pilot.NC35FinKit2

variable [AllocModel]

/-- A stack byte below the frame's pushes (`StkW`). -/
theorem wtStk {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat)} {q : BitVec 64} (h : StkW m lim q) :
    Wt m q := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hs := hpre.sp
  exact covZ hpre h.1.1 (by omega_only [h.1.2, g0, g1, hs])

end X86.Pilot.NC35Model

namespace X86.Pilot.NC35Model

open X86.Sym X86.Alloc X86.AllocModel

section
variable [AllocModel] [XHostV]

/-- **The body**, the hypothesis the spec takes: from a task's head to its end. Its proof takes the callees'
contracts (`from_elem`, `posix_memalign`, `memset`, `memcpy`, `whir_lanes::row` (two), `xmul::x_at` (two),
`end_run`, `mul_base_unreduced`, `Acc8::reduce`, `dot`, `free`) and the extra precondition `P` (the closure's
cells, `Terms`, `Sequences` read-only and apart from the stack and outputs; the Rust's invariants). -/
def TaskOkW (k : Nat) (P : MachineData → Prop) (V : MachineData → Nat → Nat → BitVec 64) : Prop :=
  ∀ m, Pre m → P m → ∀ task st, AtH k m task st → Eventually (wstepX Alloc.Reg (Wt m)) (At852 k m V task
      st.data.dmem) st

end

end X86.Pilot.NC35Model

namespace X86.Pilot.NC35Body

open X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.NC35Model
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.MulUnreduced (kar)
open X86.Pilot.FieldDot (xs)

section
variable [AllocModel] [XHostV]

/-- **One turn of the `h` loop** (134 to 134 or 600, `.LNew_call_77bcc9ac_15` to its back edge at 596): `sequences.block`
(`whir_lanes::row`, `x_at`, `memcpy`, `memset`), `feed` (`end_run`, `memcpy`, `mul_base_unreduced`, `memset`,
`memcpy`), to the next block's head, or past the range's last block to `finish`'s start. -/
def HTurnOkW (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t h d0 A st, At134 k m t h d0 A st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At134 k m t (h + 1) d0 A st' ∨ At600 k m t d0 A st') st

/-- **`finish` and the frees** (600 to 852): `end_run`, `from_elem` for the row, the claims' `dot`s, the rings'
`Acc8::reduce`s and transposes (`memcpy`, `memset`), the vector moved to frame 1696, `free(q)` and `free(runs)`. -/
def FinishOkW (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A st, At600 k m t d0 A st → Eventually (wstepX Alloc.Reg (Wt m)) (At852 k m V35 t d0) st

end

end X86.Pilot.NC35Body

namespace X86.Pilot.NC35BodyTask

open X86.Sym X86.Pilot.NC35Model X86.Pilot.NC35Body

section
variable [AllocModel] [XHostV]

/-- **The prelude** (32 to 134): from a task's head to the `h` loop's head at the range's first block, the head's
memory the cuts' `d0`. -/
def PreludeOkW (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t st, AtH k m t st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => ∃ A, At134 k m t (bS m t) st.data.dmem A st') st

end

end X86.Pilot.NC35BodyTask

namespace X86.Pilot.NC35FinDefs

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body

section
variable [AllocModel] [XHostV]

/-- `end_run` and `from_elem` (600 to 612). -/
def S600W (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A st, At600 k m t d0 A st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => ∃ rc rp, A612 k m t d0 A rc rp st') st

/-- To the claims (612 to 633 or 702). -/
def S612W (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp st, A612 k m t d0 A rc rp st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C633 k m t d0 A rc rp 0 st' ∨ C702 k m t d0 A rc rp st') st

/-- A pattern's head (633 to 649, 633 or 702). -/
def S633W (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp p st, C633 k m t d0 A rc rp p st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C649 k m t d0 A rc rp p 0 st' ∨ C633 k m t d0 A rc rp (p + 1) st' ∨
      C702 k m t d0 A rc rp st') st

/-- A claim (649 to 649, 633 or 702), `dot` if its range meets the task's. -/
def S649W (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp p i st, C649 k m t d0 A rc rp p i st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C649 k m t d0 A rc rp p (i + 1) st' ∨
      C633 k m t d0 A rc rp (p + 1) st' ∨ C702 k m t d0 A rc rp st') st

/-- To the rings (702 to 724 or 835). -/
def S702W (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp st, C702 k m t d0 A rc rp st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C724 k m t d0 A rc rp 0 st' ∨ C835 k m t d0 A rc rp st') st

/-- A ring's sums copied (724 to 735). -/
def S724W (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp b st, C724 k m t d0 A rc rp b st →
    Eventually (wstepX Alloc.Reg (Wt m)) (C735 k m t d0 A rc rp b 0) st

/-- A sum reduced (735 to 735 or, past the last, the slices copied, 760). -/
def S735W (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp b j st, C735 k m t d0 A rc rp b j st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C735 k m t d0 A rc rp b (j + 1) st' ∨ C760 k m t d0
        A rc rp b st') st

/-- The table zeroed (760 to 775). -/
def S760W (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp b st, C760 k m t d0 A rc rp b st →
    Eventually (wstepX Alloc.Reg (Wt m)) (C775 k m t d0 A rc rp b 0) st

/-- A slice's head (775 to 782, 775 or, past the last, the table copied, 809). -/
def S775W (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp b n st, C775 k m t d0 A rc rp b n st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => (∃ lo hi, C782 k m t d0 A rc rp b n lo hi st') ∨
      C775 k m t d0 A rc rp b (n + 1) st' ∨ C809 k m t d0 A rc rp b st') st

/-- A slice's bit (782 to 782 with fewer bits, 775 or 809). -/
def S782W (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp b n lo hi st, C782 k m t d0 A rc rp b n lo hi st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => (∃ lo' hi', (hi'.toNat * 2 ^ 64 + lo'.toNat <
      hi.toNat * 2 ^ 64 + lo.toNat) ∧ C782 k m t d0 A rc rp b n lo' hi' st') ∨
      C775 k m t d0 A rc rp b (n + 1) st' ∨ C809 k m t d0 A rc rp b st') st

/-- To the ring's row loop (809 to 818, or with no term in the row, 724 or 835). -/
def S809W (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp b st, C809 k m t d0 A rc rp b st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C818 k m t d0 A rc rp b 0 st' ∨ C724 k m t d0 A rc rp (b + 1) st' ∨
      C835 k m t d0 A rc rp st') st

/-- A term of the ring (818 to 818, 724 or 835). -/
def S818W (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp b w st, C818 k m t d0 A rc rp b w st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C818 k m t d0 A rc rp b (w + 1) st' ∨
      C724 k m t d0 A rc rp (b + 1) st' ∨ C835 k m t d0 A rc rp st') st

/-- The vector moved and the frees (835 to 852). -/
def S835W (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t d0 A rc rp st, C835 k m t d0 A rc rp st →
    Eventually (wstepX Alloc.Reg (Wt m)) (At852 k m V35 t d0) st

end

end X86.Pilot.NC35FinDefs

namespace X86.Pilot.NC35TurnDefs

open X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body

section
variable [AllocModel] [XHostV]

/-- `sequences.block` (134 to 234). -/
def BlkOkW (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t h d0 A st, At134 k m t h d0 A st → Eventually (wstepX Alloc.Reg (Wt m)) (B234 k m t h d0 A) st

/-- `feed`'s prefix (234 to 262): the equality with `last`, `end_run` and `memcpy` unless equal. -/
def PfxOkW (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t h d0 A st, B234 k m t h d0 A st → Eventually (wstepX Alloc.Reg (Wt m)) (F262 k m t h d0 A) st

/-- Into the patterns' loop (262 to 284, or 457 without patterns). -/
def PatInOkW (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t h d0 A st, F262 k m t h d0 A st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => L284 k m t h d0 A 0 st' ∨ A457 k m t h d0 A st') st

/-- A pattern's turn (284 to 284 or 457): `active`, the copy or `dot_block`. -/
def PatTurnOkW (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t h d0 A p st, L284 k m t h d0 A p st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => L284 k m t h d0 A (p + 1) st' ∨ A457 k m t h d0 A st') st

/-- Into the rings' loop (457 to 471, or 592 without rings). -/
def RingInOkW (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t h d0 A st, A457 k m t h d0 A st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => L471 k m t h d0 A 0 st' ∨ A592 k m t h d0 A st') st

/-- A ring's turn (471 to 471 or 592): the mass, the transpose and `fold` if the run had none. -/
def RingTurnOkW (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t h d0 A b st, L471 k m t h d0 A b st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => L471 k m t h d0 A (b + 1) st' ∨ A592 k m t h d0 A st') st

/-- The turn's end (592 to 134 or 600). -/
def TailOkW (k : Nat) : Prop :=
  ∀ m, Pre m → BP m → ∀ t h d0 A st, A592 k m t h d0 A st →
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => At134 k m t (h + 1) d0 A st' ∨ At600 k m t d0 A st') st

end

end X86.Pilot.NC35TurnDefs

end
