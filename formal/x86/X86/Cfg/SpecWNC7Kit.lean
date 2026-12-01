module

public import X86.Cfg.SpecWNC35Kit
public import X86.Pilot.NC7Round1

/-!
# The Keccak permutation's pool task, every step's writes confined: the window, the covers, the steps' statements

`Wt m`: the post's `XT` (the frame and windows, the range's slots, the registry, the bytes not data memory at the
entry). Covers: the frame (`covG7`, `covGo7`), a block allocated since the entry (`covBlk7`), a slot (`covSlot7`). The
pilot's interfaces (`RoundOk`, `RoundA`, `RoundB`) over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Inv1

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC7Model

section
variable [AllocModel] [XHostV]

/-- What every step may write: the post's `XT` (the frame and the callees' windows below the return address, the
range's slots, the registry, the bytes not data memory at the entry). -/
def Wt (m : MachineData) (q : BitVec 64) : Prop := XT m (eOf m) q

/-- A byte of the frame and windows. -/
theorem covWB {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h1 : (WB m).toNat ≤ q.toNat)
    (h2 : q.toNat < (WB m).toNat + (WIN + 41712)) : Wt m q := by
  have hn := hpre.fNw
  unfold NoWrap at hn
  exact .inl (inRange_of_nat (by omega_only [hn]) h1 h2)

/-- The frame from `G m`, below the return address. -/
theorem covG7 {m : MachineData} (hpre : Pre m) (a : BitVec 64) (h1 : (G m).toNat + 0 ≤ a.toNat)
    (h2 : a.toNat < (G m).toNat + 41712) : Wt m a := by
  obtain ⟨g0, g1⟩ := X86.Pilot.NC7Steps1.geo hpre
  have hs := hpre.sp
  exact covWB hpre (by omega_only [h1, g0, g1, hs]) (by omega_only [h2, g0, g1, hs])

/-- Bytes `[o, o + n)` of the frame. -/
theorem covGo7 {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n ≤ 41712) (a : BitVec 64)
    (h1 : (G m + BitVec.ofNat 64 o).toNat + 0 ≤ a.toNat) (h2 : a.toNat < (G m + BitVec.ofNat 64 o).toNat + n) :
    Wt m a := by
  obtain ⟨g0, g1⟩ := X86.Pilot.NC7Steps1.geo hpre
  have hs := hpre.sp
  have hr := (rspOf m).isLt
  have e : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega_only [g0, hs, hr, h])
  exact covG7 hpre a (by omega_only [h1, e]) (by omega_only [h2, e, h])

omit [XHostV] in
/-- Bytes `[lo, hi)` of a block allocated since the entry. -/
theorem covBlk7 {m : MachineData} {d : DataMem} {p : BitVec 64} {n lo hi : Nat} (hb : Blk m d p n) (hhi : hi ≤ n)
    (a : BitVec 64) (h1 : p.toNat + lo ≤ a.toNat) (h2 : a.toNat < p.toNat + hi) : Wt m a := by
  have hle : p ≤ a := BitVec.le_def.mpr (by omega)
  have h := hb.fresh (a - p).toNat (by rw [BitVec.toNat_sub_of_le hle]; omega)
  rw [show p + BitVec.ofNat 64 (a - p).toNat = a by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]] at h
  exact .inr (.inr (.inr h))

omit [XHostV] in
/-- A byte not data memory at a later point. -/
theorem wtNone7 {m : MachineData} {d : DataMem} (hk : Kept m.dmem d) {q : BitVec 64} (h : d.get? q = none) :
    Wt m q :=
  .inr (.inr (.inr (X86.Pilot.NC35Model.none_back' hk h)))

/-- Output slot `g` of the range. -/
theorem covSlot7 {m : MachineData} (hpre : Pre m) {g : Nat} (hlo : sOf m ≤ g) (hhi : g < eOf m) (a : BitVec 64)
    (h1 : (slot m g).toNat + 0 ≤ a.toNat) (h2 : a.toNat < (slot m g).toNat + 24) : Wt m a := by
  have hn := hpre.oNw
  unfold NoWrap at hn
  have e : (slot m g).toNat = (slot m (sOf m)).toNat + 24 * (g - sOf m) := by
    have h0 := X86.Pilot.NC7Steps4.slot_add (m := m) hlo 0
    rw [BitVec.add_zero, Nat.add_zero] at h0
    rw [h0, toNat_add_ofNat _ _ (by omega_only [hn, hlo, hhi])]
  exact .inr (.inl (inRange_of_nat hn (by omega_only [h1, e]) (by omega_only [h2, e, hlo, hhi])))

end

end X86.Pilot.NC7Inv1

namespace X86.Pilot.NC7Inv1

open X86.Sym

/-- Two ranges' writes, each region's cover. -/
theorem cov2 {env : Env} {o : Option (List Leaf)} {lv : List Leaf} (hw : o = some lv) {r lo hi lo' hi' : Nat}
    (h : allWithin o [(0, lo, hi), (r, lo', hi')] = true) {b0 b1 : BitVec 64} {sz0 sz1 : Nat}
    (hb0 : env.regions[0]? = some (b0, sz0)) (hb1 : env.regions[r]? = some (b1, sz1)) {W : BitVec 64 → Prop}
    (hW0 : ∀ a : BitVec 64, b0.toNat + lo ≤ a.toNat → a.toNat < b0.toNat + hi → W a)
    (hW1 : ∀ a : BitVec 64, b1.toNat + lo' ≤ a.toNat → a.toNat < b1.toNat + hi' → W a) :
    AllOf (fun lf => ∀ a, Written env lf.S a → W a) lv :=
  X86.Pilot.NC35Model.cov2 hw h hb0 hb1 hW0 hW1

end X86.Pilot.NC7Inv1

namespace X86.Pilot.NC7Steps22

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Model X86.Pilot.NC7Inv1
  X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps6
  X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps15 X86.Pilot.NC7Steps16 X86.Pilot.NC7Steps18
  X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps20 X86.Pilot.NC7Steps21

section
variable [AllocModel] [XHostV]

/-- One round's body: from the round head with `r` to the latch with round `r` done. -/
def RoundOkW (k : Nat) (m : MachineData) : Prop :=
  ∀ g sP uP oP r st, H314 k m g sP uP oP r st → Eventually (wstepX Alloc.Reg (Wt m)) (N306 k m g sP uP oP r) st

end

end X86.Pilot.NC7Steps22

namespace X86.Pilot.NC7Round1

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps22

section
variable [AllocModel] [XHostV]

/-- θ, ρ and π: from the round head to the latch (round 0, `keep`), to 533 (round 0, not `keep`) or to χ's head. -/
def RoundAW (k : Nat) (m : MachineData) : Prop :=
  ∀ g sP uP oP r st, H314 k m g sP uP oP r st → Eventually (wstepX Alloc.Reg (Wt m))
    (fun st' => N306 k m g sP uP oP r st' ∨ M533 k m g sP uP oP r st' ∨ Q446 k m g sP uP oP r 0 st') st

/-- The rest of a round: from 533 or χ's head to the latch. -/
def RoundBW (k : Nat) (m : MachineData) : Prop :=
  (∀ g sP uP oP r st, M533 k m g sP uP oP r st → Eventually (wstepX Alloc.Reg (Wt m)) (N306 k m g sP uP oP r) st) ∧
    ∀ g sP uP oP r st, Q446 k m g sP uP oP r 0 st → Eventually (wstepX Alloc.Reg (Wt m)) (N306 k m g sP uP oP r) st

end

end X86.Pilot.NC7Round1

end
