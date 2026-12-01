module

public import X86.Auto.ViewSpec
public import X86.Pilot.GrindZero

/-!
# `ProverState::grind` at zero bits (`Grind_ce796b59`): the contract as views

`grind(&mut self, bits)` (`crates/fiat_shamir_prover/src/transcript.rs:114`): `grind_from(&mut self.fs, bits, 0)`, then
the nonce pushed on the stream if there is one. At `bits = 0` there is none: nothing is read or written beyond the
stack. `PreV`: the stack from `grind_from`'s 616-byte window to the return address (the return slot included) owned,
`bits` (ESI) zero. `PostV`: only those 648 bytes below the return slot written, `Saved`. `toClassic`: `PreV` gives
`GrindZero.Pre` and `PostV` gives `GrindZero.Post` (the views' `Sep` also asks the
stack apart from the registry, which the classic precondition does not).
-/

namespace X86.Auto.GrindZ

open X86 X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The stack the function and its callee use: down to `grind_from`'s window, 648 below the return address. -/
def S (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 648

/-- The owned cells: the stack with the return slot. -/
def own (m : MachineData) : List Rng := [(S m, 656)]

/-- **The precondition as views.** -/
structure PreV (m : MachineData) : Prop where
  sep : Sep m.dmem (own m) []
  sp : 648 ≤ (rspOf m).toNat
  bits : (reg m .rsi).toNat % 2 ^ 32 = 0

/-- **The postcondition as views.** -/
def PostV (m m' : MachineData) : Prop := PostN m m' [(S m, 648)]

omit [XHostV] in
theorem PreV.toClassic {m : MachineData} (h : PreV m) : GrindZero.Pre m := by
  have hm := h.sep.map (S m, 656) (by simp [own])
  have hn := h.sep.nw (S m, 656) (by simp [own])
  exact ⟨h.bits, hm, hn⟩

omit [XHostV] [AllocModel] in
theorem PostV.toClassic {m m' : MachineData} (h : PostV m m') : GrindZero.Post m m' :=
  ⟨h.same.mono fun a ⟨c, hc, h⟩ => by rw [List.mem_singleton.mp hc] at h; exact h, h.saved⟩

end

end

end X86.Auto.GrindZ
