module

public import X86.Auto.PfxDefs
public import X86.Pilot.HashTh

/-!
# `lean_sphincs::hash::th` as views

`th(pk_seed, adrs, m)` (`Hash_th_f887c0e6`): the first two lanes of Keccak-256 of `pk_seed | adrs | m` (`thS`).
`PreV`: the window with the return slot and the output owned; the seed, the address, the message and the round
constants read-only; pure facts. `PostV`: the output is `thS` of the three inputs' bytes; `Eff` over the window and the
output; `Saved`. `specV` bridges from `hashTh`'s contract (`HashTh.Pre`/`Post`).
-/

namespace X86.Auto.ThS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Auto.Pfx (Dg dgAt)
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Pilot.HasherModel (keccak256L)
open X86.Model.Keccak (lane)

@[expose] public section

/-- **`th(pk_seed, adrs, m)`**: the first two lanes of Keccak-256 of `pk_seed | adrs | m`. -/
def thS (pk adrs pl : List UInt8) : Dg :=
  let s := keccak256L (pk ++ adrs ++ pl)
  ((lane s 0).toBitVec, (lane s 1).toBitVec)

section
variable [XHostV] [AllocModel]

/-- The owned cells: the window with the return slot, the output. -/
def own (d : MachineData) : List Rng := [(HashTh.F d, 1096), (HashTh.outOf d, 16)]

/-- The read-only cells: the seed, the address, the message, the round constants. -/
def ro (d : MachineData) : List Rng :=
  [(HashTh.pkOf d, 16), (HashTh.adOf d, 32), (HashTh.msOf d, HashTh.mlOf d), (tbl rcL, 192)]

/-- **The precondition as views.** -/
structure PreV (d : MachineData) : Prop where
  sep : Sep d.dmem (own d) (ro d)
  sp : 1088 ≤ (rspOf d).toNat
  al : (rspOf d).toNat % 16 = 8
  df : d.df = false
  pLt : (HashTh.pkOf d).toNat + 16 < 2 ^ 64
  aLt : (HashTh.adOf d).toNat + 32 < 2 ^ 64
  mLt : (HashTh.msOf d).toNat + HashTh.mlOf d < 2 ^ 64
  ml0 : 0 < HashTh.mlOf d
  rcAt : BytesAt d.dmem (tbl rcL) rcBytes

/-- **The postcondition as views**: the output `th` of the seed, the address and the message. -/
def PostV (d d' : MachineData) : Prop :=
  dgAt d'.dmem (HashTh.outOf d) =
      thS (bytesOf d.dmem (HashTh.pkOf d) 16) (bytesOf d.dmem (HashTh.adOf d) 32)
        (bytesOf d.dmem (HashTh.msOf d) (HashTh.mlOf d)) ∧
    Eff d.dmem d'.dmem [(HashTh.F d, 1088), (HashTh.outOf d, 16)] ∧ Saved d d'

/-- **`th`'s precondition from views.** -/
theorem preV {d : MachineData} (h : PreV d) : HashTh.Pre d := by
  have hS := h.sep
  have mF : (HashTh.F d, 1096) ∈ own d := by simp [own]
  have mO : (HashTh.outOf d, 16) ∈ own d := by simp [own]
  have mP : (HashTh.pkOf d, 16) ∈ ro d := by simp [ro]
  have mA : (HashTh.adOf d, 32) ∈ ro d := by simp [ro]
  have mM : (HashTh.msOf d, HashTh.mlOf d) ∈ ro d := by simp [ro]
  have mR : (tbl rcL, 192) ∈ ro d := by simp [ro]
  have cF := hS.cell (List.mem_append_left _ mF)
  have cO := hS.cell (List.mem_append_left _ mO)
  have cP := hS.cell (List.mem_append_right _ mP)
  have cA := hS.cell (List.mem_append_right _ mA)
  have cM := hS.cell (List.mem_append_right _ mM)
  have cR := hS.cell (List.mem_append_right _ mR)
  have hoF := (hS.ap_own (i := 1) (j := 0) rfl rfl (by decide)).apart (Nat.succ_pos _) (Nat.succ_pos _)
  exact ⟨h.sp, cF.1, cF.2.1, h.al, h.df, cO.1, cO.2.1, hoF, cP.1, h.pLt,
    hS.apart_ro mF mP (Nat.succ_pos _) (Nat.succ_pos _), cA.1, h.aLt,
    hS.apart_ro mF mA (Nat.succ_pos _) (Nat.succ_pos _), cM.1, h.mLt, hS.apart_ro mF mM (Nat.succ_pos _) h.ml0,
    h.rcAt, cR.2.1, hS.apart_ro mF mR (Nat.succ_pos _) (Nat.succ_pos _)⟩

omit [XHostV] in
/-- `PostV` from `hashTh`'s postcondition. -/
theorem postV {d d' : MachineData} (q : HashTh.Post d d') : PostV d d' := by
  obtain ⟨q0, q1, hs, hsv⟩ := q
  refine ⟨?_, ⟨hs.mono fun a h => ?_, hsv.2.1⟩, hsv⟩
  · unfold dgAt thS
    rw [q0, q1]
    rfl
  · rcases h with h | h
    · exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩
    · exact .inl ⟨_, List.mem_cons_self .., h⟩

/-- **The contract as views**, from `hashTh`'s. -/
theorem specV {e : Int64} (h : Spec e HashTh.Pre HashTh.Post) : Spec e PreV PostV := fun d hp =>
  (h d (preV hp)).mono fun _ ⟨a, b, q⟩ => ⟨a, b, postV q⟩

end

end

end X86.Auto.ThS
