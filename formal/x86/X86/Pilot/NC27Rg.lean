module

public import X86.Pilot.NC27
public import X86.Pilot.NC26RgDefs

/-!
# `New_call_27` keeping the registry's invariant

`TfBRg`: `transform_block`'s postcondition with `RegKept` and, when the entry has `Alloc.RegInv`, every registry entry
as at the entry. `specKRg`: `NC27.specL` with the clause `RegKept` and that restoration (`LRg`), which gives
`NC27.PostKRg` (`RegInv` from the entry's through the restored registry and the data memory kept).
-/

namespace X86.Pilot.NC27

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_5cc2dc65
open X86.Pilot.DispatchAlloc (RegKept)

@[expose] public section

section
variable [AllocModel]

/-- `transform_block`'s postcondition with `RegKept`, and the registry as at the entry when the entry has
`RegInv`. -/
def TfBRg (m m' : MachineData) : Prop :=
  TfB.PostK m m' ∧ (RegInv m.dmem → ∀ q, live m'.dmem q = live m.dmem q)

/-- `RegKept`, and the registry as at the entry when the entry has `RegInv`. -/
def LRg (m d : MachineData) : Prop := RegKept m d ∧ (RegInv m.dmem → ∀ q, live d.dmem q = live m.dmem q)

theorem lvOk_rg : LvOk LRg :=
  ⟨fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun h e => ⟨fun q hq => by rw [e]; exact h.1 q hq,
    fun r q => by rw [e]; exact h.2 r q⟩⟩

variable [XHostV] {R : Nat}

/-- **The contract keeping `RegInv`**, given `transform_block`'s restoring the registry. -/
theorem specKRg {k : Nat} (hp : Placed code k) (htf : Spec (Labels.label tfL) TfB.Pre TfBRg) :
    Spec (Host.addrOf k) (Pre R) (PostKRg R) :=
  Spec.post (specL lvOk_rg hp htf (fun _ _ h => h.1.1) fun _ _ _ h1 hk h2 => ⟨fun q hq =>
      (h2.1.2 q (hk q hq)).trans (h1.1 q hq), fun r q =>
      (h2.2 (Reg0Alloc.regInv_same r (h1.2 r) hk) q).trans (h1.2 r q)⟩)
    fun _ _ _ ⟨hd, hf, hl, hs⟩ => ⟨⟨hd, hf, hl.1, hs⟩, fun r => Reg0Alloc.regInv_same r (hl.2 r) hs.2.1⟩

end

end

end X86.Pilot.NC27
