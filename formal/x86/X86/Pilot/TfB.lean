module

public import X86.Pilot.TfBEntry
public import X86.Cfg.Rec

/-!
# Pilot: `AdditiveNttF64::transform_block::<[u8; 32]>`, recursive, a tail jump through `done`'s vtable

The composition: `Spec.rec_placed` on the depth `rOf` (each recursive call is on a chunk `g ≥ 1` layers shallower),
the slices' loop and the recursive calls' loop by `Sym.loop`. The entry is proved (`TfBEntry`: path A whole,
`transform_in_cache` then the tail jump into `done`'s contract; path B to the division at 65). The other steps
(`Steps`: the `Vec`'s allocation, a slice, `layers` then `free`, a recursive call) are proved in `TfBSteps`.
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Code.F.Transform_block_d4d1c2fa

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The steps, at placement `k`, given the contract below depth `n` for the recursive call. -/
structure Steps (k n : Nat) : Prop where
  alloc : ∀ m st, Pre m → At65 k m st → Eventually (stepX) (fun st' => ∃ v, At89 k m v 0 st') st
  slice : ∀ m v j st, Pre m → At89 k m v j st →
    Eventually (stepX) (fun st' => At89 k m v (j + 1) st' ∨ At104 k m v st') st
  lyFree : ∀ m v st, Pre m → At104 k m v st → Eventually (stepX) (At135 k m 0) st
  recur : ∀ m j st, Pre m → rOf m = n → At135 k m j st →
    Eventually (stepX) (fun st' => At135 k m (j + 1) st' ∨ Ret m st') st

/-- **The composition**: the contract from the steps at every depth. -/
theorem spec_of_steps {k : Nat} (hp : Placed code k)
    (htic : Spec (Labels.label ticL) TransformCache.Pre TransformCache.Post)
    (hdn : Spec (Labels.label clL) LeafHashShim.Pre LeafHashShim.Post)
    (hs : ∀ n, Spec (Labels.label selfL) (fun m => Pre m ∧ rOf m < n) Post → Steps k n) :
    Spec (Host.addrOf k) Pre Post := by
  refine Spec.rec_placed hp entry_at rOf fun n hself m ⟨hpre, hn⟩ => ?_
  have S := hs n hself
  show Eventually (stepX) (Ret m) ⟨m, Host.addrOf k⟩
  refine Eventually.bind (entry hp htic hdn hpre) fun st h => h.elim (fun r => .done _ r) fun h65 => ?_
  refine Eventually.bind (S.alloc m st hpre h65) fun st1 ⟨v, h89⟩ => ?_
  have toRec : ∀ st, At135 k m 0 st → Eventually (stepX) (Ret m) st := fun st h135 =>
    Sym.loop (Q := Ret m) (fun c st => ∃ j, c = cnt m - j ∧ At135 k m j st)
      (fun _ st ⟨j, hc, hA⟩ => Eventually.mono (S.recur m j st hpre hn hA) fun st' h' =>
        h'.elim (fun h' => .inr ⟨cnt m - (j + 1), by have := hA.lt; omega, j + 1, rfl, h'⟩) .inl) ⟨0, rfl, h135⟩
  refine Sym.loop (Q := Ret m) (fun c st => ∃ j, c = cnt m - j ∧ At89 k m v j st)
    (fun _ st ⟨j, hc, hA⟩ => ?_) ⟨0, rfl, h89⟩
  refine Eventually.bind (S.slice m v j st hpre hA) fun st' h' => ?_
  rcases h' with h' | h'
  · exact .done _ (.inr ⟨cnt m - (j + 1), by have := hA.lt; omega, j + 1, rfl, h'⟩)
  · exact Eventually.mono (Eventually.bind (S.lyFree m v st' hpre h') toRec) fun _ h => .inl h

end

end

end X86.Pilot.TfB
