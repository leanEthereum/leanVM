module

public import X86.Pilot.LeafCoordLoop
public import X86.Cfg.Rec

/-!
# Pilot: `leaf::coord_at`, a recursive function

`coord_at(c, row, base)` (`crates/stable_prover/lean_vm_core/src/leaf.rs`) dispatches on the `Coord`'s tag through
`.LJTI162_0`: `Const` and `Col` return at once, `GCol` and `Prod` call `g_pow` then multiply in `K`, `Sum` adds its
elements' values, each by a recursive call. The contract (`spec`) follows by `Spec.rec_placed` on the decoded tree's
depth `dOf`: the recursive call's contract is the one being proved, at a smaller depth (`turn`). The model is
`coordAt` on the tree `CoordAt` decodes.
-/

namespace X86.Pilot.LeafCoord

open X86.Sym X86.Code.F.Leaf_coord_at_a248cf66 X86.Pilot.CoordModel X86.Pilot.XmulXAt

@[expose] public section

variable [XHostV]

theorem ret_of {m : MachineData} {v : BitVec 64} (hv : val m = v) {st : MachineState} (h : RetV m v st) : Ret m st :=
  Ret.of (hv ▸ h)

/-- **The contract**: placed anywhere, given `g_pow`'s, `coord_at` returns the model's value of the decoded tree. -/
theorem spec {k : Nat} (hp : Placed code k) (hg : Spec (Labels.label gpowL) GPow.Pre GPow.Post) :
    Spec (Host.addrOf k) Pre Post := by
  refine Spec.rec_placed hp entry_at dOf fun n hself m ⟨hpre, hn⟩ => ?_
  subst hn
  show Eventually (stepX) (Ret m) ⟨m, Host.addrOf k⟩
  have hd := hpre.dec
  have hok := hpre.ok
  generalize hc : cOf m = c at hd hok
  have hval : ∀ v, coordAt (gpw m) (rowAt m) (baseOf m) c = v → val m = v := fun v h => by unfold val; rw [hc]; exact h
  cases hd with
  | const ht _ hv => exact Eventually.mono (entryConst hp hpre ht hv) fun _ h => ret_of (hval _ rfl) h
  | col ht _ hv =>
    cases hok with
    | col hi => exact Eventually.mono (entryCol hp hpre ht hv hi) fun _ h => ret_of (hval _ rfl) h
  | gcol ht _ hv hk =>
    cases hok with
    | gcol hi =>
      exact Eventually.bind (entryG hp hg hpre ht hv hk hi) fun st h =>
        Eventually.mono (mStep hp hpre h) fun _ h => ret_of (hval _ rfl) h
  | prod ht _ hv hj hk =>
    cases hok with
    | prod hi hjl =>
      exact Eventually.bind (entryP hp hg hpre ht hv hj hk hi hjl) fun st h =>
        Eventually.mono (mStep hp hpre h) fun _ h => ret_of (hval _ rfl) h
  | index => cases hok
  | pub => cases hok
  | @sum p q cs ht _ hq hl hlt hnw hy hch =>
    have hs : SumOk m q cs := ⟨hc, hlt, hnw, hy, hch, fun i h => by cases hok with | sum h' => exact h' i h⟩
    refine Eventually.bind (entrySum hp hpre ht hq hl hlt) fun st h => ?_
    rcases h with ⟨rfl, hr⟩ | hH
    · exact .done _ (ret_of (hval _ rfl) hr)
    · exact Sym.loop (Q := Ret m) (fun n st => ∃ j, n = cs.length - j ∧ Head k m q cs j st)
        (fun _ st ⟨j, hn, hH⟩ => Eventually.mono (turn hp hpre hself hs hH) fun st' h => h.elim
          (fun hH' => .inr ⟨cs.length - (j + 1), by have := hH.lt; omega, j + 1, rfl, hH'⟩)
          fun hr => .inl (Ret.of hr))
        ⟨0, rfl, hH⟩

end

end X86.Pilot.LeafCoord
