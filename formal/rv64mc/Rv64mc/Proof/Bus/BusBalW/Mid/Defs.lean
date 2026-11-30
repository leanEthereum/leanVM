/-
  Rv64mc.Proof.Bus.BusBalW.Mid.Defs

  What the middle of `verify_bus_balance`'s (index 48) functional proof (instructions 266 to 477) carries between
  its parts: the values `C2InvF` fixes in the frame and the heap (`MidV`: `V1At`, the claims, the two `index_mle`s,
  the three sides' bus layouts `BLV`), with their buffers' footprints (`LiveE`), and what keeps them (`Kv`: the
  heap below `NEXT` and the frame's value words `VW`, `NEXT` no lower).

  The bus layouts are written by the head (instructions 30, 39, 48: `bus_layout`) and read by the side loop
  (`SVals`), but `C2InvF` does not carry their values: `C2InvFB` adds them (`BLV` at `BLA top j` for each side's
  `lays a.l`), the conjunct this group's statement `MidFB` assumes beside `C2InvF`.

  ## Main definitions

  * `lays`, `LiveE`, `BLV`, `VW`, `Kv`, `MidV`, `C2InvFB`, `MidFB`

  ## Main results

  * `Kv.refl`, `Kv.trans`, `kv_get`, `liveE_keeps`, `midV_keep`
-/

import Rv64mc.Proof.Bus.BusBalW.Joins

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx BLA)
open Rv64mc.Proof.Bus.BusLayoutW (PlW)
open Rv64mc.Spec.Bus

/-- **The frame's value words** (as offsets below `top`): the tree values' length (`992`), the two finals, the
    point's and the tree values' words and `beta` (`968` to `888`), the bus layouts, the weights, `memory`, the
    claims and the two `index_mle`s (`864` to `592`). -/
def VW (top x : Word) : Prop :=
  (top.toNat - 992 ≤ x.toNat ∧ x.toNat < top.toNat - 984) ∨ (top.toNat - 968 ≤ x.toNat ∧ x.toNat < top.toNat - 888) ∨
    (top.toNat - 864 ≤ x.toNat ∧ x.toNat < top.toNat - 592)

/-- **The heap below `NEXT` in `M` and the frame's value words kept** in `X`, `NEXT` no lower. -/
def Kv (env : Env) (top : Word) (M X : MachineState) : Prop :=
  (env.next M).toNat ≤ (env.next X).toNat ∧
    ∀ x : Word, (x.toNat < (env.next M).toNat ∨ VW top x) → X.getMem x = M.getMem x

/-- **The values the middle carries**: `V1At`, the claims, the two `index_mle`s' limbs, the bus layouts; the
    weights', the tree values', `memory`'s and the placements' buffers none or allocated. -/
def MidV (env : Env) (a : Arg) (top : Word) (M : MachineState) (v : V1) : Prop :=
  V1At env top M v ∧ ClaimsV env M (top + 18446744073709550968#64) (claimsOf a.l v) ∧
    M.getMem (top + 18446744073709550992#64) = (Model.limbs (Model.indexMleRust (v.point.take a.l.logMemory))).1 ∧
    M.getMem (top + 18446744073709551000#64) = (Model.limbs (Model.indexMleRust (v.point.take a.l.logMemory))).2 ∧
    M.getMem (top + 18446744073709551008#64) =
      (Model.limbs (Model.indexMleRust (v.point.take a.l.logBytecode))).1 ∧
    M.getMem (top + 18446744073709551016#64) =
      (Model.limbs (Model.indexMleRust (v.point.take a.l.logBytecode))).2 ∧
    (∀ j (hj : j < 3), BLV M top j ((lays a.l)[j]'(by simp only [lays, List.length_cons, List.length_nil]; omega))) ∧
    LiveE env M (vecPtr M (top + 18446744073709550920#64)) (16 * v.weights.length) ∧
    LiveE env M (M.getMem (top + 18446744073709550688#64)) (16 * v.treeValues.length) ∧
    LiveE env M (vecPtr M (top + 18446744073709550944#64)) (16 * v.memory.length) ∧
    ∀ j (hj : j < 3), LiveE env M (vecPtr M (BLA top j))
        (16 * ((lays a.l)[j]'(by simp only [lays, List.length_cons, List.length_nil]; omega)).framework.length) ∧
      LiveE env M (vecPtr M (BLA top j + 24#64))
        (16 * ((lays a.l)[j]'(by simp only [lays, List.length_cons, List.length_nil]; omega)).tables.length)


variable {env : Env} {top : Word} {M X Y : MachineState}

theorem Kv.refl : Kv env top M M := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Kv.trans (h1 : Kv env top M X) (h2 : Kv env top X Y) : Kv env top M Y := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun x hx => (h2.2 x ?_).trans (h1.2 x hx)⟩
  have := h1.1
  rcases hx with hx | hx
  · exact .inl (by omega)
  · exact .inr hx

/-- A frame word `top + c`, as a number. -/
theorem top_sub {c : Word} (ht : 1152 ≤ top.toNat) (hc : 18446744073709550464 ≤ c.toNat) :
    (top + c).toNat = top.toNat - (18446744073709551616 - c.toNat) := by
  have := c.isLt
  have := top.isLt
  rw [BitVec.toNat_add]
  omega

/-- A frame word `top + c` among the value words, kept. -/
theorem kv_get (hk : Kv env top M X) (ht : 1152 ≤ top.toNat) {c : Word}
    (hc : (18446744073709550624 ≤ c.toNat ∧ c.toNat < 18446744073709550632) ∨
      (18446744073709550648 ≤ c.toNat ∧ c.toNat < 18446744073709550728) ∨
      (18446744073709550752 ≤ c.toNat ∧ c.toNat < 18446744073709551024)) :
    X.getMem (top + c) = M.getMem (top + c) := by
  refine hk.2 _ (.inr ?_)
  have e := top_sub ht (c := c) (by omega)
  unfold VW
  rw [e]
  omega

/-- A footprint none or allocated is kept with the heap. -/
theorem liveE_keeps {q : Word} {n : Nat} (h : LiveE env M q n) (hk : Kv env top M X) : Keeps M X q n := by
  rcases h with h | h
  · intro b hb; unfold InRange at hb; omega
  · intro b hb; unfold InRange at hb; unfold Env.Live at h; exact hk.2 b (.inl (by omega))

theorem liveE_mono {q : Word} {n : Nat} (h : LiveE env M q n) (hk : Kv env top M X) : LiveE env X q n :=
  h.imp id fun h => by have := hk.1; unfold Env.Live at h ⊢; omega

end Rv64mc.Proof.Bus.BusBalW.Mid
