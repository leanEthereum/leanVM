module

public import ProverX64V3Clmul.Ntt.Transform.ValHoJobAt
public import ProverX64V3Clmul.Ntt.Transform.SegHo

/-!
# The hand-over's segment with its job's facts discharged

`Call.seg_ho`: the hand-over's segment (`c1231` to `c1417`) by `ho_seg`, its job's facts at the head (`hjob`)
discharged by `Call.ho_jobAt`. The kit's facts at the head (`hin`: `KitInP` with the caller's facts `Call.HoHd`)
and the end (`hout`) stay hypotheses.

The output's bytes are `Call.hoBf` at a runtime and scratches chosen from the head's data (`Call.hoRt`: some
runtime and scratches of `Call.DoneAt` there), so that they are a function of the head's data, as `ho_seg` takes
them. The caller's facts `Call.HoHd` fix the kit's context to `transform`'s (`Call.kctx w0`, the dispatcher's
worker `w0`) and carry the job's facts that `Call.ho_jobAt` takes as named hypotheses.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)

@[expose] public section

section
variable [Host] {c : Call}

open Classical in
/-- **A runtime and scratches at the head's data** `d`: some of `Call.DoneAt` and `Call.HeapAt` there, if any. -/
noncomputable def Call.hoRt (c : Call) (d : MachineData) : RtState × (Nat → BitVec 64 × Nat) :=
  if hx : ∃ σ l, c.DoneAt [] σ l d ∧ c.HeapAt σ l d then (hx.choose, hx.choose_spec.choose) else (c.σ, c.sc.lines)

/-- The chosen runtime and scratches are some of `Call.DoneAt` and `Call.HeapAt` where any are. -/
theorem Call.hoRt_spec {d : MachineData} (hx : ∃ σ l, c.DoneAt [] σ l d ∧ c.HeapAt σ l d) :
    c.DoneAt [] (c.hoRt d).1 (c.hoRt d).2 d ∧ c.HeapAt (c.hoRt d).1 (c.hoRt d).2 d := by
  unfold Call.hoRt
  simp only [hx, ↓reduceDIte]
  exact hx.choose_spec.choose_spec

/-- **The hand-over's output's bytes at the head's data** `d`: `Call.hoBf` at the chosen runtime and scratches. -/
noncomputable def Call.hoBfD (c : Call) (d : MachineData) : BitVec 64 → Prop := c.hoBf (c.hoRt d).1 (c.hoRt d).2 d

/-- **The caller's facts at the hand-over's head**: `transform`'s precondition, the kit's context `transform`'s, the
runtime and the scratches the chosen ones (`Call.hoRt`) with the dispatches' facts and the job's heap, and the job's
facts `Call.ho_jobAt` takes as named hypotheses: the rest of the job's invariant and the tasks' readiness. -/
def Call.HoHd (c : Call) (kc : DispCtx) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (d : MachineData) : Prop :=
  Pre c ∧ (∃ w0, kc = c.kctx w0) ∧ (σc, lines) = c.hoRt d ∧ c.DoneAt [] σc lines d ∧ c.HeapAt σc lines d ∧
    (VtableSlotAt d.dmem c.a.sink.vtable vtableCall c.a.sink.entry ∧ c.j.Inv d.dmem ∧
      ∀ b ∈ c.H d.dmem, ∀ i < b.2, ¬ InRegions c.hoArgs.rs (b.1 + BitVec.ofNat 64 i)) ∧
    c.hoArgs.Ready ⟨0, c.hoArgs.held / 2 ^ c.hoArgs.lr, 0⟩ d.dmem

/-- **The hand-over's segment**, its job's facts at the head discharged (`Call.ho_jobAt`), for the kit's facts at
the head (`hin`) and at the end (`hout`), site facts `Val` that the inline path's (`HandOver.hoVal`) give, the
sink's `call` slot off `J` (`hslot`, rev 3's (4)) and rev 4's slot facts (`hs4`), named hypotheses. -/
theorem Call.seg_ho {k : Nat} (hk : Placed code k) (h : Pre c) {rt : Runtime} {S Ss : Nat} {cell tb : BitVec 64}
    {off : Nat} (hc : c.Of rt S Ss cell tb off) (hS : fsz + 8 ≤ c.S)
    (hslot : ∀ p, InRange c.slotA 8 p → ¬ c.J p) (hs4 : c.SlotR4)
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData →
      Prop}
    {PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hin : ∀ g st, At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st →
      KitInP hoK k c.Out (c.hoBfD st.data) Val PreD g (g 8) c.rt c.tpX c.HoHd st.data)
    (hout : ∀ g st d, At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st →
      KitDone hoK k c.Out (c.hoBfD st.data) Val PreD g (g 8) c.rt c.tpX
        (fun kc σ l d1 ↦ c.HoHd kc σ l d1 ∧ d1 = st.data) d → fact c c.pm 1417 g d)
    (hV : ∀ σ lines σ' lines' m m', HandOver.hoVal c.hoArgs (c.hoArgs.held / 2 ^ c.hoArgs.lr)
      (fun q ↦ InRange (c.kctx 0).base 16 q ∨ InRange (c.kctx 0).lo ((c.kctx 0).S - 8) q) σ lines σ' lines' m m' →
      Val σ lines σ' lines' m m') :
    SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1231 c1417 := by
  refine ho_seg (Bf := c.hoBfD) hk hin hout (fun _ _ h ↦ ?_) (fun _ h ↦ h) ?_
  · unfold Call.heap at h ⊢
    rw [ite_eq_right (by decide)] at h
    rw [ite_eq_right (by decide)]
    exact h
  · intro g st kc σc lines n Sd Sw hA hK hHd
    obtain ⟨-, ⟨w0, rfl⟩, hrl, hd, hJH, hrest, hready⟩ := hHd
    obtain ⟨⟨-, hb⟩, -, h17, -, -⟩ := hA.p
    have hho : c.HoAt g := hb.seg.2.2.2.1 rfl
    have hn : n = c.hoArgs.held / 2 ^ c.hoArgs.lr := c.ho_tasks hA hho hK.cnt hK.nLt
    subst hn
    refine ⟨c.hoArgs, c.ho_jobAt h hc hS hA h17 hho hK hd hJH hslot hs4 hrest hready fun q hq ↦ ?_, hV σc lines⟩
    show c.hoBf (c.hoRt st.data).1 (c.hoRt st.data).2 st.data q
    rcases hq with hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)

end

end

end ProverX64V3Clmul.Ntt.Transform
