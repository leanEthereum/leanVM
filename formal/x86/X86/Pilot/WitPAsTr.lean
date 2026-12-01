module

public import X86.Pilot.WitPAsKit
public import X86.Pilot.WitPSpec

/-!
# `Witness::prove`'s `add_scalar` at 342: the transcript after the send

For more than one segment the rest from the first claim sends the output value first (`fromFirst_many`); after
`add_scalar` the transcript holds the rest from the layer loop's head (`trB_send`) and `FsZ` again (`fz_send`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' psOf PSOk)
open X86.Pilot.StackOpenModel (PS Runs Mv)

@[expose] public section

/-- **More than one segment**: the output value sent, then the layer loop's head at step 0. -/
theorem fromFirst_many (C : Callees) (w : C.Wt) (sh : Shape) (cm : List (BitVec 64)) (inst seg rl : List V)
    (h : 1 < sh.segments) :
    fromFirst C w sh cm inst seg rl =
      (Mv.sendE (C.outputWords sh cm inst (C.wordWeights sh (C.first inst seg rl))).2).bind fun _ =>
        fromHead C w sh cm inst (C.outputWords sh cm inst (C.wordWeights sh (C.first inst seg rl))).1
          (C.wordWeights sh (C.first inst seg rl)) 0 (C.first inst seg rl) (C.tables sh) := by
  simp only [fromFirst, h, ↓reduceIte]

/-- After `n ≤ 4` scalars pending, a send leaves at most four, nothing held. -/
theorem send_fz {s : PS} {x : V} (hn : s.t.n ≤ 4) (hg : s.ground = none) :
    (s.send x).t.n ≤ 4 ∧ (s.send x).ground = none :=
  ⟨ProverTr.absorb_n hn, hg⟩

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- **The transcript after the output value's send.** -/
theorem trB_send {C : Callees} {R : Rep C} {m : MachineData} {seg rl : List V} {st st2 : MachineState}
    (tr : TrA C R m seg rl st) (hs : 1 < (shapeOf m).segments)
    (hg : (psOf st.data.dmem (psP m)).ground = none)
    (hps : psOf st2.data.dmem (psP m) = (psOf st.data.dmem (psP m)).send (owOf C m seg rl).2)
    (hok : PSOk st2.data.dmem (psP m)) : TrB C R m seg rl st2 := by
  refine ⟨?_, hok⟩
  have h1 := WitPSpec.ContW.congr tr.1 (fromFirst_many C (wtE C R m) (shapeOf m) (cmOf m) (instOf m) seg rl hs)
  rw [hps]
  have h2 := WitPSpec.ContW.bind h1 (StackOpenSpec.runs_sendE (x := (owOf C m seg rl).2) hg)
  exact h2

omit [XHostV] [AllocModel] in
/-- **`FsZ` after the send**, the new stream block the call's or the entry's, the tag's word zero, the hints apart. -/
theorem fz_send {m : MachineData} {d d2 : DataMem} {x : V} (fz : FsZ m d)
    (hps : psOf d2 (psP m) = (psOf d (psP m)).send x) (hz : SFr m d2) (hw : word d2 (psP m) = 0)
    (hk : MkS m d2) : FsZ m d2 := by
  obtain ⟨h1, h2⟩ := send_fz (x := x) fz.1 fz.2.1
  exact ⟨hps ▸ h1, hps ▸ h2, hz, hw, hk⟩

end

end

end X86.Pilot.WitPHead
