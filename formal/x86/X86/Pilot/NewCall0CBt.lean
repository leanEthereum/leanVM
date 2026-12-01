module

public import X86.Pilot.NewCall0CLy

/-!
# `New_call`: the bus past its layers

`bq`: the bus from `rp7` to the bytecode's sumcheck (the layers, `skip_scalars(5)`, the point truncated to
`log_bytecode`, `replay_sumcheck(3, 4)` appending its challenges); `busT_bq`: `busT` is `bq` then `next_scalar`.
`nr_sk`, `nr_rs`, `nr_ns`: a failure there fails the replay.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel

@[expose] public section

/-- **The bus to the bytecode's sumcheck**: its point (`log_bytecode` coordinates and the four challenges) and state. -/
def bq (m : MachineData) (i : Nat) : Option (List E × WS) :=
  (rp7 m i).bind fun x7 => (layers (cIn m i).z 64 (busDepth (szOf m i)) [] x7).bind fun r =>
    (skS (cIn m i).z 5 r.2).bind fun y => (rsc (cIn m i).z 3 4 y).bind fun c =>
      some (r.1.take (szOf m i).lb ++ c.1, c.2)

theorem busT_bq {m : MachineData} {i : Nat} {x7 : WS} (h7 : rp7 m i = some x7) :
    busT (cIn m i).z (szOf m i) x7 = (bq m i).bind fun r => (ns (cIn m i).z r.2).map fun w => (r.1, w) := by
  unfold busT bq
  rw [h7, Option.bind_some]
  cases e1 : layers (cIn m i).z 64 (busDepth (szOf m i)) [] x7 with
  | none => simp
  | some r =>
    obtain ⟨pt, x⟩ := r
    cases e2 : skS (cIn m i).z 5 x with
    | none => simp [e2]
    | some y =>
      cases e3 : rsc (cIn m i).z 3 4 y with
      | none => simp [e2, e3]
      | some c =>
        cases e4 : ns (cIn m i).z c.2 with
        | none => simp [e2, e3, e4]
        | some w => simp [e2, e3, e4]

theorem bq_eq {m : MachineData} {i : Nat} {x7 : WS} {pt : List E} {x y : WS} {r : List E × WS}
    (h7 : rp7 m i = some x7) (hl : layers (cIn m i).z 64 (busDepth (szOf m i)) [] x7 = some (pt, x))
    (hs : skS (cIn m i).z 5 x = some y) (hr : rsc (cIn m i).z 3 4 y = some r) :
    bq m i = some (pt.take (szOf m i).lb ++ r.1, r.2) := by
  unfold bq
  rw [h7, Option.bind_some, hl, Option.bind_some, hs, Option.bind_some, hr, Option.bind_some]

section
variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

theorem nr_sk {st : MachineState} (hs : HL m i d0 st) (h4 : ∃ y, rp4 m i = some y)
    (hd : busDepth (szOf m i) < 64) {x7 : WS} {pt : List E} {x : WS} (h7 : rp7 m i = some x7)
    (hl : layers (cIn m i).z 64 (busDepth (szOf m i)) [] x7 = some (pt, x)) (hn : skS (cIn m i).z 5 x = none) :
    chRes m i = none := by
  refine hs.nr h4 hd ⟨x7, h7, ?_⟩
  unfold busT
  rw [hl]
  simp [hn]

theorem nr_rs {st : MachineState} (hs : HL m i d0 st) (h4 : ∃ y, rp4 m i = some y)
    (hd : busDepth (szOf m i) < 64) {x7 : WS} {pt : List E} {x y : WS} (h7 : rp7 m i = some x7)
    (hl : layers (cIn m i).z 64 (busDepth (szOf m i)) [] x7 = some (pt, x)) (hy : skS (cIn m i).z 5 x = some y)
    (hn : rsc (cIn m i).z 3 4 y = none) : chRes m i = none := by
  refine hs.nr h4 hd ⟨x7, h7, ?_⟩
  unfold busT
  rw [hl]
  simp [hy, hn]

theorem nr_ns {st : MachineState} (hs : HL m i d0 st) (h4 : ∃ y, rp4 m i = some y)
    (hd : busDepth (szOf m i) < 64) {r : List E × WS} (hq : bq m i = some r) (hn : ns (cIn m i).z r.2 = none) :
    chRes m i = none := by
  have h7 : ∃ x7, rp7 m i = some x7 := by
    unfold bq at hq
    cases e : rp7 m i with
    | none => rw [e] at hq; cases hq
    | some x7 => exact ⟨x7, rfl⟩
  obtain ⟨x7, h7⟩ := h7
  refine hs.nr h4 hd ⟨x7, h7, ?_⟩
  rw [busT_bq h7, hq, Option.bind_some, hn]
  rfl

end

end

end X86.Pilot.NewCall0CCuts
