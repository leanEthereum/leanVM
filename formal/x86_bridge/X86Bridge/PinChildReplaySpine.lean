module

public import X86Bridge.PinChildReplayHead
public import X86Bridge.PinChildReplayRoot
public import X86Bridge.PinChildReplayFinish

/-!
# The child's replay, composed

`NewCall0CModel.rpl` and `Replay.replay` cut at the same places: the head (C2, `hdX`/`hdF`), the root and its OOD
sample (C3, `rootX`/`rootF`), the bus (C4, `NewCall0CModel.bus`/`replayBus`), the tail up to the opening (C5 to C7,
`tailPreX`/`tailPreF`), `finish` (C8, `finX`/`finish`) (`rpl_eq`, `tail_eq`, `replay_eq`). `rpl_agr`: given the bus's
agreement (`BusAgr`) and the tail's (`TailAgr`), the model's replay and `formal/`'s agree, the summaries related by
`SmRel` (the sizes, the rate, the point).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry.Replay
open X86Bridge.Hash (toSponge eOf)
open X86.Pilot.NewCall0CModel (CP Sz Sm annLo gr rs skS opt)

section
variable (hV : X86.XHostV)

/-- **The tail up to the opening, in the model**: the table sumcheck, the tables' columns, the public input's sample,
`replay_keccak`, the ring switch's grind and samples, the batching sample, `replay_whir`. -/
def tailPreX (P : CP) (s : Sz) (rate : Nat) (x : WS) : Option WS := do
  let x ← gr P.z (X86.Pilot.RVKc.grindingBits 4) x
  let x := ((X86.Model.Sponge.sample x.1).1, x.2)
  let x ← rs P.z 4 (s.hs.foldl max 0) x
  let x ← X86.Pilot.NewCall0CModel.tableW.foldlM (fun x w => skS P.z w x) x
  let x := ((X86.Model.Sponge.sample x.1).1, x.2)
  let x ← opt (X86.Pilot.RV2.lift (X86.Pilot.RVKc.replayKeccak P.z (s.hs.getD 5 0) 12 (s.hs.getD 5 0)) x)
  let x ← gr P.z 13 x
  let x := (X86.Model.Sponge.skip 16 x.1, x.2)
  let x := ((X86.Model.Sponge.sample x.1).1, x.2)
  opt (X86.Pilot.RV2.replayWhir (X86.Pilot.NewCall0CModel.wpC P s.sl rate) x)

/-- **The model's tail is the tail up to the opening, then `finish`.** -/
theorem tail_eq {hV : X86.XHostV} (P : CP) (s : Sz) (rate : Nat) (x : WS) :
    X86.Pilot.NewCall0CModel.tail P s rate x =
      (tailPreX hV P s rate x).bind (finX P.z (X86.Pilot.NewCall0CModel.wpC P s.sl rate).oc) := by
  simp only [X86.Pilot.NewCall0CModel.tail, tailPreX, finX, Option.bind_eq_bind, Option.bind_assoc]
  rfl

/-- **The model's replay, cut**: the head, the root, the bus, the tail. -/
theorem rpl_eq {hV : X86.XHostV} (P : CP) (s0 : X86.Model.Sponge.Sponge) :
    X86.Pilot.NewCall0CModel.rpl P s0 = (hdX P.z P.bl s0).bind fun a =>
      (rootX P.z a.2.sl a.1).bind fun x => (X86.Pilot.NewCall0CModel.bus P.z a.2 x).bind fun r =>
        (X86.Pilot.NewCall0CModel.tail P a.2 (annLo P.z 7) r.2).map fun _ =>
          (⟨annLo P.z 0, rowsX P.z, annLo P.z 7, r.1⟩ : Sm) := by
  simp only [X86.Pilot.NewCall0CModel.rpl, hdX, rootX, Option.bind_eq_bind, Option.bind_assoc]
  congr 1
  funext x
  by_cases h1 : ∀ k ∈ List.range 8, X86.Pilot.RVKc.c1 P.z k = 0
  · rw [ite_eq_right (not_not_intro h1), ite_eq_right (not_not_intro h1)]
    by_cases h2 : 1 ≤ annLo P.z 7 ∧ annLo P.z 7 ≤ 4
    · rw [ite_eq_right (not_not_intro h2), ite_eq_right (not_not_intro h2), Option.bind_assoc]
      congr 1
      funext s
      by_cases h3 : 16 ≤ s.sl ∧ s.sl ≤ 30
      · rw [ite_eq_right (not_not_intro h3), ite_eq_right (not_not_intro h3), Option.bind_some]
        simp only [Option.map_eq_bind]
        rfl
      · rw [ite_eq_left h3, ite_eq_left h3]
        rfl
    · rw [ite_eq_left h2, ite_eq_left h2]
      rfl
  · rw [ite_eq_left h1, ite_eq_left h1]
    rfl

end

/-- **The tail up to the opening, in `formal/`**, returning the Keccak reduction's stream positions. -/
def tailPreF (sz : Sizes) (logInverseRate : ℕ) : ReplayM (ℕ × ℕ) := do
  grindCheck (grindingBits (nConstraints + nTrees - 1))
  let _ ← sample
  let _ ← replaySumcheck 4 false (sz.tableLogHeights.foldl max 0) []
  for width in tableWidths do
    skipScalars width
  let _ ← sample
  let keccakStart := (← get).offset
  replayKeccak sz.keccakLogSteps (sz.tableLogHeights.getD opKeccak 0)
  let keccakEnd := (← get).offset
  grindCheck Whir.batchGrindingBits
  skipSamples (2 * ringMapWidth)
  let _ ← sample
  replayWhir sz.stackLog logInverseRate
  pure (keccakStart, keccakEnd)

/-- **`formal/`'s replay, cut** at the same places. -/
theorem replay_eq (bl : ℕ) : replay bl = (do
    let h ← hdF bl
    rootF h.2.2.stackLog
    let pt ← replayBus h.2.2
    let ks ← tailPreF h.2.2 h.2.1
    finish
    pure ⟨h.2.2.logMemory, h.1, h.2.1, pt, ks⟩) := by
  simp only [replay, hdF, rootF, tailPreF, bind_assoc, pure_bind]

end X86Bridge.Pin

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry.Replay
open X86Bridge.Hash (toSponge eOf)
open X86.Pilot.NewCall0CModel (CP Sz Sm annLo)

/-- **C4's statement, the bus**: on related states with no challenge waiting and sizes the model computed, both
fail, or both return the same point and related states with no challenge waiting. -/
def BusAgr (z : X86.Pilot.RVKc.Strm) (S : List E) (O : List (List Opening)) : Prop :=
  ∀ (s : Sz) (sz : Sizes) (x : WS) (t : Transcript), SzRel s sz → SzOk s → RRel S O x t → x.1.ground = none →
    Agr (fun r q => ptE r.1 = q.1 ∧ RRel S O r.2 q.2 ∧ r.2.1.ground = none) (X86.Pilot.NewCall0CModel.bus z s x)
      ((replayBus sz).run t)

/-- **C5 to C7's statement, the tail up to the opening**: on related states with no challenge waiting, sizes the
model computed and a rate 1 to 4, both fail, or both return related states. -/
def TailAgr (hV : X86.XHostV) (P : CP) (S : List E) (O : List (List Opening)) : Prop :=
  ∀ (s : Sz) (sz : Sizes) (rate : Nat) (x : WS) (t : Transcript), SzRel s sz → SzOk s → 1 ≤ rate → rate ≤ 4 →
    RRel S O x t → x.1.ground = none →
    Agr (fun y q => RRel S O y q.2) (tailPreX hV P s rate x) ((tailPreF sz rate).run t)

/-- **The summaries agree**: the memory's log size, the row counts, the rate, the point. -/
structure SmRel (sm : Sm) (su : Summary) : Prop where
  lm : sm.lm = su.logMemory
  rows : sm.rows = su.tableRows
  rate : sm.rate = su.logInvRate
  pt : ptE sm.pt = su.bytecodePoint

/-- **The model's replay is `formal/`'s**, given the bus's and the tail's agreements: from `Transcript::new`'s
sponge, both fail, or both return related summaries. -/
theorem rpl_agr {hV : X86.XHostV} {P : CP} {S : List E} {O : List (List Opening)} (hz : ZRel P.z S)
    (hO : (X86.word P.z.d (P.pr + BitVec.ofNat 64 40)).toNat = O.length) {s0 : X86.Model.Sponge.Sponge}
    (hg : s0.ground = none) (hbus : BusAgr P.z S O) (htail : TailAgr hV P S O) :
    Agr SmRel (X86.Pilot.NewCall0CModel.rpl P s0) ((replay P.bl).run' ⟨toSponge s0, S, 0, O⟩) := by
  rw [rpl_eq, replay_eq, StateT.run'_eq]
  simp only [StateT.run_bind, StateT.run_pure, map_bind]
  refine (hd_agr O hz hg P.bl).bind fun a b hb => ?_
  have hsl : 0 < a.2.sl := by have := hb.ok.2.1; omega
  rw [← hb.sz.sl]
  refine (root_agr hz hb.rel hb.ground hsl).bind fun x q ⟨hr, hgx⟩ => ?_
  refine (hbus a.2 b.1.2.2 x q.2 hb.sz hb.ok hr hgx).bind fun r q' ⟨hpt, hr', hg'⟩ => ?_
  rw [tail_eq, hb.rate, Option.map_bind]
  refine (htail a.2 b.1.2.2 (annLo P.z 7) r.2 q'.2 hb.sz hb.ok hb.rateOk.1 hb.rateOk.2 hr' hg').bind
    fun y q'' hy => ?_
  rw [Function.comp_apply, Option.map_eq_bind]
  refine (finish_agr hz hO hy).bind fun w q''' _ => ?_
  exact ⟨hb.lm.symm.trans hb.sz.lm, hb.rows.symm, rfl, hpt⟩

end X86Bridge.Pin

end
