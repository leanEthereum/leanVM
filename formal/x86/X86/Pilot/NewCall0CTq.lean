module

public import X86.Pilot.NewCall0CBt

/-!
# `New_call`: the replay's tail

`tq0` to `tq6`: `tail` from the bus's output `v` as the binary runs it (the tables' sumcheck, the first `n` tables'
columns `tqW`, `sample`, `replay_keccak`, `grind_check(13)`, `skip_samples(16)`, `sample`, `replay_whir`); `tail_eq`.
`HQ`: `HL` but R12. `TQ`: what the tail's cuts keep (the bus's point at 480, its capacity in R14, its pointer at 56,
its length in RBP, `HQ`). `rpl_tq`: the replay is the tail's; `nr_tq`: a failed tail fails the replay.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Model.Sponge X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.PushKit

@[expose] public section

/-- The tables' sumcheck from the bus's output `v`. -/
def tq0 (m : MachineData) (i : Nat) (v : WS) : Option WS := rs (cIn m i).z 4 ((szOf m i).hs.foldl max 0) (smp1 v)
/-- Then the first `n` tables' columns. -/
def tqW (m : MachineData) (i : Nat) (v : WS) (n : Nat) : Option WS :=
  (tq0 m i v).bind fun x => (tableW.take n).foldlM (fun x c => skS (cIn m i).z c x) x
/-- The public input's `sample`. -/
def tq1 (m : MachineData) (i : Nat) (v : WS) : Option WS := (tqW m i v 6).map smp1
/-- `replay_keccak` at the KECCAK height, depth 12. -/
def tq2 (m : MachineData) (i : Nat) (v : WS) : Option WS :=
  (tq1 m i v).bind fun x =>
    opt (RV2.lift (RVKc.replayKeccak (cIn m i).z ((szOf m i).hs.getD 5 0) 12 ((szOf m i).hs.getD 5 0)) x)
/-- The ring switch's `grind_check(13)`. -/
def tq3 (m : MachineData) (i : Nat) (v : WS) : Option WS := (tq2 m i v).bind (gr (cIn m i).z 13)
/-- Its `skip_samples(16)`. -/
def tq4 (m : MachineData) (i : Nat) (v : WS) : Option WS := (tq3 m i v).map fun x => (skip 16 x.1, x.2)
/-- The batching `sample`. -/
def tq5 (m : MachineData) (i : Nat) (v : WS) : Option WS := (tq4 m i v).map smp1
theorem gb4 : RVKc.grindingBits 4 = 0 := by decide

theorem tqW_succ (m : MachineData) (i : Nat) (v : WS) {n : Nat} (hn : n < 6) :
    tqW m i v (n + 1) = (tqW m i v n).bind (skS (cIn m i).z (tableW.getD n 0)) := by
  unfold tqW
  have e : tableW.take (n + 1) = tableW.take n ++ [tableW.getD n 0] := by
    rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [tableW]; omega)]
    rfl
  rw [e]
  cases tq0 m i v with
  | none => rfl
  | some x =>
    simp only [Option.bind_some, List.foldlM_append]
    cases (tableW.take n).foldlM (fun x c => skS (cIn m i).z c x) x with
    | none => rfl
    | some y => simp [List.foldlM]

section
variable [XHostV]

/-- `replay_whir`. -/
def tq6 (m : MachineData) (i : Nat) (v : WS) : Option WS :=
  (tq5 m i v).bind fun x => opt (RV2.replayWhir (wpC (cIn m i) (szOf m i).sl (annLo (cIn m i).z 7)) x)

/-- `finish`'s checks: the stream and the openings read to their ends. -/
def tqF (m : MachineData) (i : Nat) (x : WS) : Prop :=
  x.2.1 = (cIn m i).z.L ∧ x.2.2 = (wpC (cIn m i) (szOf m i).sl (annLo (cIn m i).z 7)).oc

instance (m : MachineData) (i : Nat) (x : WS) : Decidable (tqF m i x) := by unfold tqF; infer_instance

theorem tail_eq (m : MachineData) (i : Nat) (v : WS) :
    tail (cIn m i) (szOf m i) (annLo (cIn m i).z 7) v =
      (tq6 m i v).bind fun x => if tqF m i x then some x else none := by
  unfold tail tq6 tq5 tq4 tq3 tq2 tq1 tqW tq0 tqF smp1
  rw [gb4, gr0, show tableW.take 6 = tableW from rfl]
  simp only [bind, Option.bind_some]
  cases rs (cIn m i).z 4 ((szOf m i).hs.foldl max 0) ((X86.Model.Sponge.sample v.1).1, v.2) with
  | none => rfl
  | some x0 =>
    simp only [Option.bind_some]
    cases tableW.foldlM (fun x c => skS (cIn m i).z c x) x0 with
    | none => rfl
    | some x1 =>
      simp only [Option.bind_some, Option.map_some]
      cases opt (RV2.lift (RVKc.replayKeccak (cIn m i).z ((szOf m i).hs.getD 5 0) 12 ((szOf m i).hs.getD 5 0))
        ((X86.Model.Sponge.sample x1.1).1, x1.2)) with
      | none => rfl
      | some x2 =>
        simp only [Option.bind_some]
        cases gr (cIn m i).z 13 x2 with
        | none => rfl
        | some x3 => rfl

theorem tqW_none {m : MachineData} {i : Nat} {v : WS} {n : Nat} (h : tqW m i v n = none) (hn : n ≤ 6) :
    tq6 m i v = none := by
  have : ∀ k, n + k ≤ 6 → tqW m i v (n + k) = none := by
    intro k
    induction k with
    | zero => intro _; exact h
    | succ k ih =>
      intro hk
      rw [← Nat.add_assoc, tqW_succ m i v (by omega), ih (by omega)]
      rfl
  have h6 := this (6 - n) (by omega)
  rw [show n + (6 - n) = 6 by omega] at h6
  simp only [tq6, tq5, tq4, tq3, tq2, tq1, h6, Option.map_none, Option.bind_none]

theorem tq2_none {m : MachineData} {i : Nat} {v : WS} (h : tq2 m i v = none) : tq6 m i v = none := by
  simp only [tq6, tq5, tq4, tq3, h, Option.map_none, Option.bind_none]

theorem tq3_none {m : MachineData} {i : Nat} {v : WS} (h : tq3 m i v = none) : tq6 m i v = none := by
  simp only [tq6, tq5, tq4, h, Option.map_none, Option.bind_none]

end

section
variable [AllocModel]

/-- **`HL` but R12**: the replay's checks passed, the rows' and the heights' blocks, the frame's words. -/
structure HQ (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  l8 : 8 ≤ (cIn m i).z.L
  hi0 : ∀ k < 8, RVKc.c1 (cIn m i).z k = 0
  rt : 1 ≤ annLo (cIn m i).z 7 ∧ annLo (cIn m i).z 7 ≤ 4
  pw : (cIn m i).bl ≠ 0 ∧ 2 ^ Nat.log2 (cIn m i).bl = (cIn m i).bl
  lm : 1 ≤ annLo (cIn m i).z 0 ∧ annLo (cIn m i).z 0 ≤ 30
  lb : 4 ≤ Nat.log2 (cIn m i).bl ∧ Nat.log2 (cIn m i).bl ≤ 34
  ck : ∀ k < 6, annLo (cIn m i).z (k + 1) ≤ 2 ^ 30
  sl : lc (wsum (cIn m i) 6) ≤ 30
  rw : ∀ k < 6, word st.data.dmem (st.data.regs.get64 .rbx + BitVec.ofNat 64 (8 * k)) = RVKc.c0 (cIn m i).z (k + 1)
  blk : FB d0 st.data.dmem (st.data.regs.get64 .rbx) 48
  hb : FB d0 st.data.dmem (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48
  ap : Apart (st.data.regs.get64 .rbx) 48 (word st.data.dmem (R m + BitVec.ofNat 64 32)) 48
  hw : ∀ k < 6, word st.data.dmem (word st.data.dmem (R m + BitVec.ofNat 64 32) + BitVec.ofNat 64 (8 * k)) =
    BitVec.ofNat 64 (hsM (cIn m i).z k)
  w48 : word st.data.dmem (R m + BitVec.ofNat 64 48) = BitVec.ofNat 64 (slOf m i)
  w96 : word st.data.dmem (R m + BitVec.ofNat 64 96) = BitVec.ofNat 64 (hsM (cIn m i).z 5)
  w64 : word st.data.dmem (R m + BitVec.ofNat 64 64) = RVKc.c0 (cIn m i).z 0
  w72 : word st.data.dmem (R m + BitVec.ofNat 64 72) = RVKc.c0 (cIn m i).z 7
  w40 : word st.data.dmem (R m + BitVec.ofNat 64 40) = chA m i

variable {m : MachineData} {i : Nat} {d0 : DataMem}

theorem HL.toQ {st : MachineState} (h : HL m i d0 st) : HQ m i d0 st :=
  ⟨h.l8, h.hi0, h.rt, h.pw, h.lm, h.lb, h.ck, h.sl, h.rw, h.blk, h.hb, h.ap, h.hw, h.w48, h.w96, h.w64, h.w72, h.w40⟩

variable [XHostV]

/-- **The tail's state**: the bus's point `r.1` at 480 (capacity in R14, pointer also at 56, length in RBP), its
output `v`, `HQ`. -/
structure TQ (m : MachineData) (i : Nat) (d0 : DataMem) (r : List E × WS) (v : WS) (st : MachineState) : Prop where
  bq : bq m i = some r
  ns : ns (cIn m i).z r.2 = some v
  vf : VF m d0 480 r.1 st
  r14 : st.data.regs.get64 .r14 = word st.data.dmem (R m + BitVec.ofNat 64 480)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 r.1.length
  w56 : word st.data.dmem (R m + BitVec.ofNat 64 56) = word st.data.dmem (R m + BitVec.ofNat 64 488)
  y4 : ∃ y, rp4 m i = some y
  dp : busDepth (szOf m i) < 64
  hs : HQ m i d0 st

/-- **The replay is the tail's** from the bus's output. -/
theorem rpl_tq {st : MachineState} {r : List E × WS} {v : WS} (h : TQ m i d0 r v st) :
    rpl (cIn m i) (s0 m i) = (tq6 m i v).bind fun x => if tqF m i x then
      some ⟨annLo (cIn m i).z 0, (List.range 6).map fun k => annLo (cIn m i).z (k + 1), annLo (cIn m i).z 7, r.1⟩
      else none := by
  obtain ⟨y, hy⟩ := h.y4
  have hs := h.hs
  have hq := h.bq
  have h7 : ∃ x7, rp7 m i = some x7 := by
    unfold bq at hq
    cases e : rp7 m i with
    | none => rw [e] at hq; cases hq
    | some x7 => exact ⟨x7, rfl⟩
  obtain ⟨x7, h7⟩ := h7
  have h7' := h7
  have e : rpl (cIn m i) (s0 m i) = rpT m i (r.1, v) := by
    rw [rpl_bus hs.l8 hs.hi0 hs.rt hs.pw hs.lm hs.ck hs.lb hs.sl hy, bus_eq h.dp]
    simp only [rp7, rp6, rp5, hy, Option.bind_some] at h7
    revert h7
    cases gr (cIn m i).z (RVKc.grindingBits (2 ^ busDepth (szOf m i))) y with
    | none => intro h7; cases h7
    | some y5 =>
      simp only [Option.bind_some, Option.map_some]
      intro h7
      rw [h7, Option.bind_some, busT_bq h7', hq, Option.bind_some, h.ns]
      rfl
  rw [e]
  unfold rpT
  rw [tail_eq]
  cases tq6 m i v with
  | none => rfl
  | some x =>
    simp only [Option.bind_some]
    split <;> rfl

/-- **A failed tail fails the replay**. -/
theorem nr_tq {st : MachineState} {r : List E × WS} {v : WS} (h : TQ m i d0 r v st) (hn : tq6 m i v = none) :
    chRes m i = none := by
  refine chRes_none ?_
  rw [rpl_tq h, hn]
  rfl

end

end

end X86.Pilot.NewCall0CCuts
