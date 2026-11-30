module

public import X86.Pilot.SOCS0Pre
public import X86.Pilot.SOCArgs
public import X86.Pilot.SOCImg

/-!
# `stack_open::commit`: back from `commit_words` (cut 35)

`commit_words`' contract with the registry's entries kept (`CWPost`), read at the call's machine `C0`: the
`ProverData` at frame 96 is `argsOf m`'s (`pd35`), the prover state's bytes untouched (`ps35`), what is written in
`Wr` (`fr35`).
-/

namespace X86.Pilot.SOCS0

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.SOCModel X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCImg
open X86.Pilot.StackOpenDefs (at' PsBytes PSOk)
open X86.Pilot.WhirCommit (Args Blk LevelAt)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **`commit_words`' contract** with the registry's entries at data bytes kept. -/
def CWPost (SX : Nat) (m m' : MachineData) : Prop :=
  WhirCommit.Post SX m m' ∧ ∀ q, (m.dmem.get? q).isSome → live m'.dmem q = live m.dmem q

/-- `CWPost` keeping `Reg0`. -/
def CWPost0 (SX : Nat) (m m' : MachineData) : Prop := CWPost SX m m' ∧ (Reg0 m.dmem → Reg0 m'.dmem)

omit [XHost] in
/-- `Reg0` through writes to data bytes that keep data memory and the registry. -/
theorem Reg0.keep {d d' : DataMem} (h : Reg0 d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → (d.get? q).isSome) (hk : Kept d d') (hl : ∀ q, live d' q = live d q) : Reg0 d' := by
  intro q hq
  rw [hl q]
  by_cases hx : X q
  · have := hk q (hX q hx)
    rw [hq] at this
    exact absurd this (by decide)
  · exact h q ((hf q hx).symm.trans hq)

omit [XHost] in
/-- A block fresh since a later machine is fresh since an earlier one that it keeps. -/
theorem blk_of {d0 d1 d : DataMem} (hk : Kept d0 d1) {p : BitVec 64} {n : Nat} (h : Blk d1 d p n) : Blk d0 d p n :=
  ⟨h.ne, h.nw, h.map, h.rg, fun i hi => by
    cases e : d0.get? (p + BitVec.ofNat 64 i) with
    | none => rfl
    | some v =>
      have := hk _ (by rw [e]; rfl)
      rw [h.fresh i hi] at this
      exact absurd this (by decide), h.lv⟩

/-- `commit_words`' writes and the walk's, in `Wr` and apart from the prover state's bytes. -/
theorem x35 {K SX : Nat} {m d : MachineData} (hpre : Pre K m) (hK : SX + 1128 ≤ K) (c : C0 m d) {q : BitVec 64}
    (h : InRange (B m) 224 q ∨ (InRange (WhirCommit.outOf d) 64 q ∨ InRange (WhirCommit.W SX d) (SX + 1136) q ∨
      InRange base size q ∨ d.dmem.get? q = none)) :
    InRange (Stack K m).1 (stack + 224 + K) q ∨ InRange base size q ∨ m.dmem.get? q = none := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have hsp : (rspOf d).toNat = (rspOf m).toNat - 224 := by rw [c.rsp, hB]
  rcases h with h | h | h | h | h
  · exact .inl (stack_wr hpre (by omega) (by omega) h)
  · have hO : (WhirCommit.outOf d).toNat = (rspOf m).toNat - 224 + 96 := by
      unfold WhirCommit.outOf; rw [c.rdi]; exact bN hpre (by decide)
    exact .inl (stack_wr hpre (by rw [hO]; omega) (by rw [hO]; omega) h)
  · have hW : (WhirCommit.W SX d).toNat = (rspOf m).toNat - 224 - (1128 + SX) := by
      unfold WhirCommit.W; rw [toNat_below (by omega_only [h0, h8, hK, hsp]), hsp]
    exact .inl (stack_wr hpre (by rw [hW]; omega_only [h0, h8, hK]) (by rw [hW]; omega_only [h0, h8, hK]) h)
  · exact .inr (.inl h)
  · refine .inr (.inr ?_)
    cases e : m.dmem.get? q with
    | none => rfl
    | some v =>
      have := c.cf.kept q (by rw [e]; rfl)
      rw [h] at this
      exact absurd this (by decide)

/-- The prover state's bytes miss every write so far. -/
theorem ps35 {K : Nat} {m : MachineData} (hpre : Pre K m) {d : DataMem} {X : BitVec 64 → Prop}
    (hf : SameOutside m.dmem d X)
    (hX : ∀ q, X q → InRange (Stack K m).1 (stack + 224 + K) q ∨ InRange base size q ∨ m.dmem.get? q = none) :
    ∀ q, PsBytes m.dmem (psA m) q → d.get? q = m.dmem.get? q := fun q hq => hf q fun hx => by
  obtain ⟨hs, hnS, hnG, -⟩ := hpre.psR q hq
  rcases hX q hx with h | h | h
  · refine hnS ?_
    unfold InRange at h ⊢
    rw [(geo hpre).2.2.1]
    omega
  · exact hnG h
  · rw [h] at hs; exact absurd hs (by decide)

/-- The stack's words, kept by the frame's writes. -/
theorem msg35 {K : Nat} {m d : MachineData} (hpre : Pre K m) (c : C0 m d) :
    ∀ i < (argsOf m).ml, word d.dmem (stP m + BitVec.ofNat 64 (8 * i)) = (argsOf m).msg i := by
  intro i hi
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨-, bN', -⟩ := stackPart hpre (b := B m) (n := 224) (by omega) (by omega)
  have ha := apart_part hpre hpre.sS (b := B m) (k := 224) (by omega) (by omega)
  have hs := hpre.sN
  unfold NoWrap at hs
  have hi' : i < stN m := hi
  refine c.fr.word fun j hj h => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
  exact not_inRange_of_apart ha hpre.sN bN' (by omega) h

/-- The lanes: `n_lanes` rows of `2^(log_n - 6)` words. -/
theorem mr_eq {K : Nat} {m : MachineData} (hpre : Pre K m) :
    0 < (argsOf m).rw ∧ 0 < (argsOf m).mr ∧ (argsOf m).ml = (argsOf m).rw * (argsOf m).mr ∧ (argsOf m).lm = true := by
  have hl := hpre.lanes
  have h1 := hpre.nl1
  have hmr : (argsOf m).mr = 2 ^ (lnOf m - 6) := by
    show stN m / nLanes m = _
    rw [hl, Nat.mul_div_cancel_left _ (by omega)]
  refine ⟨h1, by rw [hmr]; exact Nat.two_pow_pos _, ?_, rfl⟩
  rw [hmr]
  exact hl

/-- **The `ProverData` at frame 96** is `argsOf m`'s, its blocks fresh since the entry. -/
theorem pd35 {K : Nat} {m d : MachineData} {d2 : DataMem} (hpre : Pre K m) (c : C0 m d)
    (hr : WhirCommit.Res d d2) : PDAt (argsOf m) m.dmem d2 (at' (B m) 96) := by
  have ha := args_eq hpre c
  obtain ⟨h1, h2, h3, h4⟩ := mr_eq hpre
  have hcw := cwM_congr (argsOf m) _ h1 h2 h3 h4 (msg35 hpre c)
  have hnd := node_congr (argsOf m) _ h1 h2 h3 h4 (msg35 hpre c)
  have ho : WhirCommit.outOf d = at' (B m) 96 := c.rdi
  have hk : Kept m.dmem d.dmem := c.cf.kept
  obtain ⟨rcap, rlen, rnlv, rrw, rlw, rcwB, rcw, rlcap, rlvB, rlv⟩ := hr
  rw [ha, ho] at *
  have nl64 := hpre.nl64
  refine ⟨rcap, rlen, rnlv, ?_, ?_, blk_of hk rcwB, fun i hi => (rcw i hi).trans (by rw [hcw]), rlcap,
    blk_of hk rlvB, fun k hk' => ?_⟩
  · rw [rrw, c.rcx]; rfl
  · rw [rlw, c.r8]; rfl
  · obtain ⟨l1, l2, l3, l4⟩ := rlv k hk'
    exact ⟨l1, l2, blk_of hk l3, fun t ht j hj => (l4 t ht j hj).trans (by
      unfold Args.nodeW
      rw [hnd])⟩

end

end

end X86.Pilot.SOCS0
