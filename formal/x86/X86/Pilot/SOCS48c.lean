module

public import X86.Pilot.SOCS48b
public import X86.Pilot.RoundTr
public import X86.Pilot.FmAddModel

/-!
# `stack_open::commit`: back from `add_scalars` (`S48`)

`add_scalars`' writes as a transcript step's (`tx48`), the prover state after it the root's two scalars sent from the
entry's (`ps52`), then `A52` and the step.
-/

namespace X86.Pilot.SOCS48

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.StackOpenPs X86.Pilot.ProverTr X86.Pilot.StackOpenModel X86.Cfg
open X86.Pilot.StackOpenDefs (at' PsBytes psOf)
open X86.Pilot.StackOpenHead (MkBytes)

@[expose] public section

/-- Lanes past the 25th zero, kept by an absorb. -/
theorem absorb_z {t : T} (hz : ∀ j, 25 ≤ j → t.ln j = 0) (hn : t.n ≤ 4) (c0 c1 tag : BitVec 64) :
    ∀ j, 25 ≤ j → (absorb t c0 c1 tag).ln j = 0 := by
  intro j hj
  unfold absorb
  dsimp only
  split
  · simp only [show ¬j < 4 by omega, show ¬j < 16 by omega, ite_false, StackOpenHead.lane_big hj]; rfl
  · simp only [show ¬(4 * t.n ≤ j ∧ j < 4 * t.n + 4) by omega, ite_false]
    exact hz j hj

theorem observeAll_z : ∀ (xs : List (List (BitVec 64))) {t : T}, (∀ j, 25 ≤ j → t.ln j = 0) → t.n ≤ 4 →
    ∀ j, 25 ≤ j → (observeAll t xs).ln j = 0
  | [], _, hz, _ => hz
  | _ :: xs, _, hz, hn => observeAll_z xs (absorb_z hz hn _ _ _) (absorb_n hn)

section
variable [XHostV] [AllocModel]

/-- The stream's header at the call is the cut's. -/
theorem hdr48 {K k : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (a48 : A48 K k m st)
    {d : MachineData} (c : C48 m st d) : ptrAt d.dmem (strV m) = ptrAt st.data.dmem (strV m) ∧
      capAt d.dmem (strV m) = capAt st.data.dmem (strV m) ∧ lenAt d.dmem (strV m) = lenAt st.data.dmem (strV m) ∧
      lenAt st.data.dmem (strV m) = lenAt m.dmem (strV m) := by
  have h280 : ∀ q, InRange (psA m) 280 q → d.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    c.fr q fun h => not_both hpre.psS hpre.psN (stk_ok hpre).2.1 hq (frame_stk hpre (by decide) (by decide) h)
  have hw : word d.dmem (strV m) = word st.data.dmem (strV m) := word_in (a := psA m) (o := 232) (by decide) h280
  exact ⟨(hdr_in (a := psA m) (o := 232) (by decide) h280).1, by unfold capAt; rw [hw],
    (hdr_in (a := psA m) (o := 232) (by decide) h280).2,
    (hdr_in (a := psA m) (o := 232) (by decide) fun q hq => a48.psE q (.inl hq)).2⟩

/-- **`add_scalars`' writes**, with the walk's, as a transcript step's. -/
theorem tx48 {K k : Nat} {m : MachineData} (hpre : Pre K m) (hK : 400 ≤ K) {st : MachineState} (a48 : A48 K k m st)
    {d : MachineData} (c : C48 m st d) {q : BitVec 64}
    (h : InRange (B m + BitVec.ofNat 64 16) 8 q ∨ AddScalars.Fr d q) : TX K m st.data.dmem q := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  obtain ⟨hpt, hcap, -, -⟩ := hdr48 hpre a48 c
  have hsel : AddScalars.selfOf d = psA m := c.rdi
  have hW : (W 416 d).toNat = (rspOf m).toNat - 224 + 16 - (stack + 416) := by
    unfold W; rw [c.rsp, toNat_below (by rw [eB 16 (by decide)]; omega), eB 16 (by decide)]
  -- a stack byte below frame 32 is a write the step may make
  have low : ∀ {b : BitVec 64} {n : Nat}, (rspOf m).toNat - (stack + 224 + K) ≤ b.toNat →
      b.toNat + n ≤ (rspOf m).toNat - 224 + 24 → InRange b n q → StkW K m q := fun {b} {n} h1 h2 hq => by
    obtain ⟨-, hn, -⟩ := stackPart hpre (b := b) (n := n) h1 (by omega)
    have := stack_wr hpre (b := b) (n := n) h1 (by omega) hq
    rw [inRange_iff hn] at hq
    refine ⟨this, fun h' => ?_, fun h' => ?_⟩
    · rw [inRange_iff (by rw [eB 32 (by decide)]; omega), eB 32 (by decide)] at h'; omega
    · rw [inRange_iff (by rw [eB 96 (by decide)]; omega), eB 96 (by decide)] at h'; omega
  rcases h with h | h | h | h | h | h
  · exact .inr (.inr (.inl (low (by rw [eB 16 (by decide)]; omega) (by rw [eB 16 (by decide)]; omega) h)))
  · rw [hsel] at h
    exact .inl (inR_shift h (by decide))
  · refine .inr (.inl ?_)
    unfold AddScalars.ptrM AddScalars.blkM AddScalars.vOf at h
    rw [hsel] at h
    unfold SB blkAt
    unfold blkAt at h
    rwa [show psA m + BitVec.ofNat 64 232 = strV m from rfl, hpt, hcap] at h
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inl (low (by rw [hW]; omega_only [h0, hK]) (by rw [hW]; omega_only [h0, hK]) h)))
  · refine .inr (.inr (.inr (.inr ?_)))
    cases e : st.data.dmem.get? q with
    | none => rfl
    | some v =>
      have := c.cf.kept q (by rw [e]; rfl)
      rw [h] at this
      exact absurd this (by decide)

/-- The root's words at frame 64, at the call. -/
theorem xs48 {K k : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (a48 : A48 K k m st)
    {d : MachineData} (c : C48 m st d) :
    AddScalars.xsOf d = [[(rootM m).getD 0 0, (rootM m).getD 1 0], [(rootM m).getD 2 0, (rootM m).getD 3 0]] := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  have hw : ∀ t < 4, word d.dmem (B m + BitVec.ofNat 64 64 + BitVec.ofNat 64 (8 * t)) = (rootM m).getD t 0 :=
    fun t ht => by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      rw [c.fr.word fun j hj h => by
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, inRange_iff (by rw [eB 16 (by decide)]; omega),
          eB 16 (by decide), toNat_add_ofNat _ _ (by omega), hB] at h
        omega]
      exact a48.rt t ht
  unfold AddScalars.xsOf
  rw [show AddScalars.xsP d = B m + BitVec.ofNat 64 64 from c.rsi,
    show AddScalars.nOf d = 2 by unfold AddScalars.nOf; rw [c.rdx]; rfl]
  have e : ∀ a : BitVec 64, elems d.dmem a 2 2 = [[word d.dmem (a + BitVec.ofNat 64 (8 * 0)),
      word d.dmem (a + BitVec.ofNat 64 (8 * 1))], [word d.dmem (a + BitVec.ofNat 64 (8 * 2)),
      word d.dmem (a + BitVec.ofNat 64 (8 * 3))]] := fun a => rfl
  rw [e, hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide)]

end

end

end X86.Pilot.SOCS48
