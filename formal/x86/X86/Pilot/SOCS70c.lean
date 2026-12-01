module

public import X86.Pilot.SOCS70b

/-!
# `stack_open::commit`: `add_scalar`'s writes (`S70`)

`X70`: `add_scalar`'s frame without its new block, whose bytes outside the old one were not data memory (`fr70`);
with the walk's, a transcript step's writes, none in the frame from 24 on (`tx70`); the `ProverData`'s blocks kept
(`pdb70`).
-/

namespace X86.Pilot.SOCS70

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCBody X86.Pilot.SOCStep X86.Pilot.SOCFresh X86.Pilot.SOCT
  X86.Pilot.SOCCall X86.Pilot.SOCKeep X86.Pilot.StackOpenPs X86.Cfg
open X86.Pilot.StackOpenDefs (at' PsBytes psOf vecE esAt)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- `add_scalar`'s frame without its new block. -/
def X70 (d : MachineData) (q : BitVec 64) : Prop :=
  InRange (AddScalar.selfOf d + BitVec.ofNat 64 24) 232 q ∨ InRange (AddScalar.ptrM d) (AddScalar.blkM d) q ∨
    InRange base size q ∨ InRange (W 384 d) (stack + 384) q ∨ d.dmem.get? q = none

omit [XHostV] in
theorem fr70 {d d' : MachineData} (hq : AddScalar.Post d d') : SameOutside d.dmem d'.dmem (X70 d) := by
  obtain ⟨-, -, -, -, hre, hfr, -⟩ := hq
  refine hfr.mono fun q h => ?_
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · by_cases ho : InRange (AddScalar.ptrM d) (AddScalar.blkM d) q
    · exact .inr (.inl ho)
    · refine .inr (.inr (.inr (.inr ?_)))
      have e := add_sub_q (ptrAt d'.dmem (AddScalar.vOf d)) q
      have := hre.1 _ h (by rw [e]; exact ho)
      rwa [e] at this
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))

/-- The old block at the call is the cut's stream block. -/
theorem blk70 {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} {d : MachineData}
    (c : C70 m st d) : InRange (AddScalar.ptrM d) (AddScalar.blkM d) = SB m st.data.dmem := by
  obtain ⟨hpt, hcap, -⟩ := hdr70 hpre c
  funext q
  unfold AddScalar.ptrM AddScalar.blkM AddScalar.vOf SB blkAt
  rw [show AddScalar.selfOf d + BitVec.ofNat 64 232 = strV m by rw [show AddScalar.selfOf d = psA m from c.rdi]; rfl,
    hpt, hcap]

/-- A byte of the new block: the old block's or not data memory at the cut. -/
theorem new70 {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} {d d' : MachineData}
    (c : C70 m st d) (hq : AddScalar.Post d d') {q : BitVec 64}
    (h : InRange (ptrAt d'.dmem (strV m)) (capAt d'.dmem (strV m) * 16) q) :
    SB m st.data.dmem q ∨ st.data.dmem.get? q = none := by
  obtain ⟨-, -, -, -, hre, -, -⟩ := hq
  have hv : AddScalar.vOf d = strV m := by unfold AddScalar.vOf; rw [show AddScalar.selfOf d = psA m from c.rdi]; rfl
  rw [hv] at hre
  by_cases ho : InRange (AddScalar.ptrM d) (AddScalar.blkM d) q
  · rw [blk70 hpre c] at ho; exact .inl ho
  · refine .inr ?_
    have e := add_sub_q (ptrAt d'.dmem (strV m)) q
    have := hre.1 _ h (by rw [e]; exact ho)
    rw [e] at this
    cases e2 : st.data.dmem.get? q with
    | none => rfl
    | some v =>
      have hk := c.cf.kept q (by rw [e2]; rfl)
      rw [this] at hk
      exact absurd hk (by decide)

/-- **`add_scalar`'s writes**, with the walk's, as a transcript step's; none at the frame from 24 on. -/
theorem tx70 {K : Nat} {m : MachineData} (hpre : Pre K m) (hK : 1128 ≤ K) {st : MachineState}
    (bd : Body K m st) {d : MachineData} (c : C70 m st d) {q : BitVec 64}
    (h : InRange (B m + BitVec.ofNat 64 16) 8 q ∨ X70 d q) :
    TX K m st.data.dmem q ∧ (InRange (Stack K m).1 (Stack K m).2 q → (rspOf m).toNat - 200 ≤ q.toNat → False) := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have eB : ∀ o, o ≤ 224 → (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := fun o ho => bN hpre ho
  have hsel : AddScalar.selfOf d = psA m := c.rdi
  have hW : (W 384 d).toNat = (rspOf m).toNat - 224 + 16 - (stack + 384) := by
    unfold W; rw [c.rsp, toNat_below (by rw [eB 16 (by decide)]; omega_only [h0, hK]), eB 16 (by decide)]
  have low : ∀ {b : BitVec 64} {n : Nat}, (rspOf m).toNat - (stack + 224 + K) ≤ b.toNat →
      b.toNat + n ≤ (rspOf m).toNat - 224 + 24 → InRange b n q →
      TX K m st.data.dmem q ∧ (InRange (Stack K m).1 (Stack K m).2 q → (rspOf m).toNat - 200 ≤ q.toNat → False) :=
    fun {b} {n} h1 h2 hq => by
      obtain ⟨-, hn, -⟩ := stackPart hpre (b := b) (n := n) h1 (by omega)
      have := stack_wr hpre (b := b) (n := n) h1 (by omega) hq
      rw [inRange_iff hn] at hq
      refine ⟨.inr (.inr (.inl ⟨this, fun h' => ?_, fun h' => ?_⟩)), fun _ _ => by omega⟩
      · rw [inRange_iff (by rw [eB 32 (by decide)]; omega), eB 32 (by decide)] at h'; omega
      · rw [inRange_iff (by rw [eB 96 (by decide)]; omega), eB 96 (by decide)] at h'; omega
  have pn := hpre.psN
  unfold NoWrap at pn
  rcases h with h | h | h | h | h | h
  · exact low (by rw [eB 16 (by decide)]; omega) (by rw [eB 16 (by decide)]; omega) h
  · rw [hsel] at h
    have hp : InRange (psA m) 256 q := by
      rw [inRange_iff (show NoWrap (psA m + BitVec.ofNat 64 24) 232 by
        unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
      rw [inRange_iff (show NoWrap (psA m) 256 by unfold NoWrap; omega)]
      omega
    exact ⟨.inl hp, fun hs _ => not_both hpre.psS hpre.psN (stk_ok hpre).2.1 (hp.mono (by decide)) hs⟩
  · rw [blk70 hpre c] at h
    exact ⟨.inr (.inl h), fun hs _ => (kO bd (stk_m hpre hs) (stk_notB hpre hs)).2 h⟩
  · exact ⟨.inr (.inr (.inr (.inl h))), fun hs _ => stk_notG hpre hs h⟩
  · exact low (by rw [hW]; omega_only [h0, hK]) (by rw [hW]; omega_only [h0, hK]) h
  · have hn : st.data.dmem.get? q = none := by
      cases e : st.data.dmem.get? q with
      | none => rfl
      | some v =>
        have := c.cf.kept q (by rw [e]; rfl)
        rw [h] at this
        exact absurd this (by decide)
    refine ⟨.inr (.inr (.inr (.inr hn))), fun hs _ => ?_⟩
    have := stk_data hpre bd.cf hs
    rw [hn] at this
    exact absurd this (by decide)

/-- **The `ProverData`'s blocks** through a transcript step. -/
theorem pdbT {K : Nat} {m : MachineData} (hpre : Pre K m) {st st' : MachineState} (bd : Body K m st)
    (hcf : CallFrameOut st.data (B m) (ws m) (SB m st.data.dmem) st'.data)
    (hf : SameOutside st.data.dmem st'.data.dmem (TX K m st.data.dmem))
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → ¬SB m st.data.dmem q → live st'.data.dmem q = live st.data.dmem q) :
    ∀ q, PDB (argsOf m) st'.data.dmem (at' (B m) 96) q ↔ PDB (argsOf m) st.data.dmem (at' (B m) 96) q := by
  have hpos : 0 < (argsOf m).cwLen := by
    show 0 < stN m * 2 ^ rtOf m
    have := hpre.lanes; have := hpre.nl1
    exact Nat.mul_pos (by rw [hpre.lanes]; exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  exact (PDAt.keep bd.pd hpos hf
    (fun q hx hq => (tx_stk hpre bd (frame_stk hpre (by decide) (by decide) hq) hx).2.2 hq)
    (fun q hx hb => tx_pdb hpre bd hb hx) (fun q hb => hlv q (pdb_byte bd.pd hb).2.1 fun h => bd.sPD q h hb)
    (fun q hb hs => hcf.kept q (fun h => bd.sPD q h hb) hs)).2

end

end

end X86.Pilot.SOCS70
