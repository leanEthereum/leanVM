module

public import X86.Pilot.SOCS0Post
public import X86.Pilot.SOCBody

/-!
# `stack_open::commit`: the entry to cut 35 (`S0`)

`walk0` to the call, `commit_words` by `CWPost`, then `A35`: the `ProverData` at frame 96 (`pd35`), the prover
state's bytes untouched (`ps35`).
-/

namespace X86.Pilot.SOCS0

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.SOCModel X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCImg X86.Code.F.Stack_open_commit
open X86.Pilot.StackOpenDefs (at' PsBytes PSOk)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The entry to `commit_words`' return.** -/
theorem s0 {K SX k : Nat} (hp : Placed code k) (hK : SX + 1128 ≤ K)
    (hcw : Spec (Labels.label cwL) (WhirCommit.Pre SX) (CWPost0 SX)) : SOCCuts.S0 K k := by
  intro m hpre
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  refine walk0 hp hpre fun st1 c hpc1 => ?_
  have hsp : (rspOf st1.data).toNat = (rspOf m).toNat - 224 := by rw [c.rsp, hB]
  have hO : (WhirCommit.outOf st1.data).toNat = (rspOf m).toNat - 224 + 96 := by
    unfold WhirCommit.outOf; rw [c.rdi]; exact bN hpre (by decide)
  have hW : (WhirCommit.W SX st1.data).toNat = (rspOf m).toNat - 224 - (1128 + SX) := by
    unfold WhirCommit.W; rw [toNat_below (by omega_only [h0, h8, hK, hsp]), hsp]
  obtain ⟨bM, bN', bG⟩ := stackPart hpre (b := B m) (n := 232) (by omega) (by omega)
  -- a frame byte from 176 on misses `commit_words`' writes
  have miss : ∀ o, 176 ≤ o → o < 232 → ¬(InRange (WhirCommit.outOf st1.data) 64 (B m + BitVec.ofNat 64 o) ∨
      InRange (WhirCommit.W SX st1.data) (SX + 1136) (B m + BitVec.ofNat 64 o) ∨
      InRange base size (B m + BitVec.ofNat 64 o) ∨ st1.data.dmem.get? (B m + BitVec.ofNat 64 o) = none) := by
    intro o h1 h2 hx
    have eo : (B m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 224 + o := by
      rw [toNat_add_ofNat _ _ (by omega), hB]
    have hW' := hW
    rcases hx with h | h | h | h
    · rw [inRange_iff (by rw [hO]; omega), hO, eo] at h; omega
    · rw [inRange_iff (by rw [hW]; omega_only [h0, h8, hK]), hW', eo] at h; omega_only [h, h0, h8, hK, h1]
    · exact not_inRange_of_apart bG bN' base_nw h2 h
    · have := c.cf.kept _ (bM o h2)
      rw [h] at this
      exact absurd this (by decide)
  refine CallFrame.step c.cf hpc1 hcw (cwPre hpre hK c) (fun _ hq => ⟨hq.1.1.2.1, hq.1.1.2.2⟩) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · intro p hp j hj
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨o1, o2⟩ : 176 ≤ p.1 ∧ p.1 ≤ 224 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact miss _ (by omega) (by omega)
  obtain ⟨⟨⟨hres, hfr, hsv⟩, hlv⟩, hr0⟩ := hq
  have r01 : Reg0 st1.data.dmem := Reg0.keep hpre.r0 c.fr (fun q hq => SOCBody.mapped_q bM hq (by decide))
    c.cf.kept c.lv
  have hX := fun q (h : InRange (B m) 224 q ∨ _) => x35 hpre hK c h
  have fr : SameOutside m.dmem st2.data.dmem (Wr K m) := (c.fr.trans hfr).mono fun q h => by
    rcases hX q h with h | h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
  have hps := ps35 hpre (c.fr.trans hfr) hX
  have hk2 : Kept m.dmem st2.data.dmem := hcf2.kept
  have hlv2 : ∀ q, (m.dmem.get? q).isSome → live st2.data.dmem q = live m.dmem q :=
    fun q hq => (hlv q (c.cf.kept q hq)).trans (c.lv q)
  have h280 : ∀ q, InRange (psA m) 280 q → st2.data.dmem.get? q = m.dmem.get? q := fun q hq => hps q (.inl hq)
  have w32 : word st2.data.dmem (at' (B m) 32) = stP m := by
    refine (hfr.word fun j hj h => ?_).trans c.w32
    have eo : (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 224 + 32 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega), hB]; omega),
        toNat_add_ofNat _ _ (by omega), hB]
    rcases h with h | h | h | h
    · rw [inRange_iff (by rw [hO]; omega), hO, at', eo] at h; omega
    · rw [inRange_iff (by rw [hW]; omega_only [h0, h8, hK]), hW, at', eo] at h; omega_only [h, h0, h8, hK, hj]
    · rw [at', BitVec.add_assoc, ← BitVec.ofNat_add] at h
      exact not_inRange_of_apart bG bN' base_nw (by omega) h
    · have := c.cf.kept _ (bM (32 + j) (by omega))
      rw [at', BitVec.add_assoc, ← BitVec.ofNat_add] at h
      rw [h] at this
      exact absurd this (by decide)
  have hsl : lenAt st2.data.dmem (strV m) = lenAt m.dmem (strV m) := by
    obtain ⟨-, hl⟩ := StackOpenPs.hdr_in (a := strV m) (o := 0) (by decide) fun q hq => h280 q (strV_in hq)
    simp only [at', BitVec.add_zero] at hl
    exact hl
  refine ⟨hpc2, by rw [hsp2, c.rsp], ⟨⟨hcf2.words, hcf2.df, fun q _ hq => hk2 q hq⟩, fr,
    fun q hq _ => hlv2 q hq, img_keep hpre fr, (hcs2 _ rfl).trans c.r12, (hcs2 _ rfl).trans c.r14,
    (hcs2 _ rfl).trans c.r15, (hcs2 _ rfl).trans c.rbx, w32, pd35 hpre c hres,
    psOk_at hpre.psOk h280 hk2 hlv2, sOld_of fun q hq => h280 q (strV_in hq),
    fun q hq => hps q (mk_sub hq), by rw [hsl]; omega, fun q hq hpd => ?_⟩, (hcs2 _ rfl).trans c.r13, hps,
    (hcs2 _ rfl).trans c.rbp, hr0 r01⟩
  have hd := SOCBody.blk_data hpre (SOCBody.blk_entry (fun q hq => h280 q (strV_in hq)) hq)
  rw [(SOCFresh.pdb_byte (pd35 hpre c hres) hpd).1] at hd
  exact absurd hd (by decide)

end

end

end X86.Pilot.SOCS0
