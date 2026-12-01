module

public import X86.Pilot.SOCStepKit

/-!
# `stack_open::commit`: `Body` through a transcript step

A step that pushes to the stream (`add_scalars`, `grind`, `add_scalar`) writes `ps`'s first 256 bytes, the stream's
block (`SB`), stack bytes outside frame words 32 to 40 and 96 to 160 (`StkW`), the registry and bytes that were not data
memory (`TX`); the stream's new block holds bytes of the old one or bytes that were not data memory. Such a step keeps
`Body` (`Body.keepT`).
-/

namespace X86.Pilot.SOCT

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCImg X86.Pilot.SOCFresh X86.Pilot.SOCBody X86.Pilot.StackOpenPs
  X86.Cfg
open X86.Pilot.StackOpenDefs (at' PsBytes PSOk)
open X86.Pilot.StackOpenHead (MkBytes)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The stream's block at `d`. -/
def SB (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (ptrAt d (strV m)) (blkAt d (strV m) 16) q

/-- Stack bytes below the return address outside frame words 32 to 40 and 96 to 160. -/
def StkW (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (Stack K m).1 (stack + 224 + K) q ∧ ¬InRange (at' (B m) 32) 8 q ∧ ¬InRange (at' (B m) 96) 64 q

/-- What a transcript step from `d` may write. -/
def TX (K : Nat) (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (psA m) 256 q ∨ SB m d q ∨ StkW K m q ∨ InRange base size q ∨ d.get? q = none

theorem nd_of {K : Nat} {m : MachineData} {st : MachineState} (bd : Body K m st) {q : BitVec 64}
    (h : st.data.dmem.get? q = none) : PsBlk m q ∨ m.dmem.get? q = none := by
  cases e : m.dmem.get? q with
  | none => exact .inr rfl
  | some v =>
    refine .inl (Classical.byContradiction fun hb => ?_)
    have := bd.cf.kept q hb (by rw [e]; rfl)
    rw [h] at this
    exact absurd this (by decide)

theorem kO {K : Nat} {m : MachineData} {st : MachineState} (bd : Body K m st) {q : BitVec 64}
    (hm : (m.dmem.get? q).isSome) (hb : ¬PsBlk m q) : (st.data.dmem.get? q).isSome ∧ ¬SB m st.data.dmem q :=
  ⟨bd.cf.kept q hb hm, fun hs => by
    rcases bd.sOld q hs with h | h
    · exact hb h
    · rw [h] at hm; exact absurd hm (by decide)⟩

theorem stk_m {K : Nat} {m : MachineData} (hpre : Pre K m) {q : BitVec 64}
    (hq : InRange (Stack K m).1 (Stack K m).2 q) : (m.dmem.get? q).isSome :=
  mapped_q (stk_ok hpre).1 hq (Nat.le_refl _)

omit [XHostV] in
theorem sw {K : Nat} {m : MachineData} {q : BitVec 64} (h : InRange (Stack K m).1 (stack + 224 + K) q) :
    InRange (Stack K m).1 (Stack K m).2 q :=
  h.mono (by show stack + 224 + K ≤ stack + 232 + K; omega)

theorem ps_notB {K : Nat} {m : MachineData} (hpre : Pre K m) {q : BitVec 64} (hq : InRange (psA m) 280 q) :
    ¬PsBlk m q := fun hb => by
  obtain ⟨hc, e1, e2, hv⟩ := sblk hpre hb
  have ha := hpre.sbS hc
  rw [e1, e2] at ha
  exact not_both ha hv hpre.psN hb hq

theorem tx_stk {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (bd : Body K m st) {q : BitVec 64}
    (hq : InRange (Stack K m).1 (Stack K m).2 q) (hx : TX K m st.data.dmem q) : StkW K m q := by
  rcases hx with h | h | h | h | h
  · exact (not_both hpre.psS hpre.psN (stk_ok hpre).2.1 (h.mono (by decide)) hq).elim
  · exact absurd h (kO bd (stk_m hpre hq) (stk_notB hpre hq)).2
  · exact h
  · exact absurd h (stk_notG hpre hq)
  · have := stk_data hpre bd.cf hq
    rw [h] at this
    exact absurd this (by decide)

theorem tx_pdb {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (bd : Body K m st) {q : BitVec 64}
    (hq : PDB (argsOf m) st.data.dmem (at' (B m) 96) q) (hx : TX K m st.data.dmem q) : False := by
  obtain ⟨hn, hs, hg⟩ := pdb_byte bd.pd hq
  rcases hx with h | h | h | h | h
  · have := (hpre.psR q (.inl (h.mono (by decide)))).1
    rw [hn] at this
    exact absurd this (by decide)
  · exact bd.sPD q h hq
  · have := stk_m hpre (sw h.1)
    rw [hn] at this
    exact absurd this (by decide)
  · exact hg h
  · rw [h] at hs
    exact absurd hs (by decide)

theorem tx_mk {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (bd : Body K m st) {q : BitVec 64}
    (hq : MkBytes m.dmem (psA m) q) (hx : TX K m st.data.dmem q) : False := by
  obtain ⟨hs, hnS, hnG, -⟩ := hpre.psR q (SOCKit.mk_sub hq)
  rcases hx with h | h | h | h | h
  · exact hpre.mkP q hq h
  · exact (kO bd hs (hpre.mkB q hq)).2 h
  · exact hnS (sw h.1)
  · exact hnG h
  · have := (kO bd hs (hpre.mkB q hq)).1
    rw [h] at this
    exact absurd this (by decide)

theorem tx_wr {K : Nat} {m : MachineData} {st : MachineState} (bd : Body K m st) {q : BitVec 64}
    (hx : TX K m st.data.dmem q) : Wr K m q := by
  rcases hx with h | h | h | h | h
  · exact .inr (.inl (h.mono (by decide)))
  · rcases bd.sOld q h with h | h
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inl h.1))
  · exact .inr (.inr (.inr (.inl h)))
  · rcases nd_of bd h with h | h
    · exact .inr (.inr (.inr (.inr (.inr h))))
    · exact .inr (.inr (.inr (.inr (.inl h))))

omit [XHostV] in
/-- A vector whose header is kept, its block data memory and its entry kept. -/
theorem vecAt_keepR {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e)
    (h24 : ∀ q, InRange v 24 q → d'.get? q = d.get? q)
    (hlive : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v))
    (hm : capAt d v ≠ 0 → Mapped d' (ptrAt d v) (capAt d v * e)) : VecAt d' v e := by
  obtain ⟨hp, hl⟩ := hdr_in (a := v) (o := 0) (by decide) h24
  have hw := word_in (a := v) (o := 0) (by decide) h24
  simp only [at', BitVec.add_zero] at hp hl hw
  have hc' : capAt d' v = capAt d v := by unfold capAt; rw [hw]
  refine ⟨by rw [hl, hc']; exact h.le, by rw [hc']; exact h.capOk, fun h0 => ?_⟩
  rw [hc'] at h0 ⊢
  rw [hp]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.own h0
  exact ⟨o1, by rw [hlive h0]; exact o2, hm h0, o4, o5, o6⟩

/-- A byte of the hints' block: data memory at the entry, outside the stream's block there. -/
theorem mk_blk {K : Nat} {m : MachineData} (hpre : Pre K m) {st : MachineState} (bd : Body K m st) {q : BitVec 64}
    (hq : InRange (ptrAt st.data.dmem (mkV m)) (capAt st.data.dmem (mkV m) * 24) q) :
    (m.dmem.get? q).isSome ∧ ¬PsBlk m q := by
  have h24 : ∀ q, InRange (mkV m) 24 q → st.data.dmem.get? q = m.dmem.get? q := fun q hq => bd.mkE q (.inl hq)
  obtain ⟨hp, -⟩ := hdr_in (a := mkV m) (o := 0) (by decide) h24
  have hw := word_in (a := mkV m) (o := 0) (by decide) h24
  simp only [at', BitVec.add_zero] at hp hw
  have hc : capAt st.data.dmem (mkV m) = capAt m.dmem (mkV m) := by unfold capAt; rw [hw]
  rw [hp, hc] at hq
  have hc0 : capAt m.dmem (mkV m) ≠ 0 := fun h0 => by
    rw [h0] at hq; unfold InRange at hq; omega
  obtain ⟨-, -, o3, o4, -, -⟩ := hpre.psOk.merkle.own hc0
  refine ⟨mapped_q o3 hq (Nat.le_refl _), fun hb => ?_⟩
  obtain ⟨hs, e1, e2, hv⟩ := sblk hpre hb
  have ha := hpre.sbH hs hc0
  rw [Nat.mul_comm] at hv
  exact not_both ha hv o4 (by unfold PsBlk at hb; rwa [Nat.mul_comm] at hb) hq

/-- The hints' vector through a transcript step. -/
theorem mk_keep {K : Nat} {m : MachineData} (hpre : Pre K m) {st st' : MachineState} (bd : Body K m st)
    (hcf : CallFrameOut st.data (B m) (ws m) (SB m st.data.dmem) st'.data)
    (hf : SameOutside st.data.dmem st'.data.dmem (TX K m st.data.dmem))
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → ¬SB m st.data.dmem q → live st'.data.dmem q = live st.data.dmem q) :
    VecAt st'.data.dmem (mkV m) 24 := by
  have hv := bd.psOk.merkle
  have hk : ∀ q, InRange (ptrAt st.data.dmem (mkV m)) (capAt st.data.dmem (mkV m) * 24) q →
      (st.data.dmem.get? q).isSome ∧ ¬SB m st.data.dmem q := fun q hq => by
    obtain ⟨h1, h2⟩ := mk_blk hpre bd hq
    exact kO bd h1 h2
  refine vecAt_keepR hv (fun q hq => hf q (tx_mk hpre bd (.inl hq))) (fun h0 => ?_) (fun h0 i hi => ?_)
  · have := hk (ptrAt st.data.dmem (mkV m)) (inR0 (Nat.mul_pos (Nat.pos_of_ne_zero h0) (by decide)))
    exact hlv _ this.1 this.2
  · have := hk _ (inR hi)
    exact hcf.kept _ this.2 this.1

/-- **`Body` through a transcript step.** -/
theorem Body.keepT {K : Nat} {m : MachineData} (hpre : Pre K m) {st st' : MachineState} (bd : Body K m st)
    (hcf : CallFrameOut st.data (B m) (ws m) (SB m st.data.dmem) st'.data)
    (hf : SameOutside st.data.dmem st'.data.dmem (TX K m st.data.dmem))
    (hN : ∀ q, SB m st'.data.dmem q → SB m st.data.dmem q ∨ st.data.dmem.get? q = none)
    (hlv : ∀ q, (st.data.dmem.get? q).isSome → ¬SB m st.data.dmem q → live st'.data.dmem q = live st.data.dmem q)
    (hvec : VecAt st'.data.dmem (strV m) 16) (hlen : lenAt st'.data.dmem (strV m) ≤ lenAt m.dmem (strV m) + 4)
    (h12 : reg st'.data .r12 = reg st.data .r12) (h14 : reg st'.data .r14 = reg st.data .r14)
    (h15 : reg st'.data .r15 = reg st.data .r15) (hbx : reg st'.data .rbx = reg st.data .rbx) : Body K m st' := by
  have fr : SameOutside m.dmem st'.data.dmem (Wr K m) := (bd.fr.trans hf).mono fun q h => h.elim id (tx_wr bd)
  have hpos : 0 < (argsOf m).cwLen := by
    show 0 < stN m * 2 ^ rtOf m
    have := hpre.lanes; have := hpre.nl1
    exact Nat.mul_pos (by rw [hpre.lanes]; exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  have pdk := PDAt.keep bd.pd hpos hf
    (fun q hx hq => (tx_stk hpre bd (frame_stk hpre (by decide) (by decide) hq) hx).2.2 hq)
    (fun q hx hb => tx_pdb hpre bd hb hx) (fun q hb => hlv q (pdb_byte bd.pd hb).2.1 fun h => bd.sPD q h hb)
    (fun q hb hs => hcf.kept q (fun h => bd.sPD q h hb) hs)
  refine ⟨⟨hcf.words, hcf.df.trans bd.cf.df, fun q hb hm => hcf.kept q (kO bd hm hb).2 (kO bd hm hb).1⟩, fr,
    fun q hq hb => (hlv q (kO bd hq hb).1 (kO bd hq hb).2).trans (bd.lv q hq hb), img_keep hpre fr,
    h12.trans bd.r12, h14.trans bd.r14, h15.trans bd.r15, hbx.trans bd.rbx,
    (hf.word fun j hj hx => (tx_stk hpre bd (frame_stk hpre (by decide) (by decide) (inR hj)) hx).2.1
      (inR hj)).trans bd.w32, pdk.1, ⟨hvec, mk_keep hpre bd hcf hf hlv⟩,
    fun q hq => (hN q hq).elim (bd.sOld q) (nd_of bd), fun q hq => (hf q (tx_mk hpre bd hq)).trans (bd.mkE q hq),
    hlen, fun q hq hb => ?_⟩
  rcases hN q hq with h | h
  · exact bd.sPD q h ((pdk.2 q).mp hb)
  · have := (pdb_byte bd.pd ((pdk.2 q).mp hb)).2.1
    rw [h] at this
    exact absurd this (by decide)

end

end

end X86.Pilot.SOCT
