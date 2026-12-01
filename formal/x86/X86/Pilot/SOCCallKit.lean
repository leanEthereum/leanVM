module

public import X86.Pilot.SOCTKit
public import X86.Pilot.ImageFacts
public import X86.Pilot.ConstraintsProvePs

/-!
# `stack_open::commit`: what the callees' preconditions ask at a call

A table of the image: data memory at the entry, outside the precondition's stack, `ps`, the result, the registry and
the stream's block (`img_tbl`); a range of such bytes is apart from the stream's block at every cut (`blk_apart`); the
callee's stack below the call (`stk_call`); the prover state equal where its bytes are (`psOf_congr`).
-/

namespace X86.Pilot.SOCCall

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.SOCModel
  X86.Pilot.SOCCuts X86.Pilot.SOCKit X86.Pilot.SOCImg X86.Pilot.SOCFresh X86.Pilot.SOCBody X86.Pilot.StackOpenPs
  X86.Pilot.SOCT X86.Cfg
open X86.Pilot.StackOpenDefs (at' PsBytes PSOk psOf)
open X86.Pilot.StackOpenHead (MkBytes StBytes)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **A table of the image**: data memory at the entry, apart from what the call may write. -/
theorem img_tbl {K : Nat} {m : MachineData} (hpre : Pre K m) {l : Label} {n : Nat}
    (hc : (X86.Code.image.find l).any (fun p => decide (n ≤ usizes p.1)) = true) {q : BitVec 64}
    (hq : InRange (KeccakF.tbl l) n q) : (m.dmem.get? q).isSome ∧
      ¬(InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨ InRange (outP m) 112 q ∨
        InRange (psA m) 280 q ∨ PsBlk m q) := by
  cases hf : X86.Code.image.find l with
  | none => rw [hf] at hc; simp at hc
  | some p =>
    obtain ⟨ds, a⟩ := p
    rw [hf] at hc
    have hn : n ≤ usizes ds := by simpa using hc
    have hs := DataTree.All.find hpre.imgSep hf
    have hd := DataTree.All.find hpre.img hf
    unfold KeccakF.tbl at hq
    have hq' : (q - (Labels.label l).toBitVec).toNat < n := hq
    have e := add_sub_q (Labels.label l).toBitVec q
    refine ⟨?_, ?_⟩
    · have := DirsAt.mapped hd _ (show (q - (Labels.label l).toBitVec).toNat < usizes ds by omega)
      rwa [e] at this
    · have := hs _ (show (q - (Labels.label l).toBitVec).toNat < usizes ds by omega)
      intro hx
      apply this
      rw [e]
      exact hx

/-- **A range of data bytes outside the stream's block at the entry** is apart from the stream's block at a cut. -/
theorem blk_apart {K : Nat} {m : MachineData} {st : MachineState} (bd : Body K m st) {a : BitVec 64} {n : Nat}
    (hna : NoWrap a n) (hn : 0 < n) (h : ∀ q, InRange a n q → (m.dmem.get? q).isSome ∧ ¬PsBlk m q)
    (hc : capAt st.data.dmem (strV m) ≠ 0) :
    Apart (ptrAt st.data.dmem (strV m)) (capAt st.data.dmem (strV m) * 16) a n := by
  refine (apart_of_out hna hn (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)) fun i hi ha => ?_).symm
  obtain ⟨h1, h2⟩ := h _ ha
  have hs : SB m st.data.dmem (ptrAt st.data.dmem (strV m) + BitVec.ofNat 64 i) := by
    unfold SB blkAt
    simp only [hc, ite_false]
    exact inR (by omega)
  exact (kO bd h1 h2).2 hs

/-- **The callee's stack**, RSP at frame `o`. -/
theorem stk_call {K fr o : Nat} {m d : MachineData} (hpre : Pre K m) (hsp : rspOf d = at' (B m) o) (ho : o ≤ 224)
    (hfr : fr ≤ K + o) (hd : ∀ q, InRange (Stack K m).1 (Stack K m).2 q → (d.dmem.get? q).isSome)
    (hdf : d.df = m.df) : Stk fr d := by
  obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
  have e : (rspOf d).toNat = (rspOf m).toNat - 224 + o := by rw [hsp]; exact bN hpre ho
  have hW : (W fr d).toNat = (rspOf m).toNat - 224 + o - (stack + fr) := by
    unfold W; rw [toNat_below (by omega), e]
  obtain ⟨-, hn, hg⟩ := stackPart hpre (b := W fr d) (n := stack + fr + 8) (by rw [hW]; omega) (by rw [hW]; omega)
  exact ⟨by omega, fun i hi => hd _ (stack_in hpre (n := stack + fr + 8) (by rw [hW]; omega) (by rw [hW]; omega)
    (inR hi)), hn, hg, hdf.trans hpre.stk.df⟩

omit [XHostV] [AllocModel] in
/-- The hints' bytes, the memories agreeing on them. -/
theorem mk_congr {d d' : DataMem} {p : BitVec 64} (h : ∀ q, MkBytes d p q → d'.get? q = d.get? q)
    (q : BitVec 64) : MkBytes d' p q ↔ MkBytes d p q := by
  have h24 : ∀ q, InRange (at' p 256) 24 q → d'.get? q = d.get? q := fun q hq => h q (.inl hq)
  obtain ⟨mp, ml⟩ := hdr_in (a := at' p 256) (o := 0) (by decide) h24
  rw [show at' (at' p 256) 0 = at' p 256 from BitVec.add_zero _] at mp ml
  have hv : ∀ q, InRange (ptrAt d (at' p 256)) (24 * lenAt d (at' p 256)) q → d'.get? q = d.get? q :=
    fun q hq => h q (.inr (.inl hq))
  unfold MkBytes
  simp only []
  rw [mp, ml]
  refine or_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun i => and_congr_right fun hi => ?_))
  obtain ⟨vp, vl⟩ := hdr_in (o := 24 * i) (by omega) hv
  rw [vp, vl]
  refine or_congr Iff.rfl (exists_congr fun j => and_congr_right fun hj => ?_)
  have ha : ∀ q, InRange (ptrAt d (at' (ptrAt d (at' p 256)) (24 * i)))
      (56 * lenAt d (at' (ptrAt d (at' p 256)) (24 * i))) q → d'.get? q = d.get? q :=
    fun q hq => h q (.inr (.inr ⟨i, hi, .inl hq⟩))
  obtain ⟨ap, al⟩ := hdr_in (o := 56 * j) (by omega) ha
  obtain ⟨bp, bl⟩ := hdr_in (o := 56 * j + 24) (by omega) ha
  rw [ConstraintsProvePs.at_at', ap, al, bp, bl]

end

end

end X86.Pilot.SOCCall
