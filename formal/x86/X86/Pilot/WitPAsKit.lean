module

public import X86.Pilot.WitPH333M
public import X86.Pilot.WitPWalksKit
public import X86.Code.F.Prove_a5ef7a26
public import X86.Sym
public import X86.Pilot.ConstraintsProveKit2

/-!
# `Witness::prove`'s `add_scalar` calls: the kit

A run never shortens the stream (`runs_stream_le`), so at a cut the stream is shorter than the whole run's final
one (`tr_len`, from `Pre.slen`). The stream's block at a cut and a range whose bytes were data memory at the entry
outside the prover state's old blocks share no byte (`sfr_apart`). The transcript's state at a call site reached
by a walk on the frame is the cut's (`cs_ps`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' psOf PSOk PsBytes)
open X86.Pilot.StackOpenModel (PS Runs Mv)
open X86.Pilot.Prove2Model (Openings)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_ps aG stkR nb2)

@[expose] public section

/-- **A run never shortens the stream.** -/
theorem runs_stream_le {α : Type} {P : Mv α} {s s' : PS} {a : α} (h : Runs P s a s') :
    s.stream.length ≤ s'.stream.length := by
  induction h with
  | ret => exact Nat.le_refl _
  | send _ _ ih => simp only [StackOpenModel.PS.send, List.length_append] at ih; omega
  | sampleHeld _ _ ih => exact ih
  | sampleNew _ _ ih => exact ih
  | grind0 _ ih => exact ih
  | grindN _ _ _ _ _ ih => simp only [StackOpenModel.PS.grind, List.length_append] at ih; omega
  | grindS _ _ _ _ _ ih => simp only [StackOpenModel.PS.grind, List.length_append] at ih; omega
  | hint _ ih => exact ih

section
variable [XHostV] [AllocModel]

/-- **The stream at a cut** is shorter than `2 ^ 56`. -/
theorem tr_len {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) {rest : Mv Openings}
    {st : MachineState} (tr : TrW C R m rest st) : lenAt st.data.dmem (at' (psP m) 232) < 2 ^ 56 := by
  obtain ⟨⟨⟨r, s', hr⟩, hall⟩, -⟩ := tr
  have h1 := hpre.slen r s' (hall r s' hr)
  have h2 := runs_stream_le hr
  have e : (psOf st.data.dmem (psP m)).stream.length = lenAt st.data.dmem (at' (psP m) 232) := by
    simp only [psOf, elems, List.length_map, List.length_range]
  omega

omit [XHostV] in
/-- **The stream's block apart from a range of entry data outside the prover state's old blocks.** -/
theorem sfr_apart {m : MachineData} {d : DataMem} (hz : SFr m d) (hv : VecAt d (at' (psP m) 232) 16)
    (hc : capAt d (at' (psP m) 232) ≠ 0) {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (hb : ∀ q, InRange b n q → (m.dmem.get? q).isSome ∧ ¬PsBlocks m q) :
    Apart (ptrAt d (at' (psP m) 232)) (capAt d (at' (psP m) 232) * 16) b n := by
  obtain ⟨-, -, -, nw, -, -⟩ := hv.own hc
  refine ConstraintsProveKit.apart_of_notIn (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)) hn nw
    fun i hi hin => ?_
  obtain ⟨h1, h2⟩ := hb _ hin
  rcases hz hc i hi with h | h
  · rw [h] at h1; exact absurd h1 (by decide)
  · exact h2 h

/-- **The prover state's 280 bytes at a call site** are the cut's. -/
theorem cs_ps {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {L : Nat} (cs : CS m L st st1) :
    ∀ q, InRange (psP m) 280 q → st1.data.dmem.get? q = st.data.dmem.get? q := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hL := cs.L2
  intro q hq
  refine cs.f1 q fun hx => nb2 hpre.psS hpre.psN (stkR hpre (by omega)).2.1 hq ?_
  exact stack_in hpre (by omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
    (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hx

end

end

end X86.Pilot.WitPHead
