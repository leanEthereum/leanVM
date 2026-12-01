module

public import X86.Pilot.ADEntry1
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s entry: `from_label`'s state, `g_pow`, the count

From `hash_from_state`'s return: the seed permuted (`keccak_f`, `step20`), its rate zeroed and the state copied to 488
(`memcpy`, `step36`: the transcript is `f0`), `g_pow(npi)` (`step48`), the count absorbed (`step50`).
-/

namespace X86.Pilot.ADEntry

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit X86.Pilot.ADKit2
open X86.Pilot.ADCallPre X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
open X86.Pilot.SampleVecModel

@[expose] public section

theorem lo_pair (a b : BitVec 64) : ADModel.lo (pair a b) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ADModel.lo, pair, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem hi_pair (a b : BitVec 64) : ADModel.hi (pair a b) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ADModel.hi, pair, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem fa_add (m : MachineData) (o x : Nat) : fa m o + BitVec.ofNat 64 x = R0 m + BitVec.ofNat 64 (o + 8 + x) := by
  rw [← r0_add, BitVec.add_assoc, ← BitVec.ofNat_add]

variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The entry's points through a walk and a call**, both writing below the saves and off the frame words. -/
theorem eb_call (hpre : Pre K Kc m) {st st1 st2 : MachineState} (hE : EB K m st) {X Y : BitVec 64 → Prop}
    (hf1 : SameOutside st.data.dmem st1.data.dmem X) (hf2 : SameOutside st1.data.dmem st2.data.dmem Y)
    (hX : ∀ q, X q ∨ Y q → (R0 m).toNat ≤ q.toNat + 4000 ∧ q.toNat < (R0 m).toNat + 960 ∧
      (q.toNat < (R0 m).toNat + 24 ∨ (R0 m).toNat + 184 ≤ q.toNat))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hsv : Saved st1.data st2.data) (hdf1 : st1.data.df = st.data.df)
    (hsp : rspOf st2.data = G m) (h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14) : EB K m st2 := by
  obtain ⟨-, -, -, -, hg, -, hr, -⟩ := geo hpre
  have := w_le hpre
  exact eb_step hpre hE (hf1.trans hf2) (fun q h => lo_nat hpre (hX q h).1 (hX q h).2.1)
    (fun q h => by have := (hX q h).2.2; omega) (hk1.trans hsv.2.1) (hsv.2.2.trans hdf1) hsp
    ((hsv.1 .r14 rfl).trans h14)

omit [XHostV] [AllocModel] in
/-- A walk's frame in region 0, as numbers. -/
theorem inLim_nat {lim : List (Nat × Nat × Nat)} {q : BitVec 64} (h : InLim m lim q)
    (hl : lim.all (fun p => decide (p.2.2 ≤ 960 ∧ (p.2.2 ≤ 24 ∨ 184 ≤ p.2.1))) = true) :
    (R0 m).toNat ≤ q.toNat + 4000 ∧ q.toNat < (R0 m).toNat + 960 ∧
      (q.toNat < (R0 m).toNat + 24 ∨ (R0 m).toNat + 184 ≤ q.toNat) := by
  obtain ⟨p, hp, a, b⟩ := h
  have := of_decide_eq_true (List.all_eq_true.mp hl p hp)
  omega

/-! ## `keccak_f` on the seed -/

/-- After `keccak_f` (36): the seed permuted at 280. -/
structure A36 (k K : Nat) (m : MachineData) (st : MachineState) : Prop extends EB K m st where
  pc : st.pc = Host.addrOf (k + 36)
  r13 : st.data.regs.get64 .r13 = fa m 488
  rbx : st.data.regs.get64 .rbx = fa m 280
  r15 : st.data.regs.get64 .r15 = 0
  ln : ∀ j < 25, word st.data.dmem (fa m 280 + BitVec.ofNat 64 (8 * j)) =
    (lane (keccakF1600 (seedW (labH m) fun _ => 0)) j).toBitVec
  g0 : word st.data.dmem (fa m 256) = 0

end

end X86.Pilot.ADEntry
