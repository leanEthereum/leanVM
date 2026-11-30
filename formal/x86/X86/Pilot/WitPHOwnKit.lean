module

public import X86.Pilot.WitPHOwn

/-!
# `Witness::prove`'s head: the owned blocks through calls and walks

`old`: the challenges' blocks (frame 784 and 808), allocated before the head. `hcPsSame`: a call that writes its
slot, its stack and fresh bytes keeps the transcript's bytes. `ownB_alloc`: a block not data memory after the cut
joins the owned ones.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.WitPModel
  X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' psOf PSOk PsBytes)

@[expose] public section

theorem vb_eq {d d' : DataMem} {v : BitVec 64} (h0 : word d' v = word d v)
    (h8 : word d' (v + BitVec.ofNat 64 8) = word d (v + BitVec.ofNat 64 8)) : vb d' v = vb d v := by
  unfold vb capAt ptrAt
  rw [h0, h8]

theorem at_8 (m : MachineData) (o : Nat) : at' (B m) o + BitVec.ofNat 64 8 = at' (B m) (o + 8) := by
  show B m + BitVec.ofNat 64 o + BitVec.ofNat 64 8 = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A vector's block by its frame words. -/
theorem vb_fw {m : MachineData} {d d' : DataMem} {o : Nat} (h0 : fw m d' o = fw m d o)
    (h8 : fw m d' (o + 8) = fw m d (o + 8)) : vb d' (at' (B m) o) = vb d (at' (B m) o) := by
  unfold fw at h0 h8
  rw [← at_8] at h8
  exact vb_eq h0 h8

/-- The challenges' blocks by their frame words. -/
theorem old_eq {m : MachineData} {d d' : DataMem} (h : ∀ o, o = 784 ∨ o = 792 ∨ o = 808 ∨ o = 816 →
    fw m d' o = fw m d o) : old m d' = old m d := by
  unfold old
  rw [vb_fw (h 784 (by simp)) (h 792 (by simp)), vb_fw (h 808 (by simp)) (h 816 (by simp))]

theorem vecAt_map [AllocModel] {d : DataMem} {v : BitVec 64} (h : VecAt d v 16) :
    (vb d v).2 ≠ 0 → Mapped d (vb d v).1 (vb d v).2 ∧ NoWrap (vb d v).1 (vb d v).2 := fun h0 => by
  have hc : capAt d v ≠ 0 := fun hc => h0 (by simp [vb, hc])
  obtain ⟨-, -, oM, oN, -, -⟩ := h.own hc
  exact ⟨oM, oN⟩

section
variable [XHost] [AllocModel]

/-- **The transcript's bytes kept** through a walk to a call site and a call writing its slot, its stack and fresh
bytes. -/
theorem hcPsSame {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} (bd : Body K m st) (sep : ∃ dg, Sep K m dg st.data.dmem) {L : Nat}
    (h : CS m L st st1) {o n w : Nat} (hx : CXOk K o n w)
    (hf : SameOutside st1.data.dmem st2.data.dmem (CX m o n w st1.data)) :
    ∀ q, PsBytes st.data.dmem (psP m) q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
  (h.f1.trans hf) q fun hc => hcPs hK hpre bd sep h hx hq hc

/-- **A block not data memory after a cut** joins the owned ones. -/
theorem ownB_alloc {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) {st : MachineState}
    (bd : Body K m st) (sep : ∃ dg, Sep K m dg st.data.dmem) (tr : PSOk st.data.dmem (psP m)) {d1 d2 : DataMem}
    (hk : Kept st.data.dmem d1) {ol rs : List (BitVec 64 × Nat)} (ob : OwnB m st.data.dmem ol rs)
    (hm : ∀ r ∈ rs ++ ol, r.2 ≠ 0 → Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2) {p : BitVec 64} {n : Nat}
    (hf : ∀ i < n, d1.get? (p + BitVec.ofNat 64 i) = none)
    (hps : ∀ q, PsBytes st.data.dmem (psP m) q → d2.get? q = st.data.dmem.get? q) :
    OwnB m d2 ol ((p, n) :: rs) :=
  (ob.keep hps).cons (fun r hr hn hr0 => apart_fresh hf ((hm r hr hr0).1.of_kept hk) (hm r hr hr0).2 hn hr0)
    (nps_keep hps (nps_fresh hpre bd sep tr hk hf))

end

end

end X86.Pilot.WitPHead
